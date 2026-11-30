module

public import SolvedProblems.RainbowFiniteChoice
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Compactness.Compact

@[expose] public section
namespace RainbowChoice
noncomputable section
open Classical Set
universe u
variable {A H V : Type u} [Group H]

namespace Graph
variable (J : SimpleGraph V)

/-- The radius-n closed ball, computed by adjoining all neighbors. -/
def ball (o : V) : ℕ → Set V
  | 0 => {o}
  | n+1 => ball o n ∪ {x | ∃ y ∈ ball o n, J.Adj y x}

theorem mono (o : V) : Monotone (ball J o) := by
  apply monotone_nat_of_le_succ
  intro n
  exact Set.subset_union_left

theorem vertex_mem {o v : V} (p : J.Walk o v) (n : ℕ) : p.getVert n ∈ ball J o n := by
  induction n with
  | zero => simp [ball]
  | succ n ih =>
    by_cases h : n < p.length
    · exact Or.inr ⟨_,ih,p.adj_getVert_succ h⟩
    · have eq : p.getVert (n+1) = p.getVert n := by
        rw [p.getVert_of_length_le (by omega),p.getVert_of_length_le (by omega)]
      exact eq ▸ Or.inl ih

theorem ball_finite (o : V) (lf : ∀ v : V, (J.neighborSet v).Finite) :
    ∀ n, (ball J o n).Finite := by
  intro n
  induction n with
  | zero => exact Set.finite_singleton o
  | succ n ih =>
    apply ih.union
    apply (ih.biUnion fun x _ => lf x).subset
    rintro x ⟨y,hy,adj⟩
    exact Set.mem_iUnion.mpr ⟨y,Set.mem_iUnion.mpr ⟨hy,adj⟩⟩

theorem ground_ray [Infinite V] (conn : J.Connected) (lf : ∀ v : V, (J.neighborSet v).Finite)
    (o : V) : ∃ f : ℕ → V, Function.Injective f ∧ (∀ i, J.Adj (f i) (f (i+1))) := by
  let B (i : ℕ) := ↥(ball J o i)
  let I := (i : ℕ) → B i
  letI (i : ℕ) : TopologicalSpace (B i) := ⊥
  letI (i : ℕ) : DiscreteTopology (B i) := ⟨rfl⟩
  letI (i : ℕ) : Finite (B i) := (ball_finite J o lf i).to_subtype
  let test (p : ℕ × ℕ) : Set I := {f | J.Adj (f p.1).val (f (p.1+1)).val ∧
    (p.1 = p.2 ∨ (f p.1).val ≠ (f p.2).val)}
  have closed (p : ℕ × ℕ) : IsClosed (test p) := by
    have rule (i j : ℕ) (R : V → V → Prop) :
        IsClosed {f : I | R (f i).val (f j).val} :=
      (isClosed_discrete {z : B i × B j | R z.1.val z.2.val}).preimage
        ((continuous_apply i).prodMk (continuous_apply j))
    exact (rule _ _ J.Adj).inter (rule _ _ (fun x y => p.1=p.2 ∨ x ≠ y))
  have fin (F : Finset (ℕ × ℕ)) : (⋂ p ∈ F, test p).Nonempty := by
    let N := F.sup (fun p => max p.1 p.2 + 1)
    obtain ⟨z,hz⟩ := (ball_finite J o lf N).exists_notMem
    obtain ⟨p,path⟩ := conn.exists_isPath o z
    have big : N < p.length := by
      by_contra! small
      apply hz ((mono J o small) ?_)
      simpa using vertex_mem J p p.length
    let f : I := fun i => ⟨_,vertex_mem J p i⟩
    refine ⟨f,Set.mem_iInter.mpr (fun i => Set.mem_iInter.mpr (fun hi => ?_))⟩
    have bound := Finset.le_sup (f := fun p : ℕ×ℕ => max p.1 p.2 + 1) hi
    change max i.1 i.2 + 1 ≤ N at bound
    have h₁ : i.1 < p.length := by omega
    have h₂ : i.2 < p.length := by omega
    refine ⟨p.adj_getVert_succ h₁,or_iff_not_imp_left.mpr (fun ne eq => ne ?_)⟩
    exact path.getVert_injOn h₁.le h₂.le eq
  obtain ⟨f,hf⟩ := CompactSpace.iInter_nonempty closed fin
  have tests (i j) := Set.mem_iInter.mp hf (i,j)
  exact ⟨fun i => (f i).val,fun {i j} e => (tests i j).2.resolve_right (not_not.mpr e),
    fun i => (tests i i).1⟩

theorem ball_preserved {o : V} (σ : Equiv.Perm V) (root : σ o = o)
    (hom : ∀ x y, J.Adj x y → J.Adj (σ x) (σ y)) :
    ∀ n x, x ∈ ball J o n → σ x ∈ ball J o n := by
  intro n
  induction n with
  | zero => rintro x (rfl : x=o); exact root
  | succ n ih =>
    rintro x (hx | ⟨y,hy,h⟩)
    · exact Or.inl (ih _ hx)
    · exact Or.inr ⟨_,ih _ hy,hom _ _ h⟩

end Graph

/-- Point stabilizer of a finite set of parameters. -/
def fixing (ρ : H →* Equiv.Perm A) (E : Finset A) : Subgroup H where
  carrier := {g | Fixes ρ E g}
  one_mem' := fun a _ => by simp
  mul_mem' {g h} hg hh := fun a ha => by rw [map_mul,Equiv.Perm.mul_apply,hh _ ha,hg _ ha]
  inv_mem' {g} hg := fun a ha => by
    have eq := hg a ha
    apply (ρ g).injective
    rw [←Equiv.Perm.mul_apply,←map_mul,mul_inv_cancel,map_one,eq]; rfl

/-- Allow a common finite support for the parameters of an assertion. -/
def InternalRainbow (ρ : H →* Equiv.Perm A) (m b : ℕ) : Prop :=
  ∀ E : Finset A, GlobalRainbow (ρ.comp (fixing ρ E).subtype) m b

/-- The global rainbow property for every infinite supported carrier yields
a supported ray in every infinite connected locally finite supported graph. -/
theorem konig_of_rainbow (ρ : H →* Equiv.Perm A) {m b : ℕ} (hm : 3 ≤ m) (hb : 2 ≤ b)
    (rrt : InternalRainbow ρ m b) (σ : H →* Equiv.Perm V) [Infinite V] (J : SimpleGraph V)
    (conn : J.Connected) (lf : ∀ v, (J.neighborSet v).Finite)
    (smooth : ∀ x : V, Supported ρ (fun g => σ g x = x))
    (sym : Supported ρ (fun g => ∀ x y, J.Adj x y → J.Adj (σ g x) (σ g y))) :
    ∃ f : ℕ → V, Function.Injective f ∧ (∀ i, J.Adj (f i) (f (i+1))) ∧
      Supported ρ (fun g => ∀ i, σ g (f i) = f i) := by
  let o := Classical.choice (inferInstance : Nonempty V)
  obtain ⟨E,root⟩ := smooth o
  obtain ⟨F,adj⟩ := sym
  let base := E ∪ F
  let H' := fixing ρ base
  let ρ' := ρ.comp H'.subtype
  let B (i : ℕ) := ↥(Graph.ball J o i)
  letI (i : ℕ) : Finite (B i) := (Graph.ball_finite J o lf i).to_subtype
  have preserves (g : H') (n : ℕ) (x : V) (hx : x ∈ Graph.ball J o n) :
      σ g.val x ∈ Graph.ball J o n :=
    Graph.ball_preserved J _ (root g.val (fun _ ha => g.property _ (Finset.mem_union_left _ ha)))
      (adj g.val (fun _ ha => g.property _ (Finset.mem_union_right _ ha))) n x hx
  let τ (i : ℕ) : H' →* Equiv.Perm (B i) := {
    toFun g := {
      toFun x := ⟨_,preserves g i x.val x.property⟩
      invFun x := ⟨_,preserves g⁻¹ i x.val x.property⟩
      left_inv x := Subtype.ext (by simp)
      right_inv x := Subtype.ext (by simp) }
    map_one' := by apply Equiv.ext; intro x; apply Subtype.ext; simp
    map_mul' g h := by apply Equiv.ext; intro x; apply Subtype.ext; simp }
  have smB (i : ℕ) (x : B i) : Supported ρ' (fun g => τ i g x = x) := by
    obtain ⟨S,hs⟩ := smooth x.val
    exact ⟨S,fun g hg => Subtype.ext (hs _ hg)⟩
  obtain ⟨S,hs⟩ := Prefix.fix_family B ρ' hm hb (rrt base) τ smB
  obtain ⟨f,inj,ray⟩ := Graph.ground_ray J conn lf o
  refine ⟨f,inj,ray,base ∪ S,fun g hg i => ?_⟩
  let h : H' := ⟨g,fun _ ha => hg _ (Finset.mem_union_left _ ha)⟩
  obtain ⟨p,hp⟩ := conn.exists_isPath o (f i)
  let x : B p.length := ⟨f i,by simpa using Graph.vertex_mem J p p.length⟩
  exact congrArg (fun u : Equiv.Perm (B p.length) => (u x).val)
    (hs h (fun _ ha => hg _ (Finset.mem_union_right _ ha)) p.length)

end
end RainbowChoice
