module

public import SolvedProblems.HypergraphUniformFusion
public import SolvedProblems.HypergraphBaireSections
public import SolvedProblems.HypergraphPatterns
@[expose] public section
noncomputable section
namespace HypergraphDiagonal
def BorelFamily (H : Family) := ∀ n, MeasurableSet (H n)
end HypergraphDiagonal
namespace HypergraphFusion
open HypergraphBaire HypergraphDiagonal Set Filter MeasureTheory Classical TopologicalSpace

theorem captured {C : Type*} [TopologicalSpace C] [SecondCountableTopology C] [MeasurableSpace C] [BorelSpace C]
    {arity : ℕ→ℕ} {G : ∀ i,OpenCode C (Fin (arity i)→D)} {T : Tree} (good : GoodTree T) {c : C}
    (safe : ∀ n (r : Constraint arity n),Meets G c (T (n+1)) r)
    (r : ℕ) {z : Fin (arity r)→D} (zin : ∀ i,z i∈body T) (inj : Function.Injective z) :
    z ∈ (G r).sectionSet c := by
  obtain ⟨n,apart,hn⟩ := ((separate_eventually z inj).and (eventually_ge_atTop r)).exists
  choose s hs using fun i => zin i (n+1)
  have inj' := separated_cells good (fun i j h => by obtain ⟨v,hv,h'⟩ := apart i j h; exact ⟨v,Nat.lt_succ_of_lt hv,h'⟩) hs
  obtain ⟨B,ac,sub⟩ := safe n ⟨⟨r,Nat.lt_succ_of_le hn⟩,⟨s,inj'⟩⟩
  exact ⟨B,ac,sub (box_mem.mpr hs)⟩

def OpenHit {C : Type*} [MeasurableSpace C] {k : ℕ} (A : OpenCode C (Fin k→D))
    (c : C) (T : Tree) := ∃ n,∃ f : Fin k ↪ Level n,Safe A c (T n ∘ f)

theorem open_hit_iff {C : Type*} [TopologicalSpace C] [SecondCountableTopology C] [MeasurableSpace C] [BorelSpace C]
    {k : ℕ} (O : OpenCode C (Fin k→D)) (c : C) {T : Tree} (good : GoodTree T) :
    OpenHit O c T ↔ ∃ z : Fin k→D,Function.Injective z ∧ (∀ i,z i ∈ body T) ∧ z ∈ O.sectionSet c := by
  constructor
  · rintro ⟨n,f,B,hB,sub⟩
    choose z zin hs using fun i => cell_has_point good n (f i)
    refine ⟨z,?_,zin,B,hB,sub (box_mem.mpr hs)⟩
    intro i j eq
    exact f.injective (level_unique good _ ((eq ▸ hs i)) (hs j))
  · rintro ⟨z,inj,zin,B,ac,mem⟩
    have all0 : z∈box (fun _ => cut (fun _ => false) 0) := box_mem.mpr (fun i => by rw [cyl_cut]; exact fun _ h => (Nat.not_lt_zero _ h).elim)
    obtain ⟨w,_,hw,sub⟩ := box_refine (isOpen_of_mem_countableBasis B.prop) mem _ all0
    have sizes : ∀ᶠ n : ℕ in atTop,∀ i,n≥(w i).1 := eventually_all.mpr fun i => eventually_ge_atTop _
    obtain ⟨n,apart,large⟩ := ((separate_eventually z inj).and sizes).exists
    choose s hs using fun i => zin i n
    refine ⟨n,⟨s,separated_cells good apart hs⟩,B,ac,?_⟩
    intro y hy
    apply sub; apply box_mem.mpr
    intro i l hl
    have le := (large i).trans (level_length good n (s i))
    exact ((box_mem.mp hy i) l (hl.trans_le le)).trans (((hs i l (hl.trans_le le)).symm).trans ((box_mem.mp hw i) l hl))

theorem openHit_meas {C : Type*} [TopologicalSpace C] [SecondCountableTopology C] [MeasurableSpace C] [BorelSpace C]
    {k : ℕ} (O : OpenCode C (Fin k→D)) {T : C→Tree} (hT : ∀ n,Measurable fun c => T c n) :
    MeasurableSet {c | OpenHit O c (T c)} := by
  have eq : {c | OpenHit O c (T c)} = ⋃ n,⋃ (f : Fin k ↪ Level n),⋃ w : Stage n,
      {c | T c n=w} ∩ {c | Safe O c (w ∘ f)} := by ext c; simp [OpenHit]
  rw [eq]; exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun f => MeasurableSet.iUnion fun w =>
    (hT n (measurableSet_singleton w)).inter (safe_meas _ _)

theorem family_fusion {H : Family} (hH : BorelFamily H) :
    ∃ T : Index→Tree,∃ b : Index→Bool, (∀ n,Measurable fun c => T c n) ∧ Measurable b ∧
      (∀ c,GoodTree (T c)) ∧ ∀ c,b c=true ↔ Mixed H c (body (T c)) := by
  let S (p : Pattern) := {q : Index × (Fin (order p)→D) | tuple p q.1 q.2 ∈ H p.1}
  have m (p : Pattern) : MeasurableSet (S p) := by
    apply (show Measurable (fun q : Index × (Fin (order p)→D) => tuple p q.1 q.2) by unfold tuple; fun_prop) (hH _)
  let A (p : Pattern) := (borel_approximation (m p)).some
  letI : Nonempty Pattern := ⟨⟨1,1,fun _ => false,fun _ => 0⟩⟩
  obtain ⟨enum,onto⟩ := exists_surjective_nat (Pattern × ℕ)
  let arity (i : ℕ) := order (enum i).1
  let G (i : ℕ) := (A (enum i).1).denseSets (enum i).2
  obtain ⟨T,hT,good,safe⟩ := uniform_tree (arity:=arity) G (fun i => (A _).dense _)
  let hit (c : Index) := ∃ p,mixedTags p ∧ OpenHit (A p).value c (T c)
  have mh : MeasurableSet {c | hit c} := by
    simp only [hit,setOf_exists,setOf_and]
    exact MeasurableSet.iUnion fun p => (MeasurableSet.const _).inter (openHit_meas _ hT)
  refine ⟨T,fun c => decide (hit c),hT,?_,good,?_⟩
  · apply measurable_to_bool; simpa only [preimage,mem_singleton_iff,decide_eq_true_eq] using mh
  · intro c
    rw [decide_eq_true_eq,mixed_iff]
    apply exists_congr; intro p
    apply and_congr_right; intro _
    rw [open_hit_iff _ _ (good c)]
    apply exists_congr; intro z
    apply and_congr_right; intro inj
    apply and_congr_right; intro zin
    apply Iff.symm
    apply (A p).agrees c z
    intro j
    obtain ⟨i,he⟩ := onto (p,j)
    have all : ∀ k (z : Fin (arity k) → D), (∀ q,z q∈body (T c)) → Function.Injective z →
        z∈(G k).sectionSet c := fun k _ inside ij => captured (good c) (safe c) k inside ij
    specialize all i
    dsimp [G,arity] at all
    rw [he] at all
    exact all z zin inj
end HypergraphFusion
