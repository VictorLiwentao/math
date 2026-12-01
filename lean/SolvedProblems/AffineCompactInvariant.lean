module

public import SolvedProblems.AffineCompactClopens

@[expose] public section
namespace AffineCompact
open TopologicalSpace
variable {A : Type u} [LinearOrder A] {P : A → A → Prop}

/-- An automorphism of the poset equipped with its independent auxiliary order. -/
structure Aut (P : A → A → Prop) where
  ord : A ≃o A
  rel : ∀ x y, P (ord x) (ord y) ↔ P x y

namespace Aut

def image (g : Aut P) (S : Finset A) : Finset A := S.map g.ord.toEquiv.toEmbedding

noncomputable def localIso (g : Aut P) (S : Finset A) : Relabel P S (g.image S) where
  ord := { toEquiv := Finset.equivMap g.ord.toEquiv.toEmbedding S, map_rel_iff' := g.ord.le_iff_le }
  rel x y := g.rel x.val y.val

theorem pull_letters (g : Aut P) (S : Finset A) (w : Word P (g.image S)) :
    ((g.localIso S).symm.move w).letters = w.letters.map g.ord.symm := by
  apply List.map_inj_left.mpr
  intro x hx
  let e := g.localIso S
  let y : g.image S := ⟨x,(w.support x).mp hx⟩
  have hy := congrArg Subtype.val (e.ord.apply_symm_apply y)
  have eq : g.ord (e.ord.symm y).val = x := hy
  exact (e.symm.on_mem y.property).trans (g.ord.injective (eq.trans (g.ord.apply_symm_apply x).symm))

/-- Pull back a global linear extension along an automorphism. -/
noncomputable def pull (g : Aut P) (x : Extension P) : Extension P := by
  let y (S : Finset A) := (g.localIso S).symm.move (x.val (g.image S))
  refine ⟨y, fun S T h => ?_⟩
  have gh : g.image T ⊆ g.image S := Finset.map_subset_map.mpr h
  apply Word.ext
  change (y S).letters.filter (fun a => decide (a ∈ T)) = (y T).letters
  rw [show (y S).letters = _ from g.pull_letters S _,show (y T).letters = _ from g.pull_letters T _,
    List.filter_map]
  have proj := congrArg Word.letters (x.property _ _ gh)
  change (x.val (g.image S)).letters.filter (fun a => decide (a ∈ g.image T)) = _ at proj
  rw [← proj]
  congr 1
  apply List.filter_congr
  intro a _
  simp [Function.comp_apply, image]

theorem continuous_pull (g : Aut P) : Continuous g.pull := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro S
  exact (continuous_of_discreteTopology (f := fun w => (g.localIso S).symm.move w)).comp
    (Extension.continuous_project (g.image S))

noncomputable def pullClopen (g : Aut P) (C : Clopens (Extension P)) : Clopens (Extension P) :=
  ⟨g.pull ⁻¹' (C : Set (Extension P)), C.isClopen.preimage g.continuous_pull⟩

end Aut

/-- The clopen subsets of the space of linear extensions carry a normalized,
finitely additive integer charge invariant under all automorphisms preserving
the background partial order and the auxiliary linear order. -/
theorem invariant_clopen_charge (P : A → A → Prop) (tr : ∀ {a b c}, P a b → P b c → P a c)
    (ir : ∀ a, ¬ P a a) :
    ∃ μ : Clopens (Extension P) → ℤ, μ ⊤ = 1 ∧ μ ⊥ = 0 ∧
      (∀ C D, Disjoint C D → μ (C ⊔ D) = μ C + μ D) ∧
      ∀ (g : Aut P) C, μ (g.pullClopen C) = μ C := by
  classical
  obtain ⟨c,mass,res,natural⟩ := coherent_integral_weights P tr ir
  obtain ⟨μ,top,bot,add,spec⟩ := clopen_charge_of_weights (P := P) tr ir c mass res
  refine ⟨μ,top,bot,add,?_⟩
  intro g C
  obtain ⟨S,E,hE⟩ := Extension.clopen_finite C
  let e := (g.localIso S).symm
  let F := e.move ⁻¹' E
  have rep (x : Extension P) : x ∈ g.pullClopen C ↔ x.val (g.image S) ∈ F := hE (g.pull x)
  rw [spec _ _ _ rep,spec _ _ _ hE]
  unfold finite_mass
  rw [← e.wordEquiv.sum_comp]
  apply Finset.sum_congr rfl
  intro w _
  change (if e.move w ∈ E then c _ w else 0) = (if e.move w ∈ E then c _ (e.move w) else 0)
  rw [natural e w]

end AffineCompact
