module
public import SolvedProblems.KazhdanLusztigMaxRank
public import SolvedProblems.KazhdanLusztigComparison

/-! The matching count is the least possible quotient dimension over all commuting operators killing the unit. -/
@[expose] public section
noncomputable section
namespace KLMasks.Moves
open Rule
open scoped Classical
variable {S W : Type*} [Group W] {n m : ℕ} {M : CoxeterMatrix S}
    (cs : CoxeterSystem M W) (w : Fin n → S)

open Submodule Module Graph
variable [LinearOrder (Slot w)] (g : Choice M w)
    (u : W) (d : ℕ)

def residue (T : Module.End ℂ (Free w)) :=
  let A := filtration cs w u (d+1)
  let L := filtration cs w u d
  finrank ℂ (A.map (L ⊔ A.map (induced cs w u T)).mkQ)

omit [LinearOrder (Slot w)] in
theorem residue_add {T : Module.End ℂ (Free w)} (ht : Preserves M T) :
    residue cs w u d T + finrank ℂ (beforeBare cs w u d T) =
      finrank ℂ (filtration cs w u (d+1)) := by
  have e := rank_map_quot _ _ (before_le cs w u d ht)
  rw [before_eq cs w u d ht] at e ⊢
  exact e

theorem at_regular {x : Color w g → ℂ} (h : ∀ s, (second cs w g u d).Admissible s ↔
    LinearIndepOn ℂ ((second cs w g u d).evaluated x).col s) :
    (maskPolynomial cs w g u).coeff d = (residue cs w u d (operator (slotMap g x)) : ℤ) := by
  have ht : Preserves M (operator (slotMap g x)) := ((mem_colors g _).mp ⟨x,rfl⟩).1
  rw [count_at cs w g u d (regular_basis cs w g u d h),bare_map_eq,before_eq cs w u d ht]
  rfl

theorem minimum_residue :
    IsLeast {r : ℤ | ∃ T : Module.End ℂ (Free w), Preserves M T ∧
      T (atom (unitState w)) = 0 ∧ (residue cs w u d T : ℤ) = r}
      ((maskPolynomial cs w g u).coeff d) := by
  obtain ⟨x,hx⟩ := one_generic cs w g u d
  rw [at_regular cs w g u d hx]
  have hm := (mem_colors g (operator (slotMap g x))).mp ⟨x,rfl⟩
  refine ⟨⟨_,hm.1,hm.2,rfl⟩,?_⟩
  rintro _ ⟨T,ht,h₀,rfl⟩
  obtain ⟨z,rfl⟩ := (mem_colors g T).mpr ⟨ht,h₀⟩
  change (residue cs w u d (operator (slotMap g x)) : ℤ) ≤
    (residue cs w u d (operator (slotMap g z)) : ℤ)
  have hz : Preserves M (operator (slotMap g z)) := ht
  have a := residue_add cs w u d hm.1
  have b := residue_add cs w u d hz
  have r := before_max cs w g u d hx z
  omega

/-- The inequality holds for every commuting projection killing the unit,
even if the summand is decomposable or has nonscalar endomorphisms. -/
theorem count_le_stalk {p : Module.End ℂ (Free w)} (hp : Preserves M p)
    (h₀ : p (atom (unitState w)) = 0) (hi : p*p = p) :
    (maskPolynomial cs w g u).coeff d ≤ (stalkRank cs w p.ker u d : ℤ) := by
  have e : residue cs w u d p = stalkRank cs w p.ker u d :=
    project_stalk_rank cs u hp hp rfl hi d
  exact (minimum_residue cs w g u d).2 ⟨p,hp,h₀,congrArg Nat.cast e⟩

/-- Such a bound holds simultaneously for the entire polynomial on a
single indecomposable summand, with no scalar hypothesis. -/
theorem bottom_bound :
    ∃ p : Module.End ℂ (Free w), BottomSummand M p ∧
      ∀ u d, (maskPolynomial cs w g u).coeff d ≤ (stalkRank cs w p.ker u d : ℤ) := by
  obtain ⟨p,hp,_⟩ := exists_bottom M w
  exact ⟨p,hp,fun u d => count_le_stalk cs w g u d hp.preserves hp.bottom hp.idem⟩

end KLMasks.Moves
