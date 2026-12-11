module
public import SolvedProblems.KazhdanLusztigRule
public import Mathlib.Algebra.Polynomial.Coeff

/-! The coefficient computed by the manuscript's two graphs for arbitrary
Coxeter systems, as a dimension over the field of rational functions.
Identifying this dimension with a KL coefficient requires the stalk theorem. -/
@[expose] public section
noncomputable section
namespace KLMasks.Rule
open scoped Classical
open Moves Graph
variable {S W : Type*} [Group W] {M : CoxeterMatrix S} (cs : CoxeterSystem M W)
    {n : ℕ} (w : Fin n → S) [LinearOrder (Slot w)] (g : Choice M w) (u : W) (d : ℕ)

def bareBlock := OrderEmbedding.subtype (fun x : Col cs w u d => x.block = 2)

omit [LinearOrder (Slot w)] in
theorem bare_suffix (i : Col cs w u d) :
    i ∈ preceding (bareBlock cs w u d) ∨ i ∈ Set.range (bareBlock cs w u d) := by
  by_cases h : i.block = 2
  · exact .inr ⟨⟨i,h⟩,rfl⟩
  left
  intro j
  change key cs w u d i < key cs w u d j.val
  exact Prod.Lex.left _ _ (show i.block < j.val.block by rw [j.property]; omega)

theorem chosen_grade (a : Mask n) (ha : Chosen cs w g u d a) :
    endpoint cs w a = u ∧ degree cs w a = d := by
  obtain ⟨_,_,x,_,hb,rfl⟩ := ha
  exact ⟨x.ends,by simpa [hb] using x.grade⟩

theorem count_masks :
    (maskPolynomial cs w g u).coeff d = (Nat.card {a // Chosen cs w g u d a} : ℤ) := by
  rw [maskPolynomial,Polynomial.finsetSum_coeff,Nat.card_eq_fintype_card,Fintype.card_subtype,
    Finset.card_filter,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases he : d = degree cs w a
  · subst d
    by_cases hc : Chosen cs w g u (degree cs w a) a <;> simp [hc]
  · have hn : ¬Chosen cs w g u d a := fun h => he (chosen_grade cs w g u d a h).2.symm
    simp only [hn,ite_false]
    split <;> simp [Polynomial.coeff_X_pow,he]

theorem count_bare :
    Nat.card {a // Chosen cs w g u d a} =
      Nat.card ((bareBlock cs w u d) ⁻¹' (second cs w g u d).basisSet) := by
  let G := second cs w g u d
  let B := (bareBlock cs w u d) ⁻¹' G.basisSet
  let read : B → {a // Chosen cs w g u d a} := fun x =>
    ⟨x.val.val.mask, G.basisSet, G.basis_selected (even M w), x.val.val,
      x.property,x.val.property,rfl⟩
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective read ⟨?_,?_⟩
  · rintro ⟨⟨⟨i,a,h,e⟩,hi⟩,ha⟩ ⟨⟨⟨j,b,k,f⟩,hj⟩,hb⟩ he
    change i = 2 at hi
    change j = 2 at hj
    have hab : a = b := congrArg Subtype.val he
    subst i j b
    rfl
  · rintro ⟨a,T,hT,x,hx,hb,e⟩
    have hs : T = G.basisSet := (G.selected_iff (even M w) _).mp hT
    subst T
    exact ⟨⟨⟨x,hb⟩,hx⟩,Subtype.ext e⟩

/-- Every coefficient of the actual matching rule equals the dimension of
the bare-column span modulo the lower and routed blocks. -/
theorem mask_coefficient :
    let G := second cs w g u d
    let b := bareBlock cs w u d
    let K := FieldOfColors (Color w g)
    (maskPolynomial cs w g u).coeff d =
      (Module.finrank K (Submodule.span K
        (Set.range ((G.prefixSpan b).mkQ ∘ G.column ∘ b))) : ℤ) := by
  intro G b K
  rw [count_masks,count_bare]
  exact congrArg Nat.cast (G.selected_count (even M w) b (bare_suffix cs w u d)
    G.basisSet (G.basis_selected (even M w)))

end KLMasks.Rule
