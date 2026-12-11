module
public import SolvedProblems.KazhdanLusztigMatchings
public import Mathlib.Algebra.MvPolynomial.Funext

/-! One choice of colors for every minor, including the non-vanishing
condition on a complementary block, in the last paragraph of §5. -/
@[expose] public section
noncomputable section
namespace KLMasks
open MvPolynomial
variable {C ι : Type*} [Finite ι]

/-- A rational specialization simultaneously preserves all zero tests in
a finite family of complex polynomials. This applies to real choices of
the colors even when the edge weights are complex roots of unity. -/
theorem simultaneous_specialization (P : ι → MvPolynomial C ℂ)
    (extra : MvPolynomial C ℂ) (he : extra ≠ 0) :
    ∃ x : C → ℚ, eval (fun c => (x c : ℂ)) extra ≠ 0 ∧
      ∀ i, eval (fun c => (x c : ℂ)) (P i) ≠ 0 ↔ P i ≠ 0 := by
  classical
  let := Fintype.ofFinite ι
  let T := Finset.univ.filter fun i => P i ≠ 0
  let F := extra * ∏ i ∈ T, P i
  have hF : F ≠ 0 := mul_ne_zero he
    (Finset.prod_ne_zero_iff.mpr fun _ hi => (Finset.mem_filter.mp hi).2)
  have hex : ∃ x : C → ℚ, eval (fun c => (x c : ℂ)) F ≠ 0 := by
    by_contra! h
    apply hF
    apply MvPolynomial.funext_set (fun _ => Set.range (fun q : ℚ => (q : ℂ)))
      (fun _ => Set.infinite_range_of_injective Rat.cast_injective)
    intro z hz
    choose x hx using fun c => hz c (Set.mem_univ _)
    rw [←show (fun c => (x c : ℂ)) = z from funext hx, h, map_zero]
  obtain ⟨x,hx⟩ := hex
  simp only [F,map_mul,map_prod,mul_ne_zero_iff,Finset.prod_ne_zero_iff] at hx
  refine ⟨x,hx.1,fun i => ⟨fun nz e => nz (by rw [e,map_zero]),fun nz => ?_⟩⟩
  exact hx.2 i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,nz⟩)

theorem simultaneous_minors {I : ι → Type*} [∀ i,Fintype (I i)] [∀ i,DecidableEq (I i)]
    {L : ℕ} [NeZero L] (even : 2 ∣ L) (G : (i : ι) → Square (I i) C L)
    (extra : MvPolynomial C ℂ) (he : extra ≠ 0) :
    ∃ x : C → ℚ, eval (fun c => (x c : ℂ)) extra ≠ 0 ∧
      ∀ i, ((eval (fun c => (x c : ℂ))).mapMatrix (G i).matrix).det ≠ 0 ↔
        (G i).Unbalanced := by
  obtain ⟨x,hx,h⟩ := simultaneous_specialization (fun i => (G i).matrix.det) extra he
  refine ⟨x,hx,fun i => ?_⟩
  rw [← RingHom.map_det, (G i).unbalanced_iff_det_ne_zero even]
  exact h i
end KLMasks
