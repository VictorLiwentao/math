module

public import SolvedProblems.DeficiencyStageMass

@[expose] public section
namespace FiniteWordDeficiency

open MeasureTheory Filter
open scoped ENNReal

theorem cylinderMass_tree {T : Path → ℝ≥0∞} (hT : ∫⁻ X, T X ∂fairCoin ≤ 1) :
    TreeSemimeasure (cylinderMass T) := by
  have bound (w : Word) : (∫⁻ X in cylinder w, T X ∂fairCoin) ≤ 1 :=
    (setLIntegral_le_lintegral _ _).trans hT
  refine ⟨fun _ => ENNReal.toReal_nonneg, ?_, ?_⟩
  · simpa [cylinderMass] using ENNReal.toReal_mono ENNReal.one_ne_top (bound (0,0))
  · intro n i _
    have eq : (∫⁻ X in cylinder (n,i), T X ∂fairCoin) =
        (∫⁻ X in cylinder (n+1,2*i), T X ∂fairCoin) +
          ∫⁻ X in cylinder (n+1,2*i+1), T X ∂fairCoin := by
      rw [cylinder_partition n i 1, lintegral_iUnion (fun _ => measurable_cylinder _) (disjoint_children n i 1),
        tsum_fintype]
      simpa [Nat.mul_comm] using Fin.sum_univ_two (fun j : Fin 2 =>
        ∫⁻ X in cylinder (n+1,i*2+j.val), T X ∂fairCoin)
    unfold cylinderMass
    rw [eq, ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.one_ne_top (bound _))
      (ne_top_of_le_ne_top ENNReal.one_ne_top (bound _))]

/-- For every finite word the best expectation-test extension is bounded
above via the universal semimeasure divided by the cylinder probability,
in the logarithmic deficiency convention of the manuscript. -/
theorem expectation_upper {M : Word → ℝ} (hM : Universal M) {T : Path → ℝ≥0∞}
    (A : Approximation) (hA : Represents A T) (hT : ∫⁻ X, T X ∂fairCoin ≤ 1)
    (hpos : ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ X, ε ≤ T X) :
    ∃ C : ℝ, ∀ n i : ℕ, i < 2^n →
      Real.logb 2 (extensionMin T (n,i)).toReal ≤
        max 0 ((n : ℝ) + Real.logb 2 (M (n,i))) + C := by
  obtain ⟨a,ha,dom⟩ := hM.2.2 (cylinderMass T) (cylinderMass_tree hT) (cylinderMass_effective A hA hT)
  obtain ⟨ε,hε,floor⟩ := hpos
  refine ⟨-Real.logb 2 a, fun n i hi => ?_⟩
  let w := (n,i)
  have hbound : (∫⁻ X in cylinder w, T X ∂fairCoin) ≤ 1 := (setLIntegral_le_lintegral _ _).trans hT
  have hm : extensionMin T w * (2:ℝ≥0∞)⁻¹^n ≤ ∫⁻ X in cylinder w, T X ∂fairCoin := by
    rw [← cylinder_probability hi, ← setLIntegral_const]
    exact setLIntegral_mono' (measurable_cylinder w) fun X hx =>
      iInf_le (fun X : {X // X ∈ cylinder w} => T X.val) ⟨X,hx⟩
  have hf : extensionMin T w ≠ ∞ := by
    intro eq
    have b := hm.trans hbound
    simp [eq] at b
  have ep : 0 < (extensionMin T w).toReal := ENNReal.toReal_pos
    (ne_of_gt (hε.trans_le (le_iInf fun X => floor X.val))) hf
  have hav : (extensionMin T w).toReal / (2:ℝ)^n ≤ cylinderMass T w := by
    simpa [div_eq_mul_inv, cylinderMass] using
      ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top hbound) hm
  have leM := dom n i hi
  have massPos : 0 < cylinderMass T w := lt_of_lt_of_le (by positivity) hav
  have mpos : 0<M (n,i) := lt_of_lt_of_le (mul_pos ha massPos) leM
  have hb : (extensionMin T w).toReal ≤ ((2:ℝ)^n * M (n,i))/a := by
    apply (le_div_iff₀ ha).mpr
    have mult := (div_le_iff₀ (by positivity)).mp hav
    calc
      _ ≤ (cylinderMass T w * (2:ℝ)^n)*a := mul_le_mul_of_nonneg_right mult ha.le
      _ = (2:ℝ)^n*(a*cylinderMass T w) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left leM (by positivity)
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) ep hb
  rw [Real.logb_div (by positivity) ha.ne', Real.logb_mul (by positivity) mpos.ne',
    Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  change _ ≤ max 0 ((n:ℝ)+Real.logb 2 (M (n,i))) + -Real.logb 2 a
  linarith [le_max_right 0 ((n:ℝ)+Real.logb 2 (M (n,i)))]

end FiniteWordDeficiency
