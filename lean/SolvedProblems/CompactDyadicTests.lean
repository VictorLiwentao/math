module

public import SolvedProblems.CompactTractableMagnitudeGap

/-! First and second differences on consecutive dyadic levels. -/

@[expose] public section
noncomputable section
namespace OnePointGap.Dyadic
open Finset Real Filter Topology

def test (l : ℝ) (n : ℕ) :=
  weights n (1/2-(l+prob n/2)/(prob n)^2-(-2*l)/(prob n)^2)
    ((l+prob n/2)/(prob n)^2) (-2*l/(prob n)^2)
def value (c t l : ℝ) (n : ℕ) :=
  ∑ i∈support n,test l n i*exp (t*rad c (p i))
def energy (c t l : ℝ) (n : ℕ) := form (support n) (test l n) (gram c t)

theorem mass_test (l : ℝ) (n : ℕ) : ∑ i∈support n,test l n i=1/2 := by
  have h := weights_sums n (1/2-(l+prob n/2)/(prob n)^2-(-2*l)/(prob n)^2)
    ((l+prob n/2)/(prob n)^2) (-2*l/(prob n)^2) (fun _ => 1)
  simp only [mul_one] at h
  rw [test,h]
  ring

theorem value_limit {c t : ℝ} (hc : 0≤c) (ht : 0≤t) (l : ℝ) :
    Tendsto (value c t l) atTop (𝓝 (1/2+t/2+(t*c+t^2/2)*l/2)) := by
  have eq (n : ℕ) : value c t l n = 1/2+t/2+(t*c+t^2/2)*((l+prob n)/2)+
      (l+prob n/2)*scaledResidual c t (prob n) - l*scaledResidual c t (prob (n+1))/2 := by
    rw [value,test,weights_sums _ _ _ _ (fun x => exp (t*rad c x))]
    simp only [scaledResidual,residual,prob_succ]
    simp only [rad,zero_pow (by decide : 2≠0),mul_zero,zero_add,Real.exp_zero,mul_one]
    field_simp [(prob_pos n).ne']
    ring
  rw [show value c t l = _ from funext eq]
  have R := residual_limit hc ht
  have S := R.comp (tendsto_add_atTop_nat 1)
  have W := (((prob_limit.const_add l).div_const 2).const_mul (t*c+t^2/2)).const_add (1/2+t/2)
  simpa [Function.comp_def,mul_div_assoc] using
    ((W.add (((prob_limit.div_const 2).const_add l).mul R)).sub ((S.const_mul l).div_const 2))

set_option maxHeartbeats 800000 in
theorem energy_limit {c t : ℝ} (ht : 0≤t) (l : ℝ) :
    Tendsto (energy c t l) atTop (𝓝 (1/4+t/2+t^2*l^2/2)) := by
  have eq (n : ℕ) : energy c t l n = 1/4+t/2+t^2*(l+prob n)^2/2+
      (l+prob n/2)^2*(tailTerm (2*t) (prob n)+diag c t (prob n)) -
      4*l*(l+prob n/2)*tailTerm t (prob n)+
      l^2*(4*tailTerm (t/2) (prob n)+diag c t (prob n/2)/4) := by
    rw [energy,test,weights_form]
    unfold tailTerm
    simp only [show t/2*prob n^2=t*prob n^2/2 by ring]
    field_simp [(prob_pos n).ne']
    ring
  rw [show energy c t l = _ from funext eq]
  have Z : ContinuousAt (diag c t) 0 := by unfold diag rad; fun_prop
  have Z0 : diag c t 0=0 := by simp [diag,rad]
  have R := Z.tendsto.comp prob_limit
  have S := Z.tendsto.comp (show Tendsto (fun n => prob n/2) atTop (𝓝 0) by simpa using prob_limit.div_const 2)
  rw [Z0] at R S
  have T := (tail_limit (mul_nonneg (by norm_num : (0:ℝ)≤2) ht)).add R
  have U := ((tail_limit (div_nonneg ht (by norm_num : (0:ℝ)≤2))).const_mul 4).add (S.div_const 4)
  have A := ((((prob_limit.const_add l).pow 2).const_mul (t^2)).div_const 2).const_add (1/4+t/2)
  have B := (prob_limit.div_const 2).const_add l
  simpa [Function.comp_def] using
    (((A.add ((B.pow 2).mul T)).sub ((B.const_mul (4*l)).mul (tail_limit ht))).add (U.const_mul (l^2)))

end OnePointGap.Dyadic
