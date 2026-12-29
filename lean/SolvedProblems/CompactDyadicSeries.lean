module

public import SolvedProblems.CompactTractableMagnitudeGap

/-! A sharp interpolant for one Bernoulli branch of the dyadic example. -/

@[expose] public section
noncomputable section
namespace OnePointGap.Dyadic
open Finset Real Filter Topology

def correction (c t : ℝ) := c*(1+c)*exp (t*(1+c))
def rem (c t s : ℝ) := exp (t*rad c s) - exp (t*s) - t*c*s^2

theorem rem_bounds {c t s : ℝ} (hc : 0≤c) (ht : 0≤t) (hs : 0≤s) (hs' : s≤1) :
    0 ≤ rem c t s ∧ rem c t s ≤ t^2*s^3*correction c t := by
  have e : exp (t*rad c s) = exp (t*s)*exp (t*c*s^2) := by
    rw [← Real.exp_add]; unfold rad; congr 1; ring
  have E : exp (t*s) = exp (t*rad c s)*exp (-(t*c*s^2)) := by
    rw [← Real.exp_add]; unfold rad; congr 1; ring
  have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t*c*s^2)) (exp_pos (t*s)).le
  have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(t*c*s^2))) (exp_pos (t*rad c s)).le
  rw [← e] at h₁
  rw [← E] at h₂
  have H : t*rad c s ≤ t*s*(1+c) := by
    unfold rad; nlinarith [mul_nonneg (mul_nonneg (mul_nonneg ht hc) hs) (sub_nonneg.mpr hs')]
  have h' : t*rad c s ≤ t*(1+c) := by
    nlinarith [mul_nonneg (mul_nonneg ht (show 0 ≤ 1+c by linarith)) (sub_nonneg.mpr hs')]
  have h₃ := exp_tail (show 0 ≤ t*rad c s by unfold rad; positivity) 1
  norm_num [sum_range_succ] at h₃
  have h₄ := mul_le_mul H (Real.exp_le_exp.mpr h') (exp_pos _).le (by positivity)
  unfold rem correction
  constructor
  · nlinarith only [h₁,mul_le_mul_of_nonneg_right (Real.one_le_exp (mul_nonneg ht hs))
      (show 0≤t*c*s^2 by positivity)]
  · have L : exp (t*rad c s)-1 ≤ t*s*(1+c)*exp (t*(1+c)) := by linarith [h₃.2]
    nlinarith only [h₂,mul_le_mul_of_nonneg_right L (show 0≤t*c*s^2 by positivity)]

theorem series_bound {I : Type*} (F : Finset I) (a x : I → ℝ) (c l : ℝ)
    {t : ℝ} (ht : 0≤t) :
    2*l*(∑ i ∈ F, a i * exp (t*x i)) + 2*l*t*c*moment F a x 2 +
      ((∑ i ∈ F,a i)-l)^2 ≤
    form F a (fun i j => exp (2*t*x i*x j)) + l^2*(exp (t/2)+c*t/2+c^2/2) := by
  let M := moment F a x
  have H := hasSum_sum (s:=F) (fun i _ => (exp_series (t*x i)).mul_left (a i))
  have H' : HasSum (fun k : ℕ => (t^k/k.factorial)*M k) (∑ i ∈ F, a i * exp (t*x i)) := by
    apply H.congr_fun
    intro k
    simp only [M,moment,Finset.mul_sum,mul_pow]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have P := ((quadratic_series t F a x).add ((exp_series (t/2)).mul_left (l^2))).sub
    (H'.mul_left (2*l))
  have C := P.summable.sum_le_tsum (Finset.range 3) (fun k _ => by
    have sq := mul_nonneg (show 0≤(2*t)^k/(k.factorial:ℝ) by positivity)
      (sq_nonneg (M k-l*(1/2:ℝ)^k))
    change 0 ≤ (2*t)^k/(k.factorial:ℝ)*(M k)^2+l^2*((t/2)^k/k.factorial) -
        2*l*(t^k/k.factorial*M k)
    convert sq using 1
    rw [mul_pow,div_pow,div_pow,one_pow]
    field_simp
    ring)
  rw [P.tsum_eq] at C
  norm_num [Finset.sum_range_succ,Nat.factorial,show moment F a x=M from rfl] at C
  have h0 : M 0 = ∑ i ∈ F,a i := by simp [M,moment]
  simp only [← h0,show moment F a x=M from rfl]
  nlinarith only [C,mul_nonneg ht (sq_nonneg (2*M 1-l)),sq_nonneg (2*t*M 2-l*(t/2+c))]

end OnePointGap.Dyadic
