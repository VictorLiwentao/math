module

public import SolvedProblems.InformationProfileBodies
public import SolvedProblems.InformationGammaComparison
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section
noncomputable section
namespace ProcessInformation
open MeasureTheory ProbabilityTheory Real Set Filter InformationFluctuations
open scoped Topology ENNReal

def trunc : Set ℝ := Icc (-1) 1
def amp (m : ℕ) := (16*sqrt m)⁻¹
def stepLog (m : ℕ) (z : ℝ) := log (1+amp m*z)
def energy (m j : ℕ) (z : ℝ) := z^2/2+j*stepLog m z

theorem amp_pos {m : ℕ} (hm : 0<m) : 0<amp m := by unfold amp; positivity

theorem amp_le {m : ℕ} (hm : 0<m) : amp m ≤ 1/16 := by
  have h : (1:ℝ)≤sqrt m := by rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hm
  unfold amp
  rw [inv_le_comm₀ (by positivity) (by norm_num)]
  norm_num;linarith

theorem width_pos {m : ℕ} (hm : 0<m) {z : ℝ} (hz : z∈trunc) : 0<1+amp m*z := by
  have h := mul_le_mul_of_nonneg_left hz.1 (amp_pos hm).le
  nlinarith [amp_le hm]

theorem log_approx {x : ℝ} (h : |x|≤1/2) : |log (1+x)-x|≤2*x^2 := by
  obtain ⟨lo,hi⟩ := abs_le.mp h
  have p : 0<1+x := by linarith
  have U := Real.log_le_sub_one_of_pos p
  have L := Real.log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [Real.log_inv] at L
  have B : -log (1+x)*(1+x)≤ -x := by
    have H := mul_le_mul_of_nonneg_right L p.le
    rw [sub_mul,inv_mul_cancel₀ p.ne',one_mul] at H;linarith
  apply abs_le.mpr;constructor
  · by_contra! bad
    have cc := mul_lt_mul_of_pos_right bad p
    nlinarith [mul_nonneg (sq_nonneg x) (by linarith : 0≤1+2*x)]
  · nlinarith [sq_nonneg x]

theorem log_bound {m : ℕ} (hm : 0<m) {z : ℝ} (hz : z∈trunc) :
    |stepLog m z| ≤ 2*amp m := by
  have az := abs_le.mpr hz
  have ha := amp_pos hm
  have c : |amp m*z|≤amp m := by rw [abs_mul,abs_of_pos ha];nlinarith [mul_le_mul_of_nonneg_left (show |z|≤1 from az) ha.le]
  have b := log_approx (x:=amp m*z) (c.trans (by linarith [amp_le hm]))
  have d := sq_le_sq₀ (abs_nonneg _) ha.le |>.mpr c
  rw [sq_abs] at d
  change |log (1+amp m*z)|≤_
  have t := abs_sub_le (log (1+amp m*z)) (amp m*z) 0
  simp only [sub_zero] at t
  nlinarith [mul_nonneg ha.le (sub_nonneg.mpr (amp_le hm))]

theorem energy_convex {m j : ℕ} (hm : 0<m) (hj : j≤m) :
    ConvexOn ℝ trunc (energy m j) := by
  let a := amp m
  let D (z : ℝ) := z + j*(a/(1+a*z))
  have dz {z : ℝ} (hz : z∈trunc) : HasDerivAt (energy m j) (D z) z := by
    have p : 1+a*z≠0 := (width_pos hm hz).ne'
    have h := ((((hasDerivAt_id z).pow 2).div_const 2).add
      (((((hasDerivAt_id z).const_mul a).const_add 1).log p).const_mul (j:ℝ)))
    convert h using 1 <;> (try funext x) <;> dsimp [energy,stepLog,D,a] <;> ring
  have dd {z : ℝ} (hz : z∈trunc) : HasDerivAt D (1-j*a^2/(1+a*z)^2) z := by
    have p : 1+a*z≠0 := (width_pos hm hz).ne'
    have h := (hasDerivAt_id z).add (((((hasDerivAt_id z).const_mul a).const_add 1).inv p).const_mul ((j:ℝ)*a))
    convert h using 1 <;> (try funext x) <;> dsimp [D] <;> ring
  apply convexOn_of_deriv2_nonneg (convex_Icc _ _) (fun z hz => (dz hz).continuousAt.continuousWithinAt)
  · intro z hz;exact (dz (interior_subset hz)).differentiableAt.differentiableWithinAt
  · intro z hz
    have mem : z∈trunc := interior_subset hz
    have eq : deriv (energy m j) =ᶠ[𝓝 z] D :=
      Filter.mem_of_superset (isOpen_interior.mem_nhds hz) (fun x h => (dz (interior_subset h)).deriv)
    exact (eq.hasDerivAt_iff.mpr (dd mem)).differentiableAt.differentiableWithinAt
  · intro z hz
    have mem : z∈trunc := interior_subset hz
    have eq : deriv (energy m j) =ᶠ[𝓝 z] D :=
      Filter.mem_of_superset (isOpen_interior.mem_nhds hz) (fun x h => (dz (interior_subset h)).deriv)
    rw [Function.iterate_succ_apply',Function.iterate_one,(eq.hasDerivAt_iff.mpr (dd mem)).deriv]
    have W := width_pos hm mem
    have small := amp_le hm
    have A : (m:ℝ)*a^2=1/256 := by dsimp [a,amp]; field_simp; nlinarith [Real.sq_sqrt (x:=(m:ℝ)) (by positivity)]
    have J := mul_le_mul_of_nonneg_right (show (j:ℝ)≤m by exact_mod_cast hj) (sq_nonneg a)
    have lower := mul_le_mul_of_nonneg_left mem.1 (amp_pos hm).le
    change 0≤1-j*(amp m)^2/(1+amp m*z)^2
    rw [sub_nonneg,div_le_iff₀ (sq_pos_of_pos W),one_mul]
    dsimp [a] at *
    nlinarith [sq_nonneg (amp m*z), mem.1]

end ProcessInformation
