module
public import SolvedProblems.FifthHarmonicCurvature
public import SolvedProblems.FifthHarmonicExterior
public import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section
noncomputable section
namespace FifthDisk
open Set MeasureTheory Real Filter
open scoped ENNReal Topology

def kernel (b : ℝ) (z : ℂ) := exp (-b*Complex.normSq z)/(2*π)
theorem kernel_pos (b : ℝ) (z : ℂ) : 0<kernel b z := by unfold kernel;positivity
theorem ker_gaussian (z : ℂ) : kernel (1/2) z=gaussian z := by unfold kernel gaussian;norm_num;congr 2;ring
theorem ker_psi (z : ℂ) : kernel (3/2) z=exp (-Complex.normSq z)*gaussian z := by
  rw [←ker_gaussian,kernel,kernel,←mul_div_assoc,←exp_add];congr 2;ring
theorem ker_deriv (b : ℝ) (z v : ℂ) (t : ℝ) : HasDerivAt (fun u => kernel b (line z v u)) ((-b*q₁ (line z v t) v)*kernel b (line z v t)) t := by
  convert (((q_deriv z v t).const_mul (-b)).exp.div_const (2*π)) using 1
  · rfl
  · unfold kernel;ring
def g₁ (w v : ℂ) := -(q₁ w v/2)*gaussian w
def g₂ (w v : ℂ) := ((q₁ w v/2)^2-q₂ v/2)*gaussian w
def psi (w : ℂ) := (w^5).re*kernel (3/2) w
def psi₁ (w v : ℂ) := (p₁ w v-3/2*q₁ w v*(w^5).re)*kernel (3/2) w
def psi₂ (w v : ℂ) := (p₂ w v-3*q₁ w v*p₁ w v+((3/2*q₁ w v)^2-3/2*q₂ v)*(w^5).re)*kernel (3/2) w
theorem gauss_deriv (z v : ℂ) (t : ℝ) : HasDerivAt (fun u => gaussian (line z v u)) (g₁ (line z v t) v) t := by
  simp only [←ker_gaussian]
  convert ker_deriv (1/2) z v t using 1
  unfold g₁;rw [ker_gaussian];ring
theorem gauss₁_deriv (z v : ℂ) (t : ℝ) : HasDerivAt (fun u => g₁ (line z v u) v) (g₂ (line z v t) v) t := by
  convert ((q₁_deriv z v t).div_const 2).neg.mul (gauss_deriv z v t) using 1
  · rfl
  · simp only [Pi.neg_apply];unfold g₁ g₂;ring
theorem psi_deriv (z v : ℂ) (t : ℝ) : HasDerivAt (fun u => psi (line z v u)) (psi₁ (line z v t) v) t := by
  convert (p_deriv z v t).mul (ker_deriv (3/2) z v t) using 1
  · rfl
  · unfold psi₁;ring
theorem psi₁_deriv (z v : ℂ) (t : ℝ) : HasDerivAt (fun u => psi₁ (line z v u) v) (psi₂ (line z v t) v) t := by
  convert ((p₁_deriv z v t).sub (((q₁_deriv z v t).const_mul (3/2)).mul (p_deriv z v t))).mul (ker_deriv (3/2) z v t) using 1
  · rfl
  · simp only [Pi.sub_apply,Pi.mul_apply];unfold psi₂;ring
theorem density_split (w : ℂ) : density w=gaussian w+eps*psi w := by unfold density psi h;rw [ker_psi];ring

theorem even_power_bound {r : ℝ} (hr : 0≤r) (k : ℕ) (hk : 0<k) :
    r^(2*k)*exp (-r^2) ≤ ((k:ℝ)/(27/10))^k := by
  have hk' : 0<(k:ℝ) := by exact_mod_cast hk
  have h : r^2≤(k:ℝ)*exp (r^2/k-1) := by
    have hh := add_one_le_exp (r^2/k-1)
    have aux := mul_le_mul_of_nonneg_left hh hk'.le
    calc r^2 = (k:ℝ)*(r^2/k-1+1) := by field_simp <;> ring
         _ ≤ _ := aux
  have b := pow_le_pow_left₀ (sq_nonneg r) h k
  rw [mul_pow,←exp_nat_mul,←pow_mul] at b
  rw [show (k:ℝ)*(r^2/k-1)=r^2-k by field_simp <;> ring,exp_sub,←mul_div_assoc] at b
  rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  have ka : exp (k:ℝ)=exp 1^k := by rw [←exp_nat_mul];simp
  rw [ka,mul_div_right_comm] at b
  apply b.trans
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  rw [←div_pow]
  apply pow_le_pow_left₀ (by positivity)
  gcongr
  linarith [exp_one_gt_d9]
theorem odd_from_even {r l u : ℝ} (hr : 0≤r) (k : ℕ)
    (hl : r^(2*k)*exp (-r^2)≤l) (hu : r^(2*(k+1))*exp (-r^2)≤u) :
    r^(2*k+1)*exp (-r^2)≤(l+u)/2 := by
  rw [show 2*(k+1)=2*k+2 by omega,pow_add] at hu
  rw [pow_succ]
  nlinarith [mul_nonneg (sq_nonneg (r-1)) (mul_nonneg (pow_nonneg hr (2*k)) (exp_pos (-r^2)).le)]
theorem profile_bounds {r : ℝ} (hr : 0≤r) :
    r^3*exp (-r^2)≤1/2 ∧ r^4*exp (-r^2)≤3/5 ∧ r^5*exp (-r^2)≤1 ∧
    r^6*exp (-r^2)≤7/5 ∧ r^7*exp (-r^2)≤7/2 := by
  have e₁ := even_power_bound hr 1 (by norm_num)
  have e₂ := even_power_bound hr 2 (by norm_num)
  have e₃ := even_power_bound hr 3 (by norm_num)
  have e₄ := even_power_bound hr 4 (by norm_num)
  have o₃ := odd_from_even hr 1 e₁ e₂
  have o₅ := odd_from_even hr 2 e₂ e₃
  have o₇ := odd_from_even hr 3 e₃ e₄
  norm_num at *
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem jet_polys (w v : ℂ) (hv : ‖v‖=1) :
    |(w^5).re|≤‖w‖^5 ∧ |p₁ w v|≤5*‖w‖^4 ∧ |p₂ w v|≤20*‖w‖^3 ∧ |q₁ w v|≤2*‖w‖ ∧ q₂ v=2 := by
  refine ⟨(Complex.abs_re_le_norm _).trans_eq (norm_pow _ _),?_,?_,?_,by simp [q₂,hv]⟩
  · apply (Complex.abs_re_le_norm _).trans_eq;rw [norm_mul,norm_mul,norm_pow,hv];norm_num
  · apply (Complex.abs_re_le_norm _).trans_eq;rw [norm_mul,norm_mul,norm_pow,norm_pow,hv];norm_num
  · unfold q₁;rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul,norm_star,hv,mul_one])
theorem psi_jet_bounds (w v : ℂ) (hv : ‖v‖=1) :
    |psi w|≤gaussian w ∧ |psi₁ w v|≤8*gaussian w ∧ |psi₂ w v|≤80*gaussian w := by
  obtain ⟨hp,hp₁,hp₂,hq,hq₂⟩ := jet_polys w v hv
  obtain ⟨e₃,e₄,e₅,e₆,e₇⟩ := profile_bounds (norm_nonneg w)
  let r := ‖w‖
  have a : |3/2*q₁ w v*(w^5).re|≤(3/2)*(2*r)*r^5 := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3/2)];gcongr
  have b : |3*q₁ w v*p₁ w v|≤3*(2*r)*(5*r^4) := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)];gcongr
  have c : |(3/2*q₁ w v)^2-3/2*q₂ v|≤((3/2)*(2*r))^2+3 := by
    apply (abs_sub _ _).trans
    rw [abs_pow,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3/2),hq₂]
    norm_num;gcongr
  have d : |((3/2*q₁ w v)^2-3/2*q₂ v)*(w^5).re|≤(((3/2)*(2*r))^2+3)*r^5 := by
    rw [abs_mul];gcongr
  have b₁ : |p₁ w v-3/2*q₁ w v*(w^5).re|≤5*r^4+3*r^6 := by
    linarith [abs_sub (p₁ w v) (3/2*q₁ w v*(w^5).re)]
  have b₂ : |p₂ w v-3*q₁ w v*p₁ w v + ((3/2*q₁ w v)^2-3/2*q₂ v)*(w^5).re| ≤ 20*r^3+33*r^5+9*r^7 := by
    linarith [abs_add_le (p₂ w v-3*q₁ w v*p₁ w v) (((3/2*q₁ w v)^2-3/2*q₂ v)*(w^5).re),abs_sub (p₂ w v) (3*q₁ w v*p₁ w v)]
  unfold psi psi₁ psi₂
  simp only [abs_mul,abs_of_pos (kernel_pos _ _),ker_psi,←mul_assoc]
  rw [Complex.normSq_eq_norm_sq]
  simp only [abs_of_pos (exp_pos _),abs_of_pos (gaussian_pos _)]
  refine ⟨?_,?_,?_⟩
  · conv_rhs => rw [←one_mul (gaussian w)]
    apply mul_le_mul_of_nonneg_right _ (gaussian_pos _).le
    exact (mul_le_mul_of_nonneg_right hp (exp_pos _).le).trans e₅
  · apply mul_le_mul_of_nonneg_right _ (gaussian_pos _).le
    apply (mul_le_mul_of_nonneg_right b₁ (exp_pos _).le).trans
    dsimp [r];linarith
  · apply mul_le_mul_of_nonneg_right _ (gaussian_pos _).le
    apply (mul_le_mul_of_nonneg_right b₂ (exp_pos _).le).trans
    dsimp [r];linarith

theorem kernel_gap (w : ℂ) : gaussian w = exp (-(‖w‖/2)^2)*kernel (1/4) w := by
  rw [←ker_gaussian];unfold kernel;rw [←mul_div_assoc,←exp_add,Complex.normSq_eq_norm_sq];congr 2;ring
theorem gaussian_jet_bounds (w v : ℂ) (hv : ‖v‖=1) :
    |g₁ w v|≤2*kernel (1/4) w ∧ |g₂ w v|≤3*kernel (1/4) w := by
  obtain ⟨_,_,_,hq,hq₂⟩ := jet_polys w v hv
  let r := ‖w‖/2
  have hr : 0≤r := by dsimp [r];positivity
  have e₂ := even_power_bound hr 1 (by norm_num)
  norm_num at e₂
  have e₀ : exp (-r^2)≤1 := by rw [←exp_zero];apply exp_le_exp.mpr;linarith [sq_nonneg r]
  have a : |q₁ w v/2|≤‖w‖ := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)];linarith
  have b : |(q₁ w v/2)^2-q₂ v/2|≤‖w‖^2+1 := by
    apply (abs_sub _ _).trans
    rw [abs_pow,hq₂];norm_num;simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) a 2
  have r₀ : ‖w‖*exp (-r^2)≤2 := by
    have poly := mul_nonneg (sq_nonneg (r-1)) (exp_pos (-r^2)).le
    change ‖w‖*exp (-r^2)≤2
    rw [show ‖w‖=2*r by dsimp [r];ring];linarith
  have r₂ : (‖w‖^2+1)*exp (-r^2)≤3 := by rw [show ‖w‖=2*r by dsimp [r];ring];linarith
  unfold g₁ g₂
  simp only [abs_mul,abs_neg,abs_of_pos (gaussian_pos _),kernel_gap,←mul_assoc,abs_of_pos (exp_pos _),abs_of_pos (kernel_pos _ _)]
  exact ⟨mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right a (exp_pos _).le).trans r₀) (kernel_pos _ _).le,
    mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right b (exp_pos _).le).trans r₂) (kernel_pos _ _).le⟩
end FifthDisk
