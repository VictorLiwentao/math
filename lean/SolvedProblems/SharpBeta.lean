module

public import SolvedProblems.SharpRadiusSections
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The beta comparison on the logarithmic layer variable. -/
@[expose] public section
noncomputable section
namespace IsotropicRadius.Power
open Set Real MeasureTheory Filter Topology

def u (m : ℕ) (s : ℝ) := 1 - exp (-(s / m))
def cut (m : ℕ) (r : ℝ) := -(m:ℝ) * log (1-r)
def beta (m d : ℕ) (s : ℝ) := exp (-s) * u m s ^ d
def a (d m : ℕ) := level d / level (d+m)

variable {m d : ℕ}

theorem u_mem (hm : 0 < m) {s : ℝ} (hs : 0 < s) : u m s ∈ Ioo (0:ℝ) 1 :=
  ⟨sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos hs (by positivity)))), sub_lt_self _ (exp_pos _)⟩

theorem u_cut (hm : 0 < m) {r : ℝ} (hr : r < 1) : u m (cut m r) = r := by
  have h : (m:ℝ) ≠ 0 := by positivity
  unfold u cut
  rw [show -(-(m:ℝ)*log (1-r)/m) = log (1-r) by field_simp,exp_log (sub_pos.mpr hr)]
  ring

theorem cut_u (hm : 0 < m) (s : ℝ) : cut m (u m s) = s := by
  have h : (m:ℝ) ≠ 0 := by positivity
  simp only [cut,u,sub_sub_cancel,log_exp]
  field_simp

theorem cut_nonneg {r : ℝ} (hr : r ∈ Ico (0:ℝ) 1) : 0 ≤ cut m r :=
  mul_nonneg_of_nonpos_of_nonpos (by simp) (log_nonpos (sub_pos.mpr hr.2).le (sub_le_self _ hr.1))

theorem cut_mono (m : ℕ) : MonotoneOn (cut m) (Ico 0 1) :=
  fun _ _ _ ht h => mul_le_mul_of_nonpos_left (log_le_log (sub_pos.mpr ht.2)
    (sub_le_sub_left h _)) (by simp)

theorem cut_exp {r : ℝ} (hr : r < 1) : exp (-cut m r) = (1-r)^m := by
  rw [cut,neg_mul,neg_neg,Real.exp_nat_mul,Real.exp_log (sub_pos.mpr hr)]

theorem a_mem (d : ℕ) (hm : 0 < m) : a d m ∈ Ioo (0:ℝ) 1 := by
  refine ⟨div_pos (gamma_level _).1 (gamma_level _).1,(div_lt_one (gamma_level _).1).mpr ?_⟩
  have h : (0:ℝ) < m := by positivity
  apply Real.sqrt_lt_sqrt (by positivity)
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) h.le]

theorem beta_int (hm : 0 < m) (d : ℕ) : Integrable (beta m d) positiveRay := by
  have h : Integrable (fun s => Real.exp (-s)) positiveRay := by
    have hi := gamma_integrable 0
    unfold gammaTerm at hi
    simpa using hi
  refine h.mul_bdd (g:=fun s => u m s ^ d) (c:=(1:ℝ)) ?_ ?_
  · unfold u
    exact (by fun_prop : Continuous (fun s : ℝ => (1-exp (-(s/m)))^d)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with s hs
    have z := u_mem hm hs
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg z.1.le _)]
    exact pow_le_one₀ z.1.le z.2.le

def moment (m d : ℕ) := ∫ s,beta m d s ∂positiveRay

theorem recurrence (hm : 0 < m) (d : ℕ) :
    moment m (d+1) = (((d:ℝ)+1)/((d:ℝ)+m+1)) * moment m d := by
  have mm : (0:ℝ) < m := by positivity
  let R := ((d:ℝ)+1)/m
  let g := fun s => R * beta m d s - (1+R)*beta m (d+1) s
  have diff (x : ℝ) (_ : x ∈ Ici (0:ℝ)) : HasDerivAt (beta m (d+1)) (g x) x := by
    have du := ((((hasDerivAt_id' x).div_const (m:ℝ)).neg).exp).const_sub (1:ℝ)
    have dx := ((hasDerivAt_id' x).neg.exp).mul (du.pow (d+1))
    convert dx using 1 <;> try rfl
    simp only [g,R,beta,u, Pi.neg_apply,Pi.pow_apply, Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ]
    ring
  have tend : Tendsto (beta m (d+1)) atTop (𝓝 0) := by
    have ht : Tendsto (fun s : ℝ => s / (m:ℝ)) atTop atTop :=
      tendsto_id.atTop_div_const mm
    have hu : Tendsto (u m) atTop (𝓝 (1-0)) :=
      tendsto_const_nhds.sub (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht)
    unfold beta
    simpa only [zero_mul] using (Real.tendsto_exp_neg_atTop_nhds_zero.mul (hu.pow (d+1)))
  have i := (beta_int hm d).const_mul R
  have j := (beta_int hm (d+1)).const_mul (1+R)
  have calc0 := integral_Ioi_of_hasDerivAt_of_tendsto' diff (i.sub j) tend
  change (∫ s,R*beta m d s - (1+R)*beta m (d+1) s ∂positiveRay) = _ at calc0
  rw [integral_sub i j,integral_const_mul,integral_const_mul,show beta m (d+1) 0 = 0 by simp [beta,u]] at calc0
  change R * moment m d - (1+R) * moment m (d+1) = 0-0 at calc0
  unfold R at calc0
  field_simp at calc0 ⊢
  linarith

theorem moment_sq (d : ℕ) (hm : 0 < m) :
    moment m (d+2) = (a d m)^2 * moment m d := by
  rw [recurrence hm (d+1),recurrence hm d,a,div_pow,(gamma_level d).2.2,(gamma_level (d+m)).2.2]
  push_cast
  field_simp
  ring

theorem betaV (hm : 0 < m) (k : ℕ) {V : ℝ → ℝ} (meas : Measurable V)
    {C : ℝ} (bounded : ∀ s,0<s → |V s| ≤ C) :
    Integrable (fun s => beta m k s * V s) positiveRay := by
  apply (beta_int hm k).mul_bdd meas.aestronglyMeasurable (c:=C)
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with s hs using bounded s hs

theorem second (d : ℕ) (hm : 0 < m) {V : ℝ → ℝ} (meas : Measurable V)
    {C : ℝ} (bounded : ∀ s,0<s → |V s| ≤ C)
    (ratio : AntitoneOn (fun r => V (cut m r)/r^d) (Ioo 0 1)) :
    (∫ s,beta m 2 s * V s ∂positiveRay) ≤ a d m ^ 2 * (∫ s,exp (-s)*V s ∂positiveRay) := by
  let b := a d m
  have hb : b ∈ Ioo (0:ℝ) 1 := a_mem d hm
  let q := V (cut m b)/b^d
  have cmp (s : ℝ) (hs : 0 < s) : beta m 2 s*V s-b^2*(beta m 0 s*V s) ≤
      q*beta m (d+2) s-(q*b^2)*beta m d s := by
    have hs' := u_mem hm hs
    have sp := pow_pos hs'.1 d
    rw [show q*beta m (d+2) s-(q*b^2)*beta m d s =
        exp (-s)*(u m s^2-b^2)*(q*u m s^d) by unfold beta; rw [pow_add]; ring,
      show beta m 2 s*V s-b^2*(beta m 0 s*V s) =
        exp (-s)*(u m s^2-b^2)*V s by unfold beta; rw [pow_zero]; ring]
    rcases le_total (u m s) b with h|h
    · have t : q ≤ V (cut m (u m s))/u m s^d := ratio hs' hb h
      rw [cut_u hm] at t
      apply mul_le_mul_of_nonpos_left ((le_div_iff₀ sp).mp t)
      exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr (pow_le_pow_left₀ hs'.1.le h _))
    · have t : V (cut m (u m s))/u m s^d ≤ q := ratio hb hs' h
      rw [cut_u hm] at t
      apply mul_le_mul_of_nonneg_left ((div_le_iff₀ sp).mp t)
      exact mul_nonneg (exp_pos _).le (sub_nonneg.mpr (pow_le_pow_left₀ hb.1.le h _))
  have l := betaV hm 2 meas bounded
  have j := (betaV hm 0 meas bounded).const_mul (b^2)
  have r := (beta_int hm (d+2)).const_mul q
  have t := (beta_int hm d).const_mul (q*b^2)
  have h:=integral_mono_ae (l.sub j) (r.sub t)
    (by filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with s hs using cmp _ hs)
  simp only [Pi.sub_apply] at h
  have mm := moment_sq d hm
  unfold moment at mm
  rw [integral_sub l j,integral_sub r t,integral_const_mul,integral_const_mul,integral_const_mul,mm] at h
  simp only [b,show beta m 0 = fun s => exp (-s) by funext; simp [beta]] at h
  linarith only [h]

theorem affine (d : ℕ) (hm : 0 < m) {V : ℝ → ℝ} (meas : Measurable V)
    {C : ℝ} (bounded : ∀ s,0<s → |V s| ≤ C) (non : ∀ s, 0 ≤ V s)
    (ratio : AntitoneOn (fun r => V (cut m r)/r^d) (Ioo 0 1))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Integrable (fun s => (A+B*u m s)^2*(exp (-s)*V s)) positiveRay ∧
    (∫ s,(A+B*u m s)^2*(exp (-s)*V s) ∂positiveRay) ≤
    (A+B*a d m)^2*(∫ s,exp (-s)*V s ∂positiveRay) := by
  let b := a d m
  have hb : 0 < b := (a_mem d hm).1
  have i0 := betaV hm 0 meas bounded
  simp only [show beta m 0 = fun s => exp (-s) by funext; simp [beta]] at i0
  have i2 := betaV hm 2 meas bounded
  let C₀ := A*(A+B*b)
  let C₂ := B*(A+B*b)/b
  have i := (i0.const_mul C₀).add (i2.const_mul C₂)
  have cmp (s : ℝ) : (A+B*u m s)^2*(exp (-s)*V s) ≤
      C₀*(exp (-s)*V s)+C₂*(beta m 2 s*V s) := by
    rw [show C₀*(exp (-s)*V s)+C₂*(beta m 2 s*V s) = (C₀+C₂*u m s^2)*(exp (-s)*V s) by unfold beta;ring]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (exp_pos _).le (non s))
    unfold C₀ C₂
    field_simp
    nlinarith only [mul_nonneg (mul_nonneg hA hB) (sq_nonneg (u m s-b))]
  have hnon (s : ℝ) := mul_nonneg (sq_nonneg (A+B*u m s)) (mul_nonneg (exp_pos (-s)).le (non s))
  have hi := i.mono' (f:=fun s => (A+B*u m s)^2*(exp (-s)*V s))
    (by unfold u;exact (by fun_prop : Measurable (fun s => (A+B*(1-exp (-(s/m))))^2*(exp (-s)*V s))).aestronglyMeasurable)
    (.of_forall fun s => by rw [Real.norm_eq_abs,abs_of_nonneg (hnon s)]; exact cmp s)
  refine ⟨hi,(integral_mono hi i cmp).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (i0.const_mul C₀) (i2.const_mul C₂),integral_const_mul,integral_const_mul]
  apply (add_le_add_right (mul_le_mul_of_nonneg_left (second d hm meas bounded ratio)
    (show 0 ≤ C₂ by unfold C₂; positivity)) _).trans
  apply le_of_eq
  change C₀ * _ + C₂ * (b^2 * _) = (A+B*b)^2*_
  unfold C₀ C₂
  field_simp
end IsotropicRadius.Power
