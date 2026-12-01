module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Distributions.Geometric

@[expose] public section
noncomputable section

section
namespace SpatialPowerQuantiles
open MeasureTheory Set
open scoped InnerProductSpace
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {d : ℕ}

def loss (p : ℝ) (w z : Space d) : ℝ := ‖z‖^p + ‖z‖^(p-1)*⟪w,z⟫_ℝ

def objective (P : Measure (Space d)) (p : ℝ) (w c : Space d) :=
  ∫ z, loss p w (z-c)-loss p w z ∂P

def transverse (w z : Space d) := ‖z‖^2-⟪w,z⟫_ℝ^2

theorem inner_bound {w : Space d} (hw : ‖w‖≤1) (z : Space d) : |⟪w,z⟫_ℝ|≤‖z‖ :=
  (abs_real_inner_le_norm _ _).trans (by simpa using mul_le_mul_of_nonneg_right hw (norm_nonneg z))

theorem transverse_nonneg {w : Space d} (hw : ‖w‖≤1) (z : Space d) : 0≤transverse w z := by
  have h := inner_bound hw z
  unfold transverse
  nlinarith [sq_abs ⟪w,z⟫_ℝ, mul_self_le_mul_self (abs_nonneg _) h]

theorem transverse_pair {w : Space d} (hw : ‖w‖≤1) (x y : Space d) :
    transverse w (x-y) ≤ 2*transverse w x + 2*transverse w y := by
  have h := transverse_nonneg hw (x+y)
  unfold transverse at *
  rw [norm_add_sq_real,inner_add_right] at h
  rw [norm_sub_sq_real,inner_sub_right]
  nlinarith only [h]

theorem rpow_step {a q : ℝ} (ha : 0≤a) (hq : 0≤q) : a^(q+1) = a^q*a := by
  rw [Real.rpow_add_of_nonneg ha hq zero_le_one,Real.rpow_one]

theorem loss_factor {p : ℝ} (hp : 1≤p) (w z : Space d) :
    loss p w z = ‖z‖^(p-1)*(‖z‖+⟪w,z⟫_ℝ) := by
  unfold loss
  have h := rpow_step (norm_nonneg z) (sub_nonneg.mpr hp)
  rw [sub_add_cancel] at h
  rw [h]
  ring

theorem loss_bounds {p : ℝ} (hp : 1≤p) {w : Space d} (hw : ‖w‖≤1) (z : Space d) :
    0≤loss p w z ∧ loss p w z≤2*‖z‖^p := by
  have h := abs_le.mp (inner_bound hw z)
  have hn := Real.rpow_nonneg (norm_nonneg z) (p-1)
  have hpow := rpow_step (norm_nonneg z) (sub_nonneg.mpr hp)
  rw [sub_add_cancel] at hpow
  rw [loss_factor hp,hpow]
  exact ⟨mul_nonneg hn (by linarith),by nlinarith [mul_le_mul_of_nonneg_left h.2 hn]⟩

theorem loss_transverse {p : ℝ} (hp : 2≤p) (w z : Space d) :
    ‖z‖^(p-2)*transverse w z ≤ 2*loss p w z := by
  rw [loss_factor (by linarith : 1≤p)]
  have h := rpow_step (norm_nonneg z) (sub_nonneg.mpr hp)
  rw [show p-2+1=p-1 by ring] at h
  rw [h]; unfold transverse
  nlinarith [mul_nonneg (Real.rpow_nonneg (norm_nonneg z) (p-2)) (sq_nonneg (‖z‖+⟪w,z⟫_ℝ))]

theorem pow_lipschitz {q a b L : ℝ} (hq : 1≤q) (ha : 0≤a) (hb : 0≤b) (haL : a≤L) (hbL : b≤L) :
    |a^q-b^q| ≤ (q*L^(q-1))*|a-b| := by
  apply (convex_Icc (0:ℝ) L).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=fun x : ℝ => x^q) (f':=fun x : ℝ => q*x^(q-1))
    (fun x _ => (Real.hasDerivAt_rpow_const (Or.inr hq)).hasDerivWithinAt) _ ⟨hb,hbL⟩ ⟨ha,haL⟩
  intro x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hx.1 _))]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1 hx.2 (by linarith)) (by linarith)

end SpatialPowerQuantiles
end

section
namespace SpatialPowerQuantiles
open MeasureTheory Set
open scoped InnerProductSpace
variable {d : ℕ}

theorem loss_difference {p L : ℝ} (hp : 2≤p) {w x y : Space d} (hw : ‖w‖≤1) (hx : ‖x‖≤L) (hy : ‖y‖≤L) :
    |loss p w x-loss p w y| ≤ 2*p*L^(p-1)*‖x-y‖ := by
  let q := p-1
  have hq : 1≤q := by dsimp [q]; linarith
  have l0 : 0≤L := (norm_nonneg x).trans hx
  have d0 : 0≤‖x-y‖ := norm_nonneg _
  have hx' : ‖x‖^q ≤ L^q := Real.rpow_le_rpow (norm_nonneg _) hx (by linarith)
  have dist₁ : |‖x‖-‖y‖| ≤ ‖x-y‖ := abs_norm_sub_norm_le ..
  have dist₂ : |⟪w,x⟫_ℝ-⟪w,y⟫_ℝ| ≤ ‖x-y‖ := by rw [←inner_sub_right]; exact inner_bound hw _
  have dxy : |(‖x‖+⟪w,x⟫_ℝ)-(‖y‖+⟪w,y⟫_ℝ)| ≤ 2*‖x-y‖ := by
    rw [show (‖x‖+⟪w,x⟫_ℝ)-(‖y‖+⟪w,y⟫_ℝ)=(‖x‖-‖y‖)+(⟪w,x⟫_ℝ-⟪w,y⟫_ℝ) by ring]
    linarith [abs_add_le (‖x‖-‖y‖) (⟪w,x⟫_ℝ-⟪w,y⟫_ℝ)]
  have ybound : |‖y‖+⟪w,y⟫_ℝ| ≤ 2*L := by
    have h := abs_add_le ‖y‖ ⟪w,y⟫_ℝ
    rw [abs_of_nonneg (norm_nonneg y)] at h
    linarith [inner_bound hw y]
  have powb : |‖x‖^q-‖y‖^q| ≤ q*L^(q-1)*‖x-y‖ :=
    (pow_lipschitz hq (norm_nonneg _) (norm_nonneg _) hx hy).trans
      (mul_le_mul_of_nonneg_left dist₁ (by positivity))
  rw [loss_factor (by linarith : 1≤p),loss_factor (by linarith : 1≤p)]
  change |‖x‖^q*(‖x‖+⟪w,x⟫_ℝ)-‖y‖^q*(‖y‖+⟪w,y⟫_ℝ)| ≤ _
  calc
    _ = |‖x‖^q*((‖x‖+⟪w,x⟫_ℝ)-(‖y‖+⟪w,y⟫_ℝ)) + (‖x‖^q-‖y‖^q)*(‖y‖+⟪w,y⟫_ℝ)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ L^q*(2*‖x-y‖) + (q*L^(q-1)*‖x-y‖)*(2*L) := by
      rw [abs_mul,abs_mul,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) q)]
      exact add_le_add (mul_le_mul hx' dxy (abs_nonneg _) (Real.rpow_nonneg l0 _))
        (mul_le_mul powb ybound (abs_nonneg _) (by positivity))
    _ = 2*p*L^(p-1)*‖x-y‖ := by
      have s := rpow_step l0 (sub_nonneg.mpr hq)
      rw [sub_add_cancel] at s
      calc _ = 2*(1+q)*L^q*‖x-y‖ := by rw [s]; ring
           _ = _ := by dsimp [q]; ring

theorem loss_continuous {p : ℝ} (hp : 2≤p) (w : Space d) : Continuous (loss p w) := by
  unfold loss
  fun_prop (disch := first | positivity | linarith)

theorem transverse_cont : Continuous (fun v : Space d × Space d => transverse v.1 v.2) := by
  unfold transverse; fun_prop

/-- Almost-sure containment in an affine line, including containment in a singleton. -/
def Noncollinear (P : Measure (Space d)) : Prop :=
  ∀ a u : Space d, ¬ ∀ᵐ x ∂P, ∃ t : ℝ, x = a+t • u

theorem transverse_zero {w z : Space d} (hw : ‖w‖≤1) (hz : transverse w z=0) :
    z=⟪w,z⟫_ℝ • w := by
  have hin : 0≤⟪w,z⟫_ℝ^2 := sq_nonneg _
  have hw2 : ‖w‖^2≤1 := by nlinarith [norm_nonneg w]
  have h := norm_sub_sq_real z (⟪w,z⟫_ℝ • w)
  rw [real_inner_smul_right,real_inner_comm z w,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at h
  rw [←real_inner_comm z w] at h
  unfold transverse at hz
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith [mul_le_mul_of_nonneg_left hw2 hin,norm_nonneg (z-⟪w,z⟫_ℝ • w)]

end SpatialPowerQuantiles
end

section
namespace SpatialPowerQuantiles
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology
variable {d : ℕ}

def tailConstant (p : ℝ) := 2*p*(3:ℝ)^(p-1)*(2:ℝ)^(3-p)
def coefficient (p : ℝ) := 1/(2*(2:ℝ)^(p-2))
def errorBound (p R : ℝ) (z : Space d) := if ‖z‖≤R/2 then 2*‖z‖^p/R^(p-2) else tailConstant p*‖z‖^2
def localTransverse (p : ℝ) (w c z : Space d) := if ‖z‖≤‖c‖/2 then coefficient p*transverse w (z-c) else 0

theorem tailScale {p R a : ℝ} (hp : 2≤p) (hp' : p≤3) (hr : 0<R) (ha : 0≤a) (h : R≤2*a) :
    R*a^(p-1) ≤ R^(p-2)*(2:ℝ)^(3-p)*a^2 := by
  have rsum : R=R^(p-2)*R^(3-p) := by
    rw [←Real.rpow_add hr]; norm_num
  have xsum : a^2 = a^(p-1)*a^(3-p) := by
    rw [←Real.rpow_add_of_nonneg ha (by linarith) (by linarith),show p-1+(3-p)=(2:ℝ) by ring]
    norm_cast
  have hh := Real.rpow_le_rpow hr.le h (sub_nonneg.mpr hp')
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) ha] at hh
  calc
    _ = R^(p-2)*R^(3-p)*a^(p-1) := by nth_rw 1 [rsum]
    _ ≤ R^(p-2)*((2:ℝ)^(3-p)*a^(3-p))*a^(p-1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity)) (Real.rpow_nonneg ha _)
    _ = _ := by rw [xsum]; ring

theorem error_bounds {p R : ℝ} (hp : 2≤p) (hR : 0<R) (x : Space d) :
    0≤errorBound p R x ∧ errorBound p R x ≤ (2+tailConstant p)*‖x‖^2 := by
  have hc : 0≤tailConstant p := by unfold tailConstant; positivity
  have ax : ‖x‖^p = ‖x‖^2*‖x‖^(p-2) := by
    have H := Real.rpow_add_of_nonneg (norm_nonneg x) (by norm_num : (0:ℝ)≤2) (sub_nonneg.mpr hp)
    rw [show 2+(p-2)=p by ring,Real.rpow_two] at H
    exact H
  unfold errorBound
  split_ifs with h
  · constructor
    · positivity
    · have le := Real.rpow_le_rpow (norm_nonneg x) (by linarith : ‖x‖≤R) (sub_nonneg.mpr hp)
      rw [ax]
      apply (div_le_iff₀ (Real.rpow_pos_of_pos hR _)).mpr
      nlinarith [mul_le_mul_of_nonneg_left le (sq_nonneg ‖x‖),
        mul_nonneg (mul_nonneg hc (sq_nonneg ‖x‖)) (Real.rpow_nonneg hR.le (p-2))]
  · exact ⟨by positivity,by nlinarith [sq_nonneg ‖x‖]⟩

theorem normalized_lower {p : ℝ} (hp : 2≤p) (hp' : p≤3) {w c : Space d} (hw : ‖w‖≤1)
    (hR : 0<‖c‖) (x : Space d) :
    localTransverse p w c x-errorBound p ‖c‖ x ≤ (loss p w (x-c)-loss p w x)/‖c‖^(p-2) := by
  have rp := Real.rpow_pos_of_pos hR (p-2)
  have b := Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) (p-2)
  have t0 := transverse_nonneg hw (x-c)
  unfold localTransverse errorBound
  split_ifs with h
  · have nx : ‖c‖/2 ≤ ‖x-c‖ := by linarith [norm_sub_norm_le c x,norm_sub_rev c x]
    have po := Real.rpow_le_rpow (by positivity : 0≤‖c‖/2) nx (sub_nonneg.mpr hp)
    rw [Real.div_rpow (norm_nonneg c) (by norm_num : (0:ℝ)≤2)] at po
    have pox := mul_le_mul_of_nonneg_right ((div_le_iff₀ b).mp po) t0
    have hx := loss_transverse hp w (x-c)
    have hy := (loss_bounds (p:=p) (by linarith) hw x).2
    unfold coefficient
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hx b.le,mul_le_mul_of_nonneg_right hy b.le]
  · simp only [zero_sub]
    apply (le_div_iff₀ rp).mpr
    have nx : ‖x-c‖≤3*‖x‖ := by linarith [norm_sub_le x c]
    have ny : ‖x‖≤3*‖x‖ := by linarith [norm_nonneg x]
    have hd := loss_difference hp hw nx ny
    rw [sub_sub_cancel_left,norm_neg,Real.mul_rpow (by norm_num : (0:ℝ)≤3) (norm_nonneg x)] at hd
    have tail := tailScale hp hp' hR (norm_nonneg x) (by linarith : ‖c‖≤2*‖x‖)
    have fac : 0≤2*p*(3:ℝ)^(p-1) := by positivity
    unfold tailConstant
    nlinarith [abs_le.mp hd,mul_le_mul_of_nonneg_left tail fac]

end SpatialPowerQuantiles
end

section
namespace SpatialPowerQuantiles
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology
variable {d : ℕ} (P : Measure (Space d)) [IsProbabilityMeasure P]

def pairBound (z : Space d × Space d) := 2*(‖z.1‖^2+‖z.2‖^2)
def variance (w : Space d) := ∫ z, transverse w (z.1-z.2) ∂P.prod P

theorem pair_integrable (moment : Integrable (fun x : Space d => ‖x‖^2) P) : Integrable pairBound (P.prod P) :=
  ((moment.comp_fst P).add (moment.comp_snd P)).const_mul 2

theorem pair_bound {w : Space d} (hw : ‖w‖≤1) (z : Space d × Space d) :
    ‖transverse w (z.1-z.2)‖≤pairBound z := by
  rw [Real.norm_eq_abs,abs_of_nonneg (transverse_nonneg hw _)]
  unfold pairBound transverse
  have ns := norm_sub_le z.1 z.2
  nlinarith [mul_self_le_mul_self (norm_nonneg _) ns,sq_nonneg (‖z.1‖-‖z.2‖),
    sq_nonneg ⟪w,z.1-z.2⟫_ℝ]

theorem pair_cont (w : Space d) : Continuous (fun z : Space d × Space d => transverse w (z.1-z.2)) := by
  unfold transverse; fun_prop

theorem variance_positive (moment : Integrable (fun x : Space d => ‖x‖^2) P)
    (nonlin : Noncollinear P) {w : Space d} (hw : ‖w‖ ≤ 1) : 0<variance P w := by
  have hf := (pair_integrable P moment).mono' (pair_cont w).aestronglyMeasurable
    (Eventually.of_forall (pair_bound hw))
  have hn (z : Space d × Space d) := transverse_nonneg hw (z.1-z.2)
  have nonneg : 0≤variance P w := integral_nonneg hn
  apply lt_of_le_of_ne nonneg
  intro eq
  have hz := (integral_eq_zero_iff_of_nonneg (μ:=P.prod P) hn hf).mp eq.symm
  obtain ⟨a,ha⟩ := (Measure.ae_ae_of_ae_prod hz).exists
  apply nonlin a w
  filter_upwards [ha] with x hx
  have h := transverse_zero hw (z:=a-x) hx
  refine ⟨-⟪w,a-x⟫_ℝ,?_⟩
  rw [neg_smul,←h]; abel

/-- A positive constant uniform over the entire closed unit ball of directions. -/
theorem variance_floor (moment : Integrable (fun x : Space d => ‖x‖^2) P) (nonlin : Noncollinear P) :
    ∃ v : ℝ, 0<v ∧ ∀ w : Space d, ‖w‖≤1 → v≤variance P w := by
  let K := Metric.closedBall (0:Space d) 1
  have cont : ContinuousOn (variance P) K := by
    apply continuousOn_of_dominated (bound:=pairBound)
    · exact fun w _ => (pair_cont w).aestronglyMeasurable
    · intro w mem
      exact Eventually.of_forall (pair_bound (by simpa [K,Metric.mem_closedBall] using mem))
    · exact pair_integrable P moment
    · apply Eventually.of_forall
      intro z
      unfold transverse
      exact (by fun_prop : Continuous (fun w : Space d => ‖z.1-z.2‖^2 - ⟪w,z.1-z.2⟫_ℝ^2)).continuousOn
  obtain ⟨v,mem,minimal⟩ := (isCompact_closedBall (0:Space d) 1).exists_isMinOn
    (⟨0,by simp [K,Metric.mem_closedBall]⟩ : K.Nonempty) cont
  exact ⟨variance P v,variance_positive P moment nonlin (by simpa [K,Metric.mem_closedBall] using mem),
    fun w hw => minimal (by simpa [K,Metric.mem_closedBall] using hw)⟩

end SpatialPowerQuantiles
end

section
namespace SpatialPowerQuantiles
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology
variable {d : ℕ} (P : Measure (Space d)) [IsProbabilityMeasure P]

def pairError (R : ℝ) (z : Space d × Space d) := if ‖z.1‖≤R/2 ∧ ‖z.2‖≤R/2 then 0 else pairBound z

theorem pairError_mem (R : ℝ) : Measurable (pairError (d:=d) R) := by
  apply Measurable.ite
  · exact (measurableSet_le continuous_fst.norm.measurable measurable_const).inter
      (measurableSet_le continuous_snd.norm.measurable measurable_const)
  · exact measurable_const
  · unfold pairBound; fun_prop

theorem pairError_bound (R : ℝ) (z : Space d × Space d) : ‖pairError R z‖ ≤ pairBound z := by
  have pos : 0≤pairBound z := by unfold pairBound; positivity
  unfold pairError
  split_ifs <;> simp [Real.norm_eq_abs,abs_of_nonneg pos,pos]

theorem pairError_integrable (hm : Integrable (fun x : Space d => ‖x‖^2) P) (R : ℝ) :
    Integrable (pairError R) (P.prod P) :=
  (pair_integrable P hm).mono' (pairError_mem R).aestronglyMeasurable (.of_forall (pairError_bound R))

theorem pairError_limit (hm : Integrable (fun x : Space d => ‖x‖^2) P) :
    Tendsto (fun R => ∫ z, pairError R z ∂P.prod P) atTop (𝓝 0) := by
  have h : Tendsto (fun R => ∫ z, pairError R z ∂P.prod P) atTop (𝓝 (∫ _, (0:ℝ) ∂P.prod P)) := by
    apply tendsto_integral_filter_of_dominated_convergence pairBound
    · exact .of_forall fun R => (pairError_mem R).aestronglyMeasurable
    · exact .of_forall fun R => .of_forall (pairError_bound R)
    · exact pair_integrable P hm
    · apply Eventually.of_forall
      intro z
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (2*(‖z.1‖+‖z.2‖))] with R hR
      simp [pairError,show ‖z.1‖≤R/2 by linarith [norm_nonneg z.2],show ‖z.2‖≤R/2 by linarith [norm_nonneg z.1]]
  simpa using h

theorem error_meas (p R : ℝ) : Measurable (errorBound (d:=d) p R) := by
  apply Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
  · fun_prop
  · fun_prop

theorem error_integrable {p R : ℝ} (hp : 2≤p) (hr : 0<R) (hm : Integrable (fun x : Space d => ‖x‖^2) P) :
    Integrable (errorBound p R) P := by
  apply (hm.const_mul (2+tailConstant p)).mono' (error_meas p R).aestronglyMeasurable
  filter_upwards with x
  simpa [Real.norm_eq_abs,abs_of_nonneg (error_bounds hp hr x).1] using (error_bounds hp hr x).2

theorem error_limit {p : ℝ} (hp : 2<p) (hm : Integrable (fun x : Space d => ‖x‖^2) P) :
    Tendsto (fun R => ∫ x, errorBound p R x ∂P) atTop (𝓝 0) := by
  have h : Tendsto (fun R => ∫ x, errorBound p R x ∂P) atTop (𝓝 (∫ _, (0:ℝ) ∂P)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => (2+tailConstant p)*‖x‖^2)
    · exact .of_forall fun R => (error_meas p R).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with R hr
      filter_upwards with x
      simpa [Real.norm_eq_abs,abs_of_nonneg (error_bounds hp.le hr x).1] using (error_bounds hp.le hr x).2
    · exact hm.const_mul _
    · apply Eventually.of_forall
      intro x
      have lim : Tendsto (fun R : ℝ => 2*‖x‖^p / R^(p-2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (sub_pos.mpr hp))
      apply lim.congr'
      filter_upwards [eventually_ge_atTop (2*‖x‖)] with R hR
      simp [errorBound,show ‖x‖≤R/2 by linarith]
  simpa using h

end SpatialPowerQuantiles
end

section
namespace SpatialPowerQuantiles
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology
variable {d : ℕ} (P : Measure (Space d)) [IsProbabilityMeasure P]

theorem centered_integrable {p : ℝ} (hp : 2≤p) (hp' : p≤3)
    (moment : Integrable (fun x : Space d => ‖x‖^2) P) {w : Space d} (hw : ‖w‖≤1) (c : Space d) :
    Integrable (fun x => loss p w (x-c)-loss p w x) P := by
  let K := 2*p*‖c‖
  have hi : Integrable (fun x : Space d => K*(3*(1+‖x‖^2+‖c‖^2))) P :=
    ((((integrable_const (1:ℝ)).add moment).add (integrable_const (‖c‖^2))).const_mul 3).const_mul K
  have sm : Continuous (fun x : Space d => loss p w (x-c)-loss p w x) :=
    ((loss_continuous hp w).comp (continuous_id.sub continuous_const)).sub (loss_continuous hp w)
  apply hi.mono' sm.aestronglyMeasurable
  filter_upwards with x
  let L := 1+‖x‖+‖c‖
  have hl : 1≤L := by dsimp [L]; linarith [norm_nonneg x,norm_nonneg c]
  have dxy := loss_difference hp hw (x:=x-c) (y:=x) (L:=L)
    (by dsimp [L]; linarith [norm_sub_le x c]) (by dsimp [L]; linarith [norm_nonneg c])
  rw [sub_sub_cancel_left,norm_neg] at dxy
  have hpow : L^(p-1) ≤ L^2 := by
    simpa using (Real.rpow_le_rpow_of_exponent_le hl (by linarith : p-1≤(2:ℝ)))
  have hpoly : L^2 ≤ 3*(1+‖x‖^2+‖c‖^2) := by
    dsimp [L]; nlinarith [sq_nonneg (‖x‖-‖c‖),sq_nonneg (1-‖x‖),sq_nonneg (1-‖c‖)]
  rw [Real.norm_eq_abs]
  have mult := mul_le_mul_of_nonneg_left (hpow.trans hpoly) (show 0≤2*p*‖c‖ by positivity)
  exact dxy.trans (by dsimp [K]; linarith only [mult])

theorem pair_lower {p : ℝ} (hp : 2≤p) (hp' : p≤3) {w c : Space d} (hw : ‖w‖≤1)
    (hR : 0<‖c‖) (z : Space d × Space d) :
    coefficient p*(transverse w (z.1-z.2)-pairError ‖c‖ z) ≤
      2*(((loss p w (z.1-c)-loss p w z.1)/‖c‖^(p-2)+errorBound p ‖c‖ z.1)+
         ((loss p w (z.2-c)-loss p w z.2)/‖c‖^(p-2)+errorBound p ‖c‖ z.2)) := by
  have A := normalized_lower hp hp' hw hR z.1
  have B := normalized_lower hp hp' hw hR z.2
  have pos : 0≤ coefficient p := by unfold coefficient; positivity
  have ln (x : Space d) : 0≤localTransverse p w c x := by
    unfold localTransverse; split_ifs <;> first | exact mul_nonneg pos (transverse_nonneg hw _) | exact le_rfl
  by_cases h : ‖z.1‖≤‖c‖/2 ∧ ‖z.2‖≤‖c‖/2
  · simp [pairError,h]
    simp [localTransverse,h.1] at A
    simp [localTransverse,h.2] at B
    have q := transverse_pair hw (z.1-c) (z.2-c)
    rw [sub_sub_sub_cancel_right] at q
    linarith [mul_le_mul_of_nonneg_left q pos]
  · rw [pairError,if_neg h]
    have qb := pair_bound hw z
    rw [Real.norm_eq_abs,abs_of_nonneg (transverse_nonneg hw _)] at qb
    linarith [mul_nonpos_of_nonneg_of_nonpos pos (sub_nonpos.mpr qb),ln z.1,ln z.2]

theorem integral_lower {p : ℝ} (hp : 2≤p) (hp' : p≤3) (moment : Integrable (fun x : Space d => ‖x‖^2) P)
    {w c : Space d} (hw : ‖w‖≤1) (hR : 0<‖c‖) :
    coefficient p*(variance P w-∫ z, pairError ‖c‖ z ∂P.prod P) ≤
      4*(objective P p w c/‖c‖^(p-2)+∫ x, errorBound p ‖c‖ x ∂P) := by
  let H (x : Space d) := (loss p w (x-c)-loss p w x)/‖c‖^(p-2)+errorBound p ‖c‖ x
  have hi : Integrable H P := ((centered_integrable P hp hp' moment hw c).div_const _).add
    (error_integrable P hp hR moment)
  have hf := (pair_integrable P moment).mono' (pair_cont w).aestronglyMeasurable (.of_forall (pair_bound hw))
  have ab := integral_mono ((hf.sub (pairError_integrable P moment ‖c‖)).const_mul (coefficient p))
    (((hi.comp_fst P).add (hi.comp_snd P)).const_mul 2) (pair_lower hp hp' hw hR)
  change (∫ z, coefficient p*(transverse w (z.1-z.2)-pairError ‖c‖ z) ∂P.prod P) ≤
    ∫ z, 2*(H z.1 + H z.2) ∂P.prod P at ab
  rw [integral_const_mul,integral_sub hf (pairError_integrable P moment ‖c‖),
    integral_const_mul,integral_add (hi.comp_fst P) (hi.comp_snd P),integral_fun_fst,integral_fun_snd] at ab
  simp only [probReal_univ,one_smul] at ab
  have hx : (∫ x, H x ∂P) = objective P p w c/‖c‖^(p-2)+∫ x, errorBound p ‖c‖ x ∂P := by
    unfold H objective
    rw [integral_add ((centered_integrable P hp hp' moment hw c).div_const _) (error_integrable P hp hR moment),
      integral_div]
  rw [hx] at ab
  unfold variance
  linarith only [ab]

/-- The centered loss tends to infinity uniformly in every direction of the closed unit ball,
assuming exactly a finite second moment and absence of affine-line concentration. -/
theorem uniform_coercivity {p : ℝ} (hp : 2<p) (hp' : p<3)
    (moment : Integrable (fun x : Space d => ‖x‖^2) P) (nonlin : Noncollinear P) :
    ∀ A : ℝ, ∃ R : ℝ, ∀ w c : Space d, ‖w‖≤1 → R≤‖c‖ → A≤objective P p w c := by
  obtain ⟨v,hv,hvmin⟩ := variance_floor P moment nonlin
  have co : 0<coefficient p := by unfold coefficient; positivity
  intro A
  have e := (error_limit P hp moment).eventually_lt_const (show 0<coefficient p*v/16 by positivity)
  have q := (pairError_limit P moment).eventually_lt_const (show 0<v/2 by positivity)
  have a := (tendsto_rpow_atTop (sub_pos.mpr hp)).eventually_ge_atTop (A/(coefficient p*v/16))
  obtain ⟨R,hR⟩ := eventually_atTop.1 ((eventually_gt_atTop (0:ℝ)).and (e.and (q.and a)))
  refine ⟨R,fun w c hw hc => ?_⟩
  obtain ⟨hr,he,hq,ha⟩ := hR ‖c‖ hc
  have lb := integral_lower P hp.le hp'.le moment hw hr
  have low : coefficient p*v/16 ≤ objective P p w c/‖c‖^(p-2) := by
    nlinarith [mul_le_mul_of_nonneg_left (hvmin w hw) co.le,mul_lt_mul_of_pos_left hq co]
  exact ((div_le_iff₀ (by positivity : 0<coefficient p*v/16)).mp ha).trans
    (by simpa [mul_comm] using (le_div_iff₀ (Real.rpow_pos_of_pos hr _)).mp low)

end SpatialPowerQuantiles
end

section
namespace SpatialPowerQuantiles
open MeasureTheory ProbabilityTheory Set Filter
open scoped InnerProductSpace Topology ENNReal
def first (d : ℕ) : Fin (d+2) := ⟨0,by omega⟩
def second (d : ℕ) : Fin (d+2) := ⟨1,by omega⟩
def axis (d : ℕ) : Space (d+2) := EuclideanSpace.single (first d) 1
def side (d : ℕ) : Space (d+2) := EuclideanSpace.single (second d) 1
theorem distinct (d : ℕ) : first d ≠ second d := by intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
theorem axis_norm (d : ℕ) : ‖axis d‖=1 := by simp [axis,EuclideanSpace.single]
theorem side_norm (d : ℕ) : ‖side d‖=1 := by simp [side,EuclideanSpace.single]
theorem axes_orthogonal (d : ℕ) : ⟪axis d,side d⟫_ℝ=0 := by
  simp [axis,side,EuclideanSpace.inner_single_left,EuclideanSpace.single,distinct]
def ratio (β : ℝ) := (2:ℝ)^(-β)
theorem ratio_pos (β : ℝ) : 0<ratio β := Real.rpow_pos_of_pos (by norm_num) _
theorem ratio_lt {β : ℝ} (h : 0<β) : ratio β<1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
def success (β : ℝ) (h : 0<β) : unitInterval := ⟨1-ratio β,by constructor <;> linarith [ratio_pos β,ratio_lt h]⟩
theorem success_ne {β : ℝ} (h : 0<β) : success β h ≠ 0 := by
  intro e
  have a := congrArg (fun v : unitInterval => (v:ℝ)) e
  change 1-ratio β=0 at a; linarith [ratio_lt h]
def ray (d n : ℕ) := ((2:ℝ)^n) • axis d
def rayLaw (d : ℕ) (β : ℝ) (h : 0<β) := (geometricMeasure (success β h)).map (ray d)
def heavyLaw (d : ℕ) (β : ℝ) (h : 0<β) :=
  (4:ℝ≥0∞)⁻¹ • (rayLaw d β h + Measure.dirac (axis d) + Measure.dirac (side d) + Measure.dirac (-side d))
theorem ray_meas (d : ℕ) : Measurable (ray d) := measurable_of_countable _
instance ray_probability (d : ℕ) (β : ℝ) (h : 0<β) : IsProbabilityMeasure (rayLaw d β h) :=
  by unfold rayLaw; infer_instance
instance heavy_probability (d : ℕ) (β : ℝ) (h : 0<β) : IsProbabilityMeasure (heavyLaw d β h) := by
  constructor
  simp [heavyLaw,Measure.smul_apply,Measure.add_apply]
  apply (ENNReal.toReal_eq_one_iff _).mp
  norm_num [ENNReal.toReal_add]

theorem ray_norm (d n : ℕ) : ‖ray d n‖=(2:ℝ)^n := by simp [ray,norm_smul,Real.norm_eq_abs,axis_norm]

theorem dyadic_power (n : ℕ) (q : ℝ) : ((2:ℝ)^n)^q = ((2:ℝ)^q)^n := by
  rw [←Real.rpow_natCast_mul (by norm_num),←Real.rpow_mul_natCast (by norm_num),mul_comm]

theorem ray_moment (d : ℕ) {β q : ℝ} (hb : 0<β) (hq : q<β) :
    Integrable (fun z => ‖z‖^q) (rayLaw d β hb) := by
  apply (integrable_map_measure (by fun_prop : Measurable (fun z : Space (d+2) => ‖z‖^q)).aestronglyMeasurable
      (ray_meas d).aemeasurable).2
  apply (integrable_geometricMeasure_iff (success_ne hb)).mpr
  let b := ratio β*(2:ℝ)^q
  have eq : b=(2:ℝ)^(q-β) := by unfold b ratio; rw [←Real.rpow_add (by norm_num)]; congr 1; ring
  have hs := summable_geometric_of_lt_one (r:=b) (by rw [eq]; positivity)
    (by rw [eq]; exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hq))
  apply (hs.mul_right (1-ratio β)).congr
  intro n
  change b^n*(1-ratio β)=(1-(1-ratio β))^n*(1-ratio β)*‖‖ray d n‖^q‖
  rw [ray_norm,Real.norm_eq_abs,abs_of_nonneg (by positivity),dyadic_power]
  simp only [sub_sub_cancel,b,mul_pow]; ring

theorem heavy_moment (d : ℕ) {β q : ℝ} (hb : 0<β) (hq : q<β) :
    Integrable (fun z => ‖z‖^q) (heavyLaw d β hb) :=
  ((((ray_moment d hb hq).add_measure (integrable_dirac (by simp))).add_measure (integrable_dirac (by simp))).add_measure
    (integrable_dirac (by simp))).smul_measure (by norm_num)

theorem heavy_noncollinear (d : ℕ) {β : ℝ} (hb : 0<β) : Noncollinear (heavyLaw d β hb) := by
  intro a u h
  rw [heavyLaw,Measure.ae_ennreal_smul_measure_iff (by norm_num : (4:ℝ≥0∞)⁻¹≠0)] at h
  simp only [ae_add_measure_iff,ae_dirac_eq,Filter.eventually_pure] at h
  obtain ⟨r,hr⟩ := h.1.1.2
  obtain ⟨s,hs⟩ := h.1.2
  obtain ⟨t,ht⟩ := h.2
  have ex (i : Fin (d+2)) {z z' : Space (d+2)} (h : z=z') := congrArg (fun v : Space (d+2) => v i) h
  have r₀ := ex (first d) hr
  have s₀ := ex (first d) hs
  have t₀ := ex (first d) ht
  have s₁ := ex (second d) hs
  have t₁ := ex (second d) ht
  simp [axis,side,EuclideanSpace.single,distinct d,(distinct d).symm,PiLp.add_apply,PiLp.smul_apply,PiLp.neg_apply] at r₀ s₀ t₀ s₁ t₁
  have st : s≠t := by intro hst; subst t; linarith
  have prod : (s-t)*u (first d)=0 := by linarith
  have uz := (mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr st)
  rw [uz] at r₀ s₀
  linarith

end SpatialPowerQuantiles
end

section
namespace SpatialPowerQuantiles
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology
variable {d : ℕ}

theorem shifted_power {M a q : ℝ} (hm : 0≤M) (ha : 0≤a) (hq : 0≤q) :
    (a+M)^q ≤ (1+M)^q*(1+a^q) := by
  have base : 0≤(1+M)^q := Real.rpow_nonneg (by linarith) _
  have pos := Real.rpow_nonneg ha q
  by_cases h : a≤1
  · have H := Real.rpow_le_rpow (add_nonneg ha hm) (show a+M≤1+M by linarith) hq
    nlinarith [mul_nonneg base pos]
  · have H := Real.rpow_le_rpow (add_nonneg ha hm) (show a+M≤(1+M)*a by nlinarith [mul_nonneg hm (show 0≤a-1 by linarith)]) hq
    rw [Real.mul_rpow (by linarith) ha] at H
    linarith

def envelope (p M : ℝ) (x : Space d) := (2*p*(1+M)^(p-1)*M)*(1+‖x‖^(p-1))

theorem bounded_increment {p M : ℝ} (hp : 2≤p) {w c : Space d} (hw : ‖w‖≤1) (hc : ‖c‖≤M) (x : Space d) :
    |loss p w (x-c)-loss p w x| ≤ envelope p M x := by
  have hm := (norm_nonneg c).trans hc
  have H := loss_difference hp hw (x:=x-c) (y:=x) (L:=‖x‖+M)
    (by linarith [norm_sub_le x c]) (by linarith)
  rw [sub_sub_cancel_left,norm_neg] at H
  have sh := shifted_power hm (norm_nonneg x) (show 0≤p-1 by linarith)
  have ll := mul_le_mul sh hc (norm_nonneg c) (show 0≤(1+M)^(p-1)*(1+‖x‖^(p-1)) by positivity)
  unfold envelope
  nlinarith [mul_le_mul_of_nonneg_left ll (show 0≤2*p by linarith)]

variable (P : Measure (Space d)) [IsProbabilityMeasure P]

theorem envelope_integrable {p : ℝ} (M : ℝ) (hm : Integrable (fun x : Space d => ‖x‖^(p-1)) P) :
    Integrable (envelope p M) P := ((integrable_const (1:ℝ)).add hm).const_mul _

theorem natural_integrable {p : ℝ} (hp : 2≤p) (hm : Integrable (fun x : Space d => ‖x‖^(p-1)) P)
    {w : Space d} (hw : ‖w‖≤1) (c : Space d) : Integrable (fun x => loss p w (x-c)-loss p w x) P := by
  have sm : Continuous (fun x : Space d => loss p w (x-c)-loss p w x) :=
    ((loss_continuous hp w).comp (continuous_id.sub continuous_const)).sub (loss_continuous hp w)
  apply (envelope_integrable P ‖c‖ hm).mono' sm.aestronglyMeasurable
  exact .of_forall fun x => bounded_increment hp hw le_rfl x

theorem uniform_compact_lower {p : ℝ} (hp : 2≤p) (hm : Integrable (fun x : Space d => ‖x‖^(p-1)) P)
    (M : ℝ) {w c : Space d} (hw : ‖w‖≤1) (hc : ‖c‖≤M) :
    -(∫ x, envelope p M x ∂P) ≤ objective P p w c := by
  rw [←integral_neg]
  exact integral_mono (envelope_integrable P M hm).neg (natural_integrable P hp hm hw c)
    (fun x => (abs_le.mp (bounded_increment hp hw hc x)).1)

theorem joint_cont {p : ℝ} (hp : 2≤p) (hm : Integrable (fun x : Space d => ‖x‖^(p-1)) P) (M : ℝ) :
    ContinuousOn (fun wc : Space d × Space d => objective P p wc.1 wc.2)
      ((Metric.closedBall 0 1) ×ˢ (Metric.closedBall 0 M)) := by
  apply continuousOn_of_dominated (bound:=envelope p M)
  · intro wc _
    exact (((loss_continuous hp wc.1).comp (continuous_id.sub continuous_const)).sub (loss_continuous hp wc.1)).aestronglyMeasurable
  · intro wc h
    exact .of_forall fun x => bounded_increment hp (by simpa [Metric.mem_closedBall] using h.1)
      (by simpa [Metric.mem_closedBall] using h.2) x
  · exact envelope_integrable P M hm
  · apply Eventually.of_forall
    intro x
    unfold loss
    apply Continuous.continuousOn
    fun_prop (disch := first | positivity | linarith)

theorem leading_lower {p : ℝ} (hp : 1≤p) (w c : Space d) :
    (1-‖w‖)*‖c‖^p≤loss p w (-c) := by
  rw [loss_factor hp,norm_neg,inner_neg_right]
  have pow := rpow_step (norm_nonneg c) (sub_nonneg.mpr hp)
  rw [sub_add_cancel] at pow
  rw [pow]
  nlinarith [mul_le_mul_of_nonneg_right (real_inner_le_norm w c) (Real.rpow_nonneg (norm_nonneg c) (p-1))]

end SpatialPowerQuantiles
end

section
namespace SpatialPowerQuantiles
open MeasureTheory ProbabilityTheory Set Filter
open scoped InnerProductSpace Topology ENNReal
variable {d : ℕ}
theorem axial_loss {p : ℝ} (hp : 1≤p) (t : ℝ) :
    loss p (axis d) (t • axis d) = if 0≤t then 2*t^p else 0 := by
  rw [loss_factor hp,norm_smul,Real.norm_eq_abs,axis_norm,mul_one,real_inner_smul_right,real_inner_self_eq_norm_sq,axis_norm]
  by_cases h : 0≤t
  · rw [if_pos h,abs_of_nonneg h]
    have pw := rpow_step h (sub_nonneg.mpr hp)
    rw [sub_add_cancel] at pw
    rw [pw]; ring
  · simp [h,abs_of_neg (lt_of_not_ge h)]
theorem axial_increment {p a R : ℝ} (hp : 1≤p) (ha : 0≤a) (hr : 0≤R) :
    loss p (axis d) (a • axis d-R • axis d)-loss p (axis d) (a • axis d) ≤ 0 := by
  rw [←sub_smul,axial_loss hp,axial_loss hp,if_pos ha]
  split_ifs with h
  · linarith [Real.rpow_le_rpow h (by linarith : a-R≤a) (by linarith : 0≤p)]
  · linarith [Real.rpow_nonneg ha p]

theorem orthogonal_increment {p R : ℝ} (hp : 2≤p) (hr : 1≤R) (v : Space (d+2))
    (hv : ‖v‖=1) (orth : ⟪axis d,v⟫_ℝ=0) :
    loss p (axis d) (v-R • axis d)-loss p (axis d) v ≤ (2:ℝ)^(p-1)*R^(p-2) := by
  have hr' : 0<R := by linarith
  let N := ‖v-R • axis d‖
  have nsq : N^2=1+R^2 := by
    dsimp [N]
    rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm (axis d) v,orth,norm_smul,
      axis_norm,hv,Real.norm_eq_abs,abs_of_pos hr']; ring
  have n0 : 0≤N := norm_nonneg _
  have nr : R≤N := by nlinarith
  have n2 : N≤2*R := by nlinarith [sq_nonneg (R-1)]
  have gap : R*(N-R)≤1 := by nlinarith [mul_nonneg n0 (sub_nonneg.mpr nr)]
  have cost : loss p (axis d) (v-R • axis d) = N^(p-1)*(N-R) := by
    rw [loss_factor (by linarith : 1≤p),inner_sub_right,orth,real_inner_smul_right,
      real_inner_self_eq_norm_sq,axis_norm]; dsimp [N]; ring
  have pos0 := (loss_bounds (by linarith : 1≤p) (axis_norm d).le v).1
  rw [cost]
  have nh := Real.rpow_le_rpow n0 n2 (by linarith : 0≤p-1)
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hr'.le] at nh
  have id := rpow_step hr'.le (sub_nonneg.mpr hp)
  rw [show p-2+1=p-1 by ring] at id
  rw [id] at nh
  have A := mul_le_mul_of_nonneg_right nh (sub_nonneg.mpr nr)
  have B := mul_le_mul_of_nonneg_left gap (show 0≤(2:ℝ)^(p-1)*R^(p-2) by positivity)
  nlinarith only [A,B,pos0]

theorem ray_integral_bound {p β : ℝ} (hp : 2≤p) (hb : 0<β) (hq : p-1<β) (m : ℕ) :
    objective (rayLaw d β hb) p (axis d) (ray d m) ≤
      -2*(1-ratio β)*((2:ℝ)^(p-β))^m := by
  let G := geometricMeasure (success β hb)
  let F (x : Space (d+2)) := loss p (axis d) (x-ray d m)-loss p (axis d) x
  have hi : Integrable F (rayLaw d β hb) := natural_integrable _ hp (ray_moment _ hb hq) (axis_norm d).le _
  have hm : Measurable F := (((loss_continuous hp _).comp (continuous_id.sub continuous_const)).sub (loss_continuous hp _)).measurable
  have hi' : Integrable (fun n => F (ray d n)) G := hi.comp_aemeasurable (ray_meas d).aemeasurable
  have fm : F (ray d m) = -2*((2:ℝ)^m)^p := by
    simp only [F,sub_self,ray,axial_loss (by linarith : 1≤p),if_pos (by positivity : (0:ℝ)≤2^m)]
    have hzero : loss p (axis d) 0=0 := by simp [loss,Real.zero_rpow (by linarith : p≠0)]
    rw [hzero]; ring
  let T := ({m} : Set ℕ).indicator (fun _ => -2*((2:ℝ)^m)^p)
  have ht : Integrable T G := (integrable_const _).indicator (measurableSet_singleton _)
  have ub : ∀ n, F (ray d n)≤T n := by
    intro n; by_cases e : n=m
    · subst n; simp [T,fm]
    · simp only [T,indicator_of_notMem (show n∉({m}:Set ℕ) from e)]
      exact axial_increment (by linarith) (by positivity) (by positivity)
  have h := integral_mono hi' ht ub
  have I : objective (rayLaw d β hb) p (axis d) (ray d m) = ∫ n, F (ray d n) ∂G :=
    integral_map (ray_meas d).aemeasurable hm.aestronglyMeasurable
  rw [I]
  apply h.trans_eq
  rw [show (∫ n,T n ∂G)=G.real {m} * (-2*((2:ℝ)^m)^p) by
    simpa [T,smul_eq_mul] using integral_indicator_const (-2*((2:ℝ)^m)^p) (measurableSet_singleton m)]
  have mass : G.real {m}=ratio β^m*(1-ratio β) := by
    dsimp only [G]; rw [geometricMeasure_real_singleton (success_ne hb)]; simp [success]
  rw [mass,dyadic_power]
  have id : (2:ℝ)^(p-β)=ratio β*(2:ℝ)^p := by unfold ratio; rw [←Real.rpow_add (by norm_num)]; congr 1; ring
  rw [id,mul_pow]; ring

end SpatialPowerQuantiles
end

section
namespace SpatialPowerQuantiles
open MeasureTheory ProbabilityTheory Set Filter
open scoped InnerProductSpace Topology ENNReal
variable {d : ℕ}

theorem heavy_upper {p β : ℝ} (hp : 2≤p) (hb : 0<β) (hq : p-1<β) (m : ℕ) :
    4*objective (heavyLaw d β hb) p (axis d) (ray d m) ≤
      -2*(1-ratio β)*((2:ℝ)^(p-β))^m + 2*(2:ℝ)^(p-1)*((2:ℝ)^(p-2))^m := by
  let F (x : Space (d+2)) := loss p (axis d) (x-ray d m)-loss p (axis d) x
  have hi : Integrable F (rayLaw d β hb) := natural_integrable _ hp (ray_moment _ hb hq) (axis_norm d).le _
  have ha (x : Space (d+2)) : Integrable F (Measure.dirac x) := integrable_dirac (by simp)
  have integral : 4*objective (heavyLaw d β hb) p (axis d) (ray d m) =
      objective (rayLaw d β hb) p (axis d) (ray d m)+F (axis d)+F (side d)+F (-side d) := by
    change 4*(∫ x,F x ∂heavyLaw d β hb)= (∫ x,F x ∂rayLaw d β hb)+_
      +F (side d)+F (-side d)
    rw [heavyLaw,integral_smul_measure,integral_add_measure ((hi.add_measure (ha _)).add_measure (ha _)) (ha _),
      integral_add_measure (hi.add_measure (ha _)) (ha _),integral_add_measure hi (ha _)]
    simp [smul_eq_mul]
    <;> ring
  rw [integral]
  have R : 1 ≤ (2:ℝ)^m := one_le_pow₀ (by norm_num)
  have up := ray_integral_bound (d:=d) hp hb hq m
  have av : F (axis d)≤0 := by
    simpa only [F,one_smul,ray] using axial_increment (d:=d) (by linarith : 1≤p)
      (by norm_num : (0:ℝ)≤1) (by positivity : (0:ℝ)≤2^m)
  have av₁ := orthogonal_increment hp R (side d) (side_norm d) (axes_orthogonal d)
  have av₂ := orthogonal_increment hp R (-side d) (by simp [side_norm]) (by simp [axes_orthogonal])
  rw [dyadic_power] at av₁ av₂
  dsimp only [F,ray] at av ⊢
  dsimp only [ray] at up
  linarith

theorem endpoint_unbounded {p β : ℝ} (hp : 2≤p) (hb : 0<β) (hb' : β<2) (hq : p-1<β) :
    ∀ A : ℝ, ∃ c : Space (d+2), objective (heavyLaw d β hb) p (axis d) c < A := by
  intro A
  let T := (2:ℝ)^(2-β)
  have hT : 1<T := Real.one_lt_rpow (by norm_num) (sub_pos.mpr hb')
  have hr := ratio_lt hb
  obtain ⟨m,hm⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hT).eventually_gt_atTop
    ((2*(2:ℝ)^(p-1)+4*|A|+1)/(2*(1-ratio β)))).exists
  have c : 0<2*(1-ratio β) := by linarith
  have gap := (div_lt_iff₀ c).mp hm
  let B := (2:ℝ)^(p-2)
  have b : 1≤B^m := one_le_pow₀ (Real.one_le_rpow (by norm_num) (sub_nonneg.mpr hp))
  have id : (2:ℝ)^(p-β)=B*T := by
    unfold B T; rw [←Real.rpow_add (by norm_num)]; congr 1; ring
  have upper := heavy_upper (d:=d) hp hb hq m
  rw [id,mul_pow] at upper
  change 4*objective _ _ _ _ ≤ -2*(1-ratio β)*(B^m*T^m)+2*(2:ℝ)^(p-1)*B^m at upper
  refine ⟨ray d m,?_⟩
  nlinarith [mul_lt_mul_of_pos_left gap (by linarith : 0<B^m),mul_le_mul_of_nonneg_right b (abs_nonneg A),
    neg_abs_le A]

theorem minimizers_escape {p β : ℝ} (hp : 2≤p) (hb : 0<β) (hb' : β<2) (hq : p-1<β) (M : ℝ) :
    ∀ᶠ α in 𝓝[<] (1:ℝ), ∀ x : Space (d+2),
      (∀ y, objective (heavyLaw d β hb) p (α • axis d) x ≤ objective (heavyLaw d β hb) p (α • axis d) y)
      → M<‖x‖ := by
  let P := heavyLaw d β hb
  have moment : Integrable (fun x : Space (d+2) => ‖x‖^(p-1)) P := heavy_moment d hb hq
  let B := ∫ x, envelope p M x ∂P
  obtain ⟨c,hc⟩ := endpoint_unbounded (d:=d) hp hb hb' hq (-B)
  have lim : Tendsto (fun α : ℝ => (α • axis d,c)) (𝓝[<] 1)
      (𝓝[(Metric.closedBall (0:Space (d+2)) 1) ×ˢ (Metric.closedBall 0 ‖c‖)] (axis d,c)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have C : Continuous (fun a : ℝ => (a • axis d,c)) := by fun_prop
      simpa using (C.tendsto 1).mono_left nhdsWithin_le_nhds
    · have pos : ∀ᶠ a : ℝ in 𝓝[<] 1, 0<a := (lt_mem_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds
      have less : ∀ᶠ a in 𝓝[<] (1:ℝ), a<1 := self_mem_nhdsWithin
      filter_upwards [pos,less] with a ha hb
      exact ⟨by simpa [Metric.mem_closedBall,norm_smul,Real.norm_eq_abs,abs_of_pos ha,axis_norm] using hb.le,
        by simp [Metric.mem_closedBall]⟩
  have mem : (axis d,c) ∈ (Metric.closedBall (0:Space (d+2)) 1) ×ˢ (Metric.closedBall 0 ‖c‖) := by
    simp [Metric.mem_closedBall,axis_norm]
  have L := ((joint_cont P hp moment ‖c‖ (axis d,c) mem).tendsto.comp lim).eventually_lt_const hc
  have pos : ∀ᶠ a : ℝ in 𝓝[<] 1, 0<a := (lt_mem_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds
  have less : ∀ᶠ a in 𝓝[<] (1:ℝ), a<1 := self_mem_nhdsWithin
  filter_upwards [L,pos,less] with a ha hpos hlt
  intro x hmin
  by_contra! small
  have lower := uniform_compact_lower P hp moment M (w:=a • axis d) (c:=x)
    (by simpa [norm_smul,Real.norm_eq_abs,abs_of_pos hpos,axis_norm] using hlt.le) small
  have value : objective P p (a • axis d) c < -B := ha
  exact (not_lt.mpr (lower.trans (hmin c))) value

end SpatialPowerQuantiles
end

section
namespace SpatialPowerQuantiles
open Set MeasureTheory
open scoped InnerProductSpace
variable {d : ℕ}
def remainderConstant (p : ℝ) := 2*p*(2:ℝ)^(p-1)+2

theorem leading_error {p : ℝ} (hp : 2≤p) {w : Space d} (hw : ‖w‖≤1) (c x : Space d) :
    loss p w (-c)-(loss p w (x-c)-loss p w x) ≤
      remainderConstant p*(‖c‖^(p-1)*‖x‖ + ‖c‖*‖x‖^(p-1)) := by
  have E : 0≤remainderConstant p := by unfold remainderConstant; positivity
  have Rq := Real.rpow_nonneg (norm_nonneg c) (p-1)
  have Xq := Real.rpow_nonneg (norm_nonneg x) (p-1)
  have base (a : ℝ) (ha : 0≤a) : a^p=a^(p-1)*a := by
    have H := rpow_step ha (show 0≤p-1 by linarith); rwa [sub_add_cancel] at H
  by_cases h : ‖x‖≤‖c‖
  · have D := loss_difference hp hw (x:=x-c) (y:=-c) (L:=2*‖c‖)
      (by linarith [norm_sub_le x c]) (by rw [norm_neg]; linarith [norm_nonneg c])
    rw [show x-c-(-c)=x by abel,Real.mul_rpow (by norm_num : (0:ℝ)≤2) (norm_nonneg c)] at D
    have P := (loss_bounds (by linarith : 1≤p) hw x).2
    rw [base _ (norm_nonneg x)] at P
    have M := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg x) h (by linarith : 0≤p-1)) (norm_nonneg x)
    have N := mul_nonneg E (mul_nonneg (norm_nonneg c) Xq)
    unfold remainderConstant at N ⊢
    nlinarith only [(abs_le.mp D).1,P,M,N]
  · have h' := le_of_not_ge h
    have D := loss_difference hp hw (x:=x-c) (y:=x) (L:=2*‖x‖)
      (by linarith [norm_sub_le x c]) (by linarith [norm_nonneg x])
    rw [sub_sub_cancel_left,norm_neg,Real.mul_rpow (by norm_num : (0:ℝ)≤2) (norm_nonneg x)] at D
    have P := (loss_bounds (by linarith : 1≤p) hw (-c)).2
    rw [norm_neg,base _ (norm_nonneg c)] at P
    have M := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg c) h' (by linarith : 0≤p-1)) (norm_nonneg c)
    have N := mul_nonneg E (mul_nonneg Rq (norm_nonneg x))
    unfold remainderConstant at N ⊢
    nlinarith only [(abs_le.mp D).1,P,M,N]

variable (P : Measure (Space d)) [IsProbabilityMeasure P]

theorem exists_minimum {p : ℝ} (hp : 2≤p) (m1 : Integrable (fun x : Space d => ‖x‖) P)
    (mq : Integrable (fun x : Space d => ‖x‖^(p-1)) P) {w : Space d} (hw : ‖w‖<1) :
    ∃ x, ∀ y, objective P p w x ≤ objective P p w y := by
  let C := remainderConstant p
  let u := ∫ x, ‖x‖ ∂P
  let v := ∫ x, ‖x‖^(p-1) ∂P
  let R := max 1 (C*(u+v)/(1-‖w‖))
  have one : 1≤R := le_max_left ..
  have cv : 0≤C*v := mul_nonneg (by dsimp [C,remainderConstant]; positivity)
    (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
  have outside (c : Space d) (hR : R≤‖c‖) : 0≤objective P p w c := by
    have hc := one.trans hR
    have M := (div_le_iff₀ (sub_pos.mpr hw)).mp ((le_max_right _ _).trans hR)
    have big : ‖c‖≤‖c‖^(p-1) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hc (by linarith : (1:ℝ)≤p-1)
    have D := integral_mono ((integrable_const (loss p w (-c))).sub (natural_integrable P hp mq hw.le c))
      (((m1.const_mul (‖c‖^(p-1))).add (mq.const_mul ‖c‖)).const_mul C) (leading_error hp hw.le c)
    simp only [Pi.sub_apply,Pi.add_apply] at D
    rw [integral_sub (integrable_const _) (natural_integrable P hp mq hw.le c),integral_const,probReal_univ,one_smul,
      integral_const_mul,integral_add (m1.const_mul _) (mq.const_mul _),integral_const_mul,integral_const_mul] at D
    change loss p w (-c)-objective P p w c≤C*(‖c‖^(p-1)*u+‖c‖*v) at D
    have LL := leading_lower (by linarith : 1≤p) w c
    have pw := rpow_step (norm_nonneg c) (by linarith : 0≤p-1)
    rw [sub_add_cancel] at pw
    rw [pw] at LL
    nlinarith only [LL,D,mul_le_mul_of_nonneg_left M (Real.rpow_nonneg (norm_nonneg c) (p-1)),
      mul_le_mul_of_nonneg_left big cv]
  let K := Metric.closedBall (0:Space d) R
  have cont : ContinuousOn (objective P p w) K := by
    unfold objective
    apply continuousOn_of_dominated (bound:=envelope p R)
    · intro c _
      exact (((loss_continuous hp w).comp (continuous_id.sub continuous_const)).sub
        (loss_continuous hp w)).aestronglyMeasurable
    · intro c hc
      exact .of_forall fun x => bounded_increment hp hw.le (by simpa [K,Metric.mem_closedBall] using hc) x
    · exact envelope_integrable P R mq
    · apply Filter.Eventually.of_forall
      intro x
      have h : Continuous (fun c : Space d => loss p w (x-c)-loss p w x) :=
        ((loss_continuous hp w).comp (continuous_const.sub continuous_id)).sub continuous_const
      exact h.continuousOn
  have zero : (0:Space d)∈K := by simpa [K,Metric.mem_closedBall] using (by linarith : 0≤R)
  obtain ⟨x,hx,hm⟩ := (isCompact_closedBall (0:Space d) R).exists_isMinOn ⟨0,zero⟩ cont
  refine ⟨x,fun y => ?_⟩
  by_cases inside : y∈K
  · exact hm inside
  · have out : R≤‖y‖ := le_of_not_ge (by simpa [K,Metric.mem_closedBall] using inside)
    have h0 := hm zero
    have : objective P p w 0=0 := by simp [objective]
    exact (h0.trans_eq this).trans (outside y out)

end SpatialPowerQuantiles
end

section
namespace SpatialPowerQuantiles
open MeasureTheory Filter
open scoped Topology
/-- Every exponent below two admits a genuine probability with the natural moment for
which interior spatial quantiles exist and all of them escape every bounded set.
Here `d+2` ranges over every admissible ambient dimension. -/
theorem lower_moments_fail (d : ℕ) (p s : ℝ) (hp : 2<p) (hp' : p<3) (hs : s<2) :
    ∃ (P : Measure (Space (d+2))) (u : Space (d+2)), IsProbabilityMeasure P ∧ Noncollinear P ∧
      ‖u‖=1 ∧ Integrable (fun x => ‖x‖^(p-1)) P ∧ Integrable (fun x => ‖x‖^s) P ∧
      (∀ c w : Space (d+2), ‖w‖≤1 → Integrable (fun x => loss p w (x-c)-loss p w x) P) ∧
      (∀ α : ℝ, 0≤α → α<1 → ∃ x, ∀ y, objective P p (α • u) x ≤ objective P p (α • u) y) ∧
      (∀ A : ℝ, ∃ c, objective P p u c<A) ∧
      ∀ M : ℝ, ∀ᶠ α in 𝓝[<] (1:ℝ), ∀ x : Space (d+2),
        (∀ y, objective P p (α • u) x ≤ objective P p (α • u) y) → M<‖x‖ := by
  let β := (max s (p-1)+2)/2
  have hmax : max s (p-1)<2 := max_lt hs (by linarith)
  have hq : p-1<β := by dsimp [β]; linarith [le_max_right s (p-1)]
  have hs' : s<β := by dsimp [β]; linarith [le_max_left s (p-1)]
  have hb : 0<β := by linarith
  have hb' : β<2 := by dsimp [β]; linarith
  let P := heavyLaw d β hb
  have mq : Integrable (fun x : Space (d+2) => ‖x‖^(p-1)) P := heavy_moment d hb hq
  have m1 : Integrable (fun x : Space (d+2) => ‖x‖) P := by
    simpa using heavy_moment d hb (show (1:ℝ)<β by linarith)
  refine ⟨P,axis d,inferInstance,heavy_noncollinear d hb,axis_norm d,mq,heavy_moment d hb hs',
    fun c w hw => natural_integrable P hp.le mq hw c,?_,endpoint_unbounded hp.le hb hb' hq,
    minimizers_escape hp.le hb hb' hq⟩
  intro α ha ha'
  exact exists_minimum P hp.le m1 mq (by simpa [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,axis_norm] using ha')

end SpatialPowerQuantiles
end
