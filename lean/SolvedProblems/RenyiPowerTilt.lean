module

public import SolvedProblems.RenyiConcaveGrowth

@[expose] public section
noncomputable section
namespace PowerTail
open MeasureTheory Real Set Metric Filter
open scoped Topology

def powerBase {n : ℕ} (l g ε : ℝ) (x : Space n) := (1+ε*max (coord x-l) 0)^g
def powerCap {n : ℕ} (c R : ℝ) := {x : Space n | ‖x‖≤R ∧ c≤coord x}
def powerTilt {n : ℕ} (l g ε c R : ℝ) (x : Space n) := (powerCap c R).indicator (powerBase l g ε) x

theorem base_meas (n : ℕ) (l g ε : ℝ) : Measurable (@powerBase n l g ε):=
  (measurable_const.add (measurable_const.mul (((coord_meas n).sub measurable_const).max measurable_const))).pow_const _
theorem cap_meas (n : ℕ) (c R : ℝ) : MeasurableSet (@powerCap n c R):=
  (measurableSet_le measurable_norm measurable_const).inter (measurableSet_le measurable_const (coord_meas n))
theorem powerTilt_meas (n : ℕ) (l g ε c R : ℝ) : Measurable (@powerTilt n l g ε c R):=
  (base_meas ..).indicator (cap_meas ..)
theorem base_pos {n : ℕ} (l g : ℝ) {ε : ℝ} (ep : 0≤ε) (x : Space n) : 0<powerBase l g ε x:=by
  unfold powerBase;positivity
theorem powerTilt_nn {n : ℕ} (l g : ℝ) {ε : ℝ} (ep : 0≤ε) (c R : ℝ) (x : Space n) :
    0≤powerTilt l g ε c R x := indicator_nonneg (fun _ _=>(base_pos _ _ ep _).le) x

theorem powerTilt_pow {n : ℕ} (l g ε c R : ℝ) {t : ℝ} (hp : 0<t) (x : Space n) :
    (powerTilt l g ε c R x)^t=(powerCap c R).indicator (fun y=>(powerBase l g ε y)^t) x := by
  by_cases h:x∈powerCap c R <;> simp [powerTilt,h,zero_rpow hp.ne']

theorem base_bound {n : ℕ} (l : ℝ) {g ε : ℝ} (hg : 0≤g) (ep : 0≤ε) (e1 : ε≤1) (x : Space n) :
    powerBase l g ε x≤((1+|l|)*(1+‖x‖))^g := by
  apply Real.rpow_le_rpow (by positivity) _ hg
  have h:=coord_le x
  have b : max (coord x-l) 0≤‖x‖+|l|:=max_le (by linarith [neg_abs_le l]) (by positivity)
  have z:=mul_le_mul_of_nonneg_right e1 (le_max_right (coord x-l) 0)
  nlinarith [mul_nonneg (abs_nonneg l) (norm_nonneg x)]

theorem cap_bound {n : ℕ} (l c R : ℝ) {g ε : ℝ} (hg : 0≤g) (ep : 0≤ε) (e1 : ε≤1) (x : Space n) :
    powerTilt l g ε c R x≤((1+|l|)*(1+max R 0))^g := by
  by_cases h:x∈powerCap c R
  · rw [powerTilt,indicator_of_mem h]
    apply (base_bound l hg ep e1 x).trans;apply Real.rpow_le_rpow (by positivity) _ hg
    exact mul_le_mul_of_nonneg_left (by linarith [h.1,le_max_left R 0]) (by positivity)
  · simp [powerTilt,h,Real.rpow_nonneg (show 0≤(1+|l|)*(1+max R 0) by positivity)]

theorem powerTilt_stats {n : ℕ} {ν : Measure (Space n)} [IsFiniteMeasure ν]
    (l c R : ℝ) {g ε : ℝ} (hg : 0≤g) (ep : 0≤ε) (e1 : ε≤1) :
    Integrable (powerTilt l g ε c R) ν ∧ Integrable (fun x=>powerTilt l g ε c R x*log (powerTilt l g ε c R x)) ν ∧
      ∀p : ℝ,0≤p → Integrable (fun x=>(powerTilt l g ε c R x)^p) ν := by
  let u:=@powerTilt n l g ε c R
  have nn (x) : 0≤u x:=powerTilt_nn l g ep c R x
  have m : Measurable u:=powerTilt_meas ..
  have pow (p : ℝ) (hp : 0≤p) : Integrable (fun x=>(u x)^p) ν := by
    apply (integrable_const ((((1+|l|)*(1+max R 0))^g)^p)).mono' (m.pow_const p).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (nn _) _)]
    exact Real.rpow_le_rpow (nn _) (cap_bound _ _ _ hg ep e1 _) hp
  refine ⟨by simpa [u] using pow 1 zero_le_one,?_,pow⟩
  apply ((integrable_const (1:ℝ) (μ:=ν)).add ((pow 2 (by norm_num)).div_const (2-1))).mono' (m.mul m.log).aestronglyMeasurable
  exact .of_forall fun x=>mul_log_bound (nn x) (by norm_num : (1:ℝ)<2)

theorem cap_convex {n : ℕ} (c R : ℝ) : Convex ℝ (@powerCap n c R) := by
  intro x hx y hy v w hv hw sum
  refine ⟨?_,?_⟩
  · apply (norm_add_le ..).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hv,abs_of_nonneg hw]
    nlinarith [mul_le_mul_of_nonneg_left hx.1 hv,mul_le_mul_of_nonneg_left hy.1 hw, congrArg (·*R) sum]
  · change c≤v*coord x+w*coord y
    nlinarith [mul_le_mul_of_nonneg_left hx.2 hv,mul_le_mul_of_nonneg_left hy.2 hw,congrArg (·*c) sum]

theorem normalized_shape {n : ℕ} (ν : Measure (Space n)) (l c R : ℝ) {g ε s : ℝ} (ep : 0≤ε)
    (gs : 0≤g*s) (gs1 : g*s≤1) (lc : l≤c) (Z : 0<moment ν (powerTilt l g ε c R) 1) :
    PowerConcave s (normalized ν (powerTilt l g ε c R)) := by
  let z:=moment ν (powerTilt l g ε c R) 1
  let u:=normalized ν (powerTilt l g ε c R)
  have pos : posSet u=powerCap c R := by
    ext x;by_cases h:x∈powerCap c R
    · simp [posSet,u,normalized,powerTilt,h,div_pos (base_pos l g ep x) Z]
    · simp [posSet,u,normalized,powerTilt,h]
  have value (x : Space n) (h:x∈powerCap c R) :
      (u x)^s=(1+ε*(coord x-l))^(g*s)/z^s := by
    have le : 0≤coord x-l:=by linarith [h.2]
    dsimp [u,normalized];rw [powerTilt,indicator_of_mem h,Real.div_rpow (base_pos l g ep x).le Z.le]
    unfold powerBase;rw [max_eq_left le,←Real.rpow_mul (by positivity)]
  change ConcaveOn ℝ (posSet u) _
  rw [pos];refine ⟨cap_convex c R,?_⟩
  intro x hx y hy v w hv hw sum
  have hz:=cap_convex c R hx hy hv hw sum
  change v • (u x)^s+w • (u y)^s≤(u (v • x+w • y))^s
  rw [value _ hx,value _ hy,value _ hz]
  have xn : 0≤1+ε*(coord x-l):=by have:=hx.2;nlinarith [mul_nonneg ep (sub_nonneg.mpr (lc.trans hx.2))]
  have yn : 0≤1+ε*(coord y-l):=by nlinarith [mul_nonneg ep (sub_nonneg.mpr (lc.trans hy.2))]
  have H:=(Real.concaveOn_rpow gs gs1).2 (show 1+ε*(coord x-l)∈Ici 0 from xn)
    (show 1+ε*(coord y-l)∈Ici 0 from yn) hv hw sum
  simp only [smul_eq_mul] at H ⊢
  have arg : 1+ε*(coord (v • x+w • y)-l)=v*(1+ε*(coord x-l))+w*(1+ε*(coord y-l)) := by
    change 1+ε*((v*coord x+w*coord y)-l)=_
    rw [show w=1-v by linarith];ring
  rw [arg,←mul_div_assoc,←mul_div_assoc,←add_div]
  exact div_le_div_of_nonneg_right H (Real.rpow_nonneg Z.le _)

end PowerTail
