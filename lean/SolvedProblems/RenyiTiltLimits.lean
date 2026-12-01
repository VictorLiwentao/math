module

public import SolvedProblems.RenyiPowerTilt

@[expose] public section
noncomputable section
namespace PowerTail
open MeasureTheory Real Set Filter
open scoped Topology

def slope (j : ℕ) : ℝ := (radius j)⁻¹
theorem slope_pos (j : ℕ) : 0<slope j:=by unfold slope radius;positivity
theorem slope_le (j : ℕ) : slope j≤1:=by unfold slope;rw [inv_le_one₀ (by unfold radius;positivity)];unfold radius;linarith [Nat.cast_nonneg (α:=ℝ) j]

theorem powerTilt_limit {n : ℕ} (l g c : ℝ) {R : ℕ→ℝ} (big : Tendsto R atTop atTop) (x : Space n) :
    Tendsto (fun j=>powerTilt l g (slope j) c (R j) x) atTop (𝓝 (if c≤coord x then 1 else 0)) := by
  have sl : Tendsto slope atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have z : Tendsto (fun j=>1+slope j*max (coord x-l) 0) atTop (𝓝 1):=by simpa using tendsto_const_nhds.add (sl.mul_const (max (coord x-l) 0))
  by_cases hc:c≤coord x
  · rw [if_pos hc]
    have p:=z.rpow_const (p:=g) (Or.inl one_ne_zero)
    simp only [Real.one_rpow] at p;apply p.congr'
    filter_upwards [big.eventually (eventually_ge_atTop ‖x‖)] with j hj
    simp [powerTilt,powerCap,hj,hc,powerBase]
  · simp [powerTilt,powerCap,hc]

theorem poly_majorant {n : ℕ} {a b g t : ℝ} (ha : 0<a) (hb : 0<b) (hg : 0<g) (ht : 0<t)
    (sub : g*t<exponent n a b) (l : ℝ) :
    ∃F : Space n→ℝ,Integrable F (reference n a b) ∧ ∀j c R x,(powerTilt l g (slope j) c R x)^t≤F x := by
  let D:=(1+|l|)^(g*t)
  refine ⟨fun x=>D*(1+‖x‖)^(g*t),(reference_poly n ha hb (mul_nonneg hg.le ht.le) sub).const_mul D,?_⟩
  intro j c R x
  by_cases h:x∈powerCap c R
  · rw [powerTilt,indicator_of_mem h]
    have z:=Real.rpow_le_rpow (base_pos l g (slope_pos j).le x).le (base_bound l hg.le (slope_pos j).le (slope_le j) x) ht.le
    rwa [←Real.rpow_mul (by positivity : 0≤(1+|l|)*(1+‖x‖)),Real.mul_rpow (by positivity) (by positivity)] at z
  · rw [powerTilt,indicator_of_notMem h,Real.zero_rpow ht.ne'];unfold D;positivity

theorem small_order_limit {n : ℕ} {a b g t : ℝ} (ha : 0<a) (hb : 0<b) (hg : 0<g) (ht : 0<t)
    (sub : g*t<exponent n a b) (l c : ℝ) {R : ℕ→ℝ} (big : Tendsto R atTop atTop) :
    Tendsto (fun j=>moment (reference n a b) (powerTilt l g (slope j) c (R j)) t) atTop (𝓝 (mass (reference n a b) c)) := by
  obtain ⟨F,int,bound⟩:=poly_majorant ha hb hg ht sub l
  rw [mass_eq_integral]
  apply tendsto_integral_of_dominated_convergence F (fun _=>((powerTilt_meas ..).pow_const t).aestronglyMeasurable) int
  · intro j;filter_upwards with x
    simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (powerTilt_nn l g (slope_pos j).le c (R j) x) _)] using bound j c (R j) x
  · filter_upwards with x
    have h:=(powerTilt_limit l g c big x).rpow_const (p:=t) (.inr ht.le)
    by_cases e:c≤coord x <;> simpa [e,Real.zero_rpow ht.ne'] using h

theorem small_entropy_limit {n : ℕ} {a b g : ℝ} (ha : 0<a) (hb : 0<b) (hg : 0<g)
    (sub : g<exponent n a b) (l c : ℝ) {R : ℕ→ℝ} (big : Tendsto R atTop atTop) :
    Tendsto (fun j=>logMoment (reference n a b) (powerTilt l g (slope j) c (R j))) atTop (𝓝 0) := by
  let t:=(1+exponent n a b/g)/2
  have ht : 1<t:=by unfold t;have h:=(lt_div_iff₀ hg).mpr (show 1*g<exponent n a b by simpa);linarith
  have tk : g*t<exponent n a b:=by dsimp [t];field_simp; nlinarith
  obtain ⟨F,int,bound⟩:=poly_majorant ha hb hg (zero_lt_one.trans ht) tk l
  haveI := reference_probability n ha hb (hg.trans sub)
  have z : (∫_ : Space n,(0:ℝ) ∂reference n a b)=0:=integral_zero _ _;rw [←z]
  apply tendsto_integral_of_dominated_convergence (fun x=>1+F x/(t-1))
    (fun j=>((powerTilt_meas ..).mul (powerTilt_meas ..).log).aestronglyMeasurable) ((integrable_const _).add (int.div_const _))
  · intro j;filter_upwards with x
    exact (mul_log_bound (powerTilt_nn l g (slope_pos j).le c (R j) x) ht).trans (by gcongr;exact bound j c (R j) x)
  · filter_upwards with x
    have h:=Real.continuous_mul_log.continuousAt.tendsto.comp (powerTilt_limit l g c big x)
    by_cases e:c≤coord x <;> simpa [Function.comp_def,e] using h

end PowerTail
