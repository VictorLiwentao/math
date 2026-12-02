module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section
noncomputable section

section
namespace QuadraticChart
open Metric Set
open scoped InnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The chart is given in the orthogonal tangent/normal splitting, with its genuine L² metric. -/
abbrev Ambient (E F : Type*) := WithLp 2 (E×F)

def graph (f : E→F) (x : E) : Ambient E F := WithLp.toLp 2 (x,f x)

structure Chart (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (R K η : ℝ) where
  form : E →L[ℝ] E →L[ℝ] F
  symmetric : ∀ u v,form u v=form v u
  unit_bound : ∀ u, ‖u‖=1 → ‖form u u‖≤K
  error : E→F
  zero_error : error 0=0
  differentiable : ∀ x∈ball 0 R,DifferentiableAt ℝ error x
  residual_bound : ∀ x∈ball 0 R, ‖fderiv ℝ error x‖≤η
  radius_pos : 0<R
  quad_nonneg : 0≤K
  error_nonneg : 0≤η
  error_small : η≤1/3

namespace Chart

variable {R K η : ℝ} (h : Chart E F R K η)

def height (x : E) := h.form x x+h.error x

@[simp] theorem height_zero : h.height 0=0 := by simp [height,h.zero_error]

theorem diagonal_bound (x : E) : ‖h.form x x‖≤K*‖x‖^2 := by
  by_cases xz : x=0
  · simp [xz]
  have nz := norm_ne_zero_iff.mpr xz
  have b := h.unit_bound (‖x‖⁻¹ • x) (norm_smul_inv_norm (𝕜:=ℝ) xz)
  simp only [map_smul,ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm] at b
  have ht := mul_le_mul_of_nonneg_left b (sq_nonneg ‖x‖)
  field_simp [nz] at ht
  nlinarith

theorem form_norm : ‖h.form‖≤K := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm h.quad_nonneg
  intro u hu
  apply ContinuousLinearMap.opNorm_le_of_unit_norm h.quad_nonneg
  intro v hv
  have eq : (4:ℝ) • h.form u v=h.form (u+v) (u+v)-h.form (u-v) (u-v) := by
    simp only [map_add,map_sub,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,h.symmetric v u]
    module
  have norm := norm_sub_le (h.form (u+v) (u+v)) (h.form (u-v) (u-v))
  rw [←eq,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤4)] at norm
  have p := h.diagonal_bound (u+v)
  have m := h.diagonal_bound (u-v)
  rw [norm_add_sq_real,hu,hv] at p
  rw [norm_sub_sq_real,hu,hv] at m
  linarith

theorem residual_diff {u v : E} (hu : u∈ball 0 R) (hv : v∈ball 0 R) :
    ‖h.error v-h.error u‖≤η*‖v-u‖ :=
  (convex_ball (0:E) R).norm_image_sub_le_of_norm_fderiv_le h.differentiable h.residual_bound hu hv

theorem height_diff {u v : E} (hu : u∈ball 0 R) (hv : v∈ball 0 R) :
    ‖h.height v-h.height u‖≤(2*K*R+η)*‖v-u‖ := by
  have a := h.form.le_opNorm₂ (v-u) v
  have b := h.form.le_opNorm₂ u (v-u)
  have U : ‖u‖≤R := by simpa [mem_ball] using (le_of_lt hu : dist u 0≤R)
  have V : ‖v‖≤R := by simpa using (le_of_lt hv : dist v 0≤R)
  have k0 := h.quad_nonneg
  have fn := h.form_norm
  have ia : ‖h.form (v-u) v‖≤K*‖v-u‖*R := a.trans (by gcongr)
  have ib : ‖h.form u (v-u)‖≤K*R*‖v-u‖ := b.trans (by gcongr)
  have e : h.height v-h.height u = h.form (v-u) v+h.form u (v-u)+(h.error v-h.error u) := by
    simp only [height,map_sub,ContinuousLinearMap.sub_apply]; abel
  rw [e]
  have c := norm_add_le (h.form (v-u) v) (h.form u (v-u))
  have d := norm_add_le (h.form (v-u) v+h.form u (v-u)) (h.error v-h.error u)
  linarith [h.residual_diff hu hv]

def slope (K R η : ℝ) := Real.sqrt (1+(2*K*R+η)^2)

theorem slope_pos : 0<slope K R η := Real.sqrt_pos.mpr (by positivity)

theorem graph_dist (u v : E) : dist (graph h.height u) (graph h.height v)^2=
    ‖u-v‖^2+‖h.height u-h.height v‖^2 := by
  rw [dist_eq_norm,WithLp.prod_norm_sq_eq_of_L2]; rfl

theorem chart_lipschitz : LipschitzOnWith (slope K R η).toNNReal (graph h.height) (ball 0 R) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Real.coe_toNNReal _ slope_pos.le,dist_eq_norm x y]
  apply (sq_le_sq₀ dist_nonneg (mul_nonneg slope_pos.le (norm_nonneg _))).mp
  rw [h.graph_dist,mul_pow,show (slope K R η)^2=1+(2*K*R+η)^2 from Real.sq_sqrt (by positivity)]
  have sup := h.height_diff hy hx
  have C : 0≤2*K*R+η := by nlinarith [h.quad_nonneg,h.radius_pos,h.error_nonneg,mul_nonneg h.quad_nonneg h.radius_pos.le]
  have mag := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg C (norm_nonneg _))).mpr sup
  nlinarith

end Chart
end QuadraticChart
end

section
namespace QuadraticChart.Chart
open Metric Set
open scoped InnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {R K η : ℝ} (h : Chart E F R K η)

def radial (u : E) (t : ℝ) := Real.sqrt (t^2+‖h.height (t • u)‖^2)

theorem radial_eq (u : E) (hu : ‖u‖=1) (t : ℝ) : h.radial u t=‖graph h.height (t • u)‖ := by
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity),WithLp.prod_norm_sq_eq_of_L2]
  change _=‖t • u‖^2+_
  simp [norm_smul,hu,graph]

theorem ray_in {u : E} (hu : ‖u‖=1) {t : ℝ} (ht : t∈Ioo 0 R) : t • u∈ball (0:E) R := by
  simpa [mem_ball,norm_smul,hu,abs_of_pos ht.1] using ht.2

def velocity (u : E) (t : ℝ) := (2*t) • h.form u u+fderiv ℝ h.error (t • u) u

theorem height_ray_deriv {u : E} (hu : ‖u‖=1) {t : ℝ} (ht : t∈Ioo 0 R) :
    HasDerivAt (fun z : ℝ => h.height (z • u)) (h.velocity u t) t := by
  have arg : HasDerivAt (fun z : ℝ => z • u) u t := by simpa using (hasDerivAt_id t).smul_const u
  have res := (h.differentiable _ (ray_in hu ht)).hasFDerivAt.comp_hasDerivAt t arg
  have quad : HasDerivAt (fun z : ℝ => z^2) (2*t) t := by simpa using (hasDerivAt_pow 2 t)
  have sum := (quad.smul_const (h.form u u)).add res
  convert sum using 1
  · ext z; simp [height,map_smul,smul_smul,pow_two]
  · rfl

/-- Quantitative Euler identity for a homogeneous quadratic graph with a C¹ residual. -/
theorem velocity_error {u : E} (hu : ‖u‖=1) {t : ℝ} (ht : t∈Ioo 0 R) :
    ‖t • h.velocity u t-(2:ℝ) • h.height (t • u)‖≤3*η*t := by
  have D := (fderiv ℝ h.error (t • u)).le_opNorm u
  rw [hu,mul_one] at D
  have De := D.trans (h.residual_bound _ (ray_in hu ht))
  have e := h.residual_diff (mem_ball_self h.radius_pos) (ray_in hu ht)
  simp only [h.zero_error,sub_zero,norm_smul,Real.norm_eq_abs,abs_of_pos ht.1,hu,mul_one] at e
  have eq : t • h.velocity u t-(2:ℝ) • h.height (t • u)=
      t • fderiv ℝ h.error (t • u) u-(2:ℝ) • h.error (t • u) := by
    simp only [height,velocity,map_smul,ContinuousLinearMap.smul_apply,smul_add,smul_smul]; module
  rw [eq]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos ht.1,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2)]
  nlinarith [mul_le_mul_of_nonneg_left De ht.1.le]

theorem radial_deriv {u : E} (hu : ‖u‖=1) {t : ℝ} (ht : t∈Ioo 0 R) :
    ∃ v : ℝ,HasDerivAt (h.radial u) v t ∧ 1/2≤v := by
  let x := h.height (t • u)
  let v := h.velocity u t
  let s := Real.sqrt (t^2+‖x‖^2)
  have pos : 0<t^2+‖x‖^2 := by nlinarith [ht.1,sq_pos_of_pos ht.1,sq_nonneg ‖x‖]
  have sp : 0<s := Real.sqrt_pos.mpr pos
  have ss : s^2=t^2+‖x‖^2 := Real.sq_sqrt pos.le
  have lo : t≤s := (sq_le_sq₀ ht.1.le sp.le).mp (by linarith [sq_nonneg ‖x‖])
  have base : HasDerivAt (fun z : ℝ => z^2) (2*t) t := by simpa using (hasDerivAt_pow 2 t)
  refine ⟨(2*t+2*⟪x,v⟫_ℝ)/(2*s),(base.add (h.height_ray_deriv hu ht).norm_sq).sqrt pos.ne',?_⟩
  let b := t • v-(2:ℝ) • x
  have eq : t • v=(2:ℝ) • x+b := by dsimp [b]; abel
  have eb : ‖b‖≤t := (h.velocity_error hu ht).trans (by nlinarith [mul_le_mul_of_nonneg_right h.error_small ht.1.le])
  have prod : t*⟪x,v⟫_ℝ=2*‖x‖^2+⟪x,b⟫_ℝ := by
    rw [←real_inner_smul_right,eq,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  have lower := (neg_le_of_abs_le (abs_real_inner_le_norm x b))
  have major := mul_le_mul_of_nonneg_left eb (norm_nonneg x)
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right (a:=t) _ ht.1
  nlinarith [sq_nonneg (t-‖x‖),sq_nonneg ‖x‖,mul_le_mul_of_nonneg_left lo sp.le]

theorem radial_slope {u : E} (hu : ‖u‖=1) {a b : ℝ} (ha : a∈Ioo 0 R) (hb : b∈Ioo 0 R)
    (hab : a≤b) : (1/2:ℝ)*(b-a)≤h.radial u b-h.radial u a := by
  have derivs := fun t (ht : t∈Ioo 0 R) => h.radial_deriv hu ht
  have diff : DifferentiableOn ℝ (h.radial u) (Ioo 0 R) := fun t ht =>
    (derivs t ht).choose_spec.1.differentiableAt.differentiableWithinAt
  apply (convex_Ioo (0:ℝ) R).mul_sub_le_image_sub_of_le_deriv diff.continuousOn
    (diff.mono interior_subset) (fun x hx => ?_) a ha b hb hab
  obtain ⟨v,H,ge⟩ := derivs x (interior_subset hx)
  rwa [H.deriv]

theorem shell_width {u : E} (hu : ‖u‖=1) {a b r δ : ℝ} (ha : a∈Ioo 0 R) (hb : b∈Ioo 0 R)
    (A : h.radial u a∈Icc (r-δ) (r+δ)) (B : h.radial u b∈Icc (r-δ) (r+δ)) :
    |b-a|≤4*δ := by
  rcases le_total a b with ab|ba
  · rw [abs_of_nonneg (sub_nonneg.mpr ab)]; linarith [h.radial_slope hu ha hb ab,A.1,B.2]
  · rw [abs_of_nonpos (sub_nonpos.mpr ba)]; linarith [h.radial_slope hu hb ha ba,B.1,A.2]

end QuadraticChart.Chart
end

section
namespace QuadraticChart
open Set Metric MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

/-- One-dimensional weighted radial measure of a set with controlled diameter inside (0,R). -/
theorem radial_measure_le {R w : ℝ} (n : ℕ) (s : Set (Ioi (0:ℝ))) (hs : MeasurableSet s)
    (bound : ∀ t∈s,t.val≤R) (width : ∀ a∈s,∀ b∈s,|a.val-b.val|≤w) :
    volumeIoiPow n s≤ENNReal.ofReal (R^n)*ENNReal.ofReal w := by
  have size : volume (Subtype.val '' s)≤ENNReal.ofReal w := by
    apply (Real.volume_le_diam _).trans
    apply Metric.ediam_le
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    rw [edist_dist,Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (width a ha b hb)
  rw [volumeIoiPow,withDensity_apply _ hs]
  calc
    _ ≤ ∫⁻ _ in s,ENNReal.ofReal (R^n) ∂(volume.comap Subtype.val) := by
      apply setLIntegral_mono' hs
      intro t ht
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ t.property.le (bound t ht) _)
    _ = ENNReal.ofReal (R^n)*volume (Subtype.val '' s) := by
      rw [setLIntegral_const,comap_subtype_coe_apply measurableSet_Ioi]
    _ ≤ _ := by gcongr

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A measurable shell with all radial sections of width at most w has Haar mass at most
`m * unit ball mass * R^(m-1) * w`, including every endpoint in each section. -/
theorem polar_shell_bound (μ : Measure E) [μ.IsAddHaarMeasure] {s : Set E} (hs : MeasurableSet s)
    (nz : 0∉s) {R w : ℝ} (bound : ∀ x∈s,‖x‖≤R)
    (width : ∀ u : E,‖u‖=1 → ∀ a b : ℝ,0<a → 0<b → a • u∈s → b • u∈s → |a-b|≤w) :
    μ s ≤ ENNReal.ofReal (R^(Module.finrank ℝ E-1))*ENNReal.ofReal w*
      ((Module.finrank ℝ E:ℝ≥0∞)*μ (ball 0 1)) := by
  let domain : Set E := {0}ᶜ
  let e := homeomorphUnitSphereProd E
  let A := (fun z : sphere (0:E) 1 × Ioi (0:ℝ) => z.2.val • z.1.val) ⁻¹' s
  have meas : MeasurableSet A := (measurable_subtype_coe.comp measurable_snd).smul
    (measurable_subtype_coe.comp measurable_fst) hs
  have mp := μ.measurePreserving_homeomorphUnitSphereProd
  have eq : μ s=(μ.toSphere.prod (volumeIoiPow (Module.finrank ℝ E-1))) A := by
    rw [←mp.map_eq,Measure.map_apply (homeomorphUnitSphereProd E).measurable meas,
      comap_subtype_coe_apply (measurableSet_singleton _).compl]
    congr 1
    ext x
    constructor
    · intro hx
      have px : x∈domain := fun ex => nz (ex ▸ hx)
      refine ⟨⟨x,px⟩,?_,rfl⟩
      change (((e.symm (e ⟨x,px⟩)).val)∈s)
      simpa using hx
    · rintro ⟨z,hz,rfl⟩
      change (e.symm (e z)).val∈s at hz
      simpa using hz
  rw [eq,Measure.prod_apply meas]
  calc
    _ ≤ ∫⁻ _ : sphere (0:E) 1,ENNReal.ofReal (R^(Module.finrank ℝ E-1))*ENNReal.ofReal w ∂μ.toSphere := by
      apply lintegral_mono
      intro u
      have hu : ‖(u:E)‖=1 := mem_sphere_zero_iff_norm.mp u.property
      apply radial_measure_le _ _ ((measurable_const.prodMk measurable_id) meas)
      · intro t ht
        have hmem : t.val • (u:E)∈s := ht
        simpa [norm_smul,hu,abs_of_pos t.property] using bound _ hmem
      · intro a ha b hb
        exact width _ hu _ _ a.property b.property ha hb
    _ = _ := by rw [lintegral_const,Measure.toSphere_apply_univ]

end QuadraticChart
end

section
namespace QuadraticChart.Chart
open Metric Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal MeasureTheory
variable {E F V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MetricSpace V] [MeasurableSpace V] [BorelSpace V]
  {R K η : ℝ} (h : Chart E F R K η)
local notation "m" => Module.finrank ℝ E

/-- Rotated and translated tangent coordinates on the ambient ball. -/
def Presents (M : Set V) (i : Ambient E F → V) := Isometry i ∧
  ∀ y∈ball (i 0) R,y∈M ↔ ∃ z∈ball (0:E) R,i (graph h.height z)=y

def baseShell (r δ : ℝ) := {z : E | z∈ball 0 R ∧ ‖graph h.height z‖∈Icc (r-δ) (r+δ)}

theorem baseShell_measurable (r δ : ℝ) : MeasurableSet (h.baseShell r δ) := by
  let f := fun z : ball (0:E) R => ‖graph h.height z.val‖
  have mc : Continuous f := h.chart_lipschitz.continuousOn.restrict.norm
  have eq : h.baseShell r δ = Subtype.val '' (f ⁻¹' Icc (r-δ) (r+δ)) := by
    ext z
    exact ⟨fun ⟨hb,hs⟩ => ⟨⟨z,hb⟩,hs,rfl⟩,fun ⟨a,ha,he⟩ => he ▸ ⟨a.property,ha⟩⟩
  rw [eq]
  exact (MeasurableEmbedding.subtype_coe isOpen_ball.measurableSet).measurableSet_image.mpr
    (mc.measurable measurableSet_Icc)

theorem baseShell_bound {r δ : ℝ} (hr : δ<r) :
    μH[(m:ℝ)] (h.baseShell r δ)≤ENNReal.ofReal (R^(m-1))*ENNReal.ofReal (4*δ)*
      ((m:ℝ≥0∞)*μH[(m:ℝ)] (ball (0:E) 1)) := by
  apply polar_shell_bound _ (h.baseShell_measurable r δ)
  · intro hm
    have hz : graph h.height 0 = 0 := by simp [graph,h.height_zero]
    have lo := hm.2.1
    rw [hz,norm_zero] at lo
    linarith
  · intro z hz
    simpa only [dist_zero_right] using (le_of_lt hz.1 : dist z 0≤R)
  · intro u hu a b ha hb A B
    have ra : a<R := by simpa [mem_ball,norm_smul,hu,abs_of_pos ha] using A.1
    have rb : b<R := by simpa [mem_ball,norm_smul,hu,abs_of_pos hb] using B.1
    apply h.shell_width hu ⟨hb,rb⟩ ⟨ha,ra⟩
    · rw [h.radial_eq _ hu]; exact B.2
    · rw [h.radial_eq _ hu]; exact A.2

def shell (x : V) (r δ : ℝ) := {y : V | dist y x∈Icc (r-δ) (r+δ)}

theorem shell_mass {M : Set V} {i : Ambient E F → V} (chart : h.Presents M i) {r δ : ℝ}
    (hr : δ<r) (inside : r+δ<R) : μH[(m:ℝ)] (M ∩ shell (i 0) r δ) ≤
    ENNReal.ofReal (slope K R η)^m*(ENNReal.ofReal (R^(m-1))*ENNReal.ofReal (4*δ)*
      ((m:ℝ≥0∞)*μH[(m:ℝ)] (ball (0:E) 1))) := by
  let p := i ∘ graph h.height
  have inclusion : M ∩ shell (i 0) r δ⊆p '' (h.baseShell r δ) := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := (chart.2 y (lt_of_le_of_lt hy.2.2 inside)).mp hy.1
    have hg : dist (i (graph h.height z)) (i 0)=‖graph h.height z‖ :=
      (chart.1.dist_eq _ _).trans (dist_zero_right _)
    exact ⟨z,⟨hz,hg ▸ hy.2⟩,rfl⟩
  have lip : LipschitzOnWith (slope K R η).toNNReal p (h.baseShell r δ) := by
    intro x hx y hy
    rw [show edist (p x) (p y)=edist (graph h.height x) (graph h.height y) from chart.1 _ _]
    exact h.chart_lipschitz hx.1 hy.1
  have area := lip.hausdorffMeasure_image_le (d:=(m:ℝ)) (by positivity)
  rw [ENNReal.rpow_natCast] at area
  exact (measure_mono inclusion).trans (area.trans (mul_le_mul_right (h.baseShell_bound hr) _))

theorem graph_zero : graph h.height 0=0 := by simp [graph,h.height_zero]

theorem inner_ball_mass {M : Set V} {i : Ambient E F → V} (chart : h.Presents M i) {δ : ℝ}
    (pos : 0<δ) (inside : δ<R) :
    ENNReal.ofReal ((δ/slope K R η)^m)*μH[(m:ℝ)] (ball (0:E) 1)≤μH[(m:ℝ)] (M ∩ ball (i 0) δ) := by
  let p := i ∘ graph h.height
  have anti : AntilipschitzWith 1 p := by
    intro x y
    simpa only [ENNReal.coe_one,one_mul,Function.comp_apply,p,chart.1.edist_eq,graph,WithLp.fst] using
      (WithLp.edist_fst_le (p:=2) (graph h.height x) (graph h.height y))
  let D := ball (0:E) (δ/slope K R η)
  have ge : 1≤slope K R η := Real.one_le_sqrt.mpr (by linarith [sq_nonneg (2*K*R+η)])
  have inc : p '' D ⊆ M ∩ ball (i 0) δ := by
    rintro _ ⟨x,hx,rfl⟩
    have xb : x∈ball (0:E) R := hx.trans_le ((div_le_self pos.le ge).trans inside.le)
    have H := h.chart_lipschitz.dist_le_mul x xb 0 (mem_ball_self h.radius_pos)
    rw [h.graph_zero,Real.coe_toNNReal _ slope_pos.le] at H
    have d : dist (p x) (i 0)<δ := (chart.1.dist_eq _ _).trans_lt (H.trans_lt (by
      rw [mul_comm]; exact (lt_div_iff₀ slope_pos).mp hx))
    exact ⟨(chart.2 (p x) (d.trans inside)).mpr ⟨x,xb,rfl⟩,d⟩
  have H := anti.le_hausdorffMeasure_image (d:=(m:ℝ)) (by positivity) D
  simp only [ENNReal.coe_one,ENNReal.one_rpow,one_mul] at H
  rw [←Measure.addHaar_ball_of_pos (μH[(m:ℝ)] : Measure E) (0:E) (div_pos pos slope_pos)]
  exact H.trans (measure_mono inc)

end QuadraticChart.Chart
end

section
namespace QuadraticChart
open Metric Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal MeasureTheory
variable {E F V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MetricSpace V] [MeasurableSpace V] [BorelSpace V]
local notation "m" => Module.finrank ℝ E

/-- A tangent chart centered at each point, with uniform radius, quadratic bound and residual bound. -/
def Covered (M : Set V) (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (R K η : ℝ) :=
  ∀ x∈M,∃ h : Chart E F R K η,∃ i : Ambient E F→V,i 0=x ∧ h.Presents M i

/-- Uniform shell probabilities and normalized local volume for every near-quadratic chart.
The shell includes both boundary spheres, so it majorizes either convention for the ball difference. -/
theorem uniform_bounds {M : Set V} {R K η : ℝ} (charts : Covered M E F R K η)
    (P : Measure V) [IsProbabilityMeasure P] (A : ℝ≥0)
    (density : P≤(A:ℝ≥0∞) • (μH[(m:ℝ)] : Measure V).restrict M)
    {v : ℝ≥0} (volume_eq : μH[(m:ℝ)] M=(v:ℝ≥0∞)) (vol_pos : 0<v) :
    ∀ x∈M,
      (∀ r δ : ℝ,0<δ → δ<r → r+δ<R →
        P (Chart.shell x r δ)≤4*(m:ℝ≥0∞)*μH[(m:ℝ)] (ball (0:E) 1)*A*
          ENNReal.ofReal (Chart.slope K R η)^m*ENNReal.ofReal (R^(m-1))*ENNReal.ofReal δ) ∧
      (∀ δ : ℝ,0<δ → δ<R →
        ENNReal.ofReal ((δ/Chart.slope K R η)^m)*μH[(m:ℝ)] (ball (0:E) 1)/(v:ℝ≥0∞)≤
          μH[(m:ℝ)] (M∩ball x δ)/(μH[(m:ℝ)] M)) := by
  intro x hx
  obtain ⟨h,i,rfl,H⟩ := charts x hx
  constructor
  · intro r δ pos hr inside
    let S := Chart.shell (i 0) r δ
    have meas : MeasurableSet S := (continuous_id.dist continuous_const).measurable measurableSet_Icc
    have p := density S
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply meas,inter_comm] at p
    refine p.trans ((mul_le_mul_right (h.shell_mass H hr inside) _).trans_eq ?_)
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)]
    norm_num
    ring
  · intro δ pos inside
    rw [volume_eq]
    simp only [div_eq_mul_inv]
    exact mul_le_mul_left (h.inner_ball_mass H pos inside) _

/-- Differences of ambient open or closed balls are all contained in the closed shell. -/
theorem ball_difference_subset (x : V) (r δ : ℝ) (outerClosed innerClosed : Bool) :
    (if outerClosed then closedBall x (r+δ) else ball x (r+δ)) \
      (if innerClosed then closedBall x (r-δ) else ball x (r-δ)) ⊆ Chart.shell x r δ := by
  intro y hy
  obtain ⟨outer,inner⟩ := hy
  constructor
  · cases innerClosed
    · exact le_of_not_gt inner
    · exact (lt_of_not_ge inner).le
  · cases outerClosed
    · exact (show dist y x<r+δ from outer).le
    · exact outer

end QuadraticChart
end
