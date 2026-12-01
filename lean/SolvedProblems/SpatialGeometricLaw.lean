module

public import SolvedProblems.SpatialLossEstimates
public import Mathlib.Probability.Distributions.Geometric

@[expose] public section
noncomputable section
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
