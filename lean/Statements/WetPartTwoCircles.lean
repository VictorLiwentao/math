module
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic.Linarith
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.InnerProductSpace.TwoDim
@[expose] public section
noncomputable section

section
namespace WetHull
open Set Metric Finset
open scoped Pointwise InnerProductSpace
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
def hull {ι : Type*} {d : ℕ} (P : ι → Space d) := convexHull ℝ (Set.range P)
def gap {ι : Type*} {d : ℕ} (x : Space d) (P : ι → Space d) := infDist x (hull P)

theorem sample_mem {d : ℕ} {ι : Type*} (P : ι → Space d) (i : ι) : P i ∈ hull P :=
  subset_convexHull ℝ _ (Set.mem_range_self i)
theorem hull_compact {d : ℕ} {ι : Type*} [Fintype ι] (P : ι → Space d) : IsCompact (hull P) :=
  (finite_range P).isCompact_convexHull ℝ
theorem hull_ne {d : ℕ} {ι : Type*} [Nonempty ι] (P : ι → Space d) : (hull P).Nonempty :=
  (range_nonempty P).mono (subset_convexHull ℝ _)
theorem nearest {d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] (x : Space d) (P : ι → Space d) :
    ∃ a∈hull P, gap x P=dist x a := (hull_compact P).exists_infDist_eq_dist (hull_ne P) x

theorem gap_bound {d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] (x : Space d) (P Q : ι → Space d) :
    gap x Q ≤ gap x P + dist P Q := by
  let r := dist P Q
  have inc : hull P ⊆ hull Q + closedBall (0:Space d) r := by
    apply convexHull_min _ ((convex_convexHull ℝ _).add (convex_closedBall ..))
    rintro _ ⟨i,rfl⟩
    exact ⟨Q i,sample_mem Q i,P i-Q i,by simpa [dist_zero_right,←dist_eq_norm] using dist_le_pi_dist P Q i,by abel⟩
  obtain ⟨a,ha,eq⟩ := nearest x P
  obtain ⟨q,hq,v,hv,h⟩ := inc ha
  have hdist : dist a q≤r := by simpa [←h,dist_eq_norm] using (show ‖v‖≤r from by simpa using hv)
  exact (infDist_le_dist_of_mem hq).trans ((dist_triangle x a q).trans (add_le_add eq.ge hdist))
theorem gap_continuous {d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] :
    Continuous (fun w : Space d × (ι→Space d) => gap w.1 w.2) := by
  have bound (w z : Space d × (ι→Space d)) : gap w.1 w.2 ≤ gap z.1 z.2 + 2*dist w z := by
    rcases w with ⟨x,P⟩; rcases z with ⟨y,Q⟩
    have a := infDist_le_infDist_add_dist (x:=x) (y:=y) (s:=hull P)
    have b := gap_bound y Q P
    change infDist x (hull P) ≤ infDist y (hull Q) + (2:ℝ)*dist (x,P) (y,Q)
    change infDist y (hull P) ≤ infDist y (hull Q)+dist Q P at b
    rw [dist_comm Q P] at b
    rw [Prod.dist_eq]; linarith [le_max_left (dist x y) (dist P Q),le_max_right (dist x y) (dist P Q)]
  have lip : LipschitzWith 2 (fun w : Space d × (ι→Space d) => gap w.1 w.2) := by
    rw [lipschitzWith_iff_dist_le_mul]; intro w z; rw [Real.dist_eq,abs_le]
    have a:=bound w z; have b:=bound z w; rw [dist_comm z w] at b
    norm_num only [NNReal.coe_ofNat]; constructor <;> linarith
  exact lip.continuous

theorem touches_deletion {d n : ℕ} (x : Space d) (P : Fin (n+1)→Space d) :
    (univ.filter (fun i : Fin (n+1) => gap x P < gap x (P ∘ i.succAbove))).card ≤ d+1 := by
  classical
  obtain ⟨a,ha,eq⟩ := nearest x P
  let T := Caratheodory.minCardFinsetOfMemConvexHull ha
  have sub : (T:Set (Space d)) ⊆ range P := Caratheodory.minCardFinsetOfMemConvexHull_subseteq ha
  have mem : a∈convexHull ℝ (T:Set (Space d)) := Caratheodory.mem_minCardFinsetOfMemConvexHull ha
  have dim : T.card ≤ d+1 := by
    exact (by simpa [T] using (Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull ha).card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _)))
  let pick : T → Fin (n+1) := fun t => (sub t.property).choose
  have spec (t:T) : P (pick t) = t := (sub t.property).choose_spec
  let J : Finset (Fin (n+1)) := Finset.univ.image pick
  have inc : (univ.filter (fun i : Fin (n+1) => gap x P < gap x (P ∘ i.succAbove))) ⊆ J := by
    intro i hi
    by_contra out
    have inside : (T : Set (Space d)) ⊆ range (P ∘ i.succAbove) := by
      intro t ht
      let u : T := ⟨t,ht⟩
      have ne : pick u≠i := fun e => out (mem_image.mpr ⟨u,mem_univ _,e⟩)
      obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq ne
      exact ⟨j,by simpa only [Function.comp_apply,hj] using spec u⟩
    have H := infDist_le_dist_of_mem (x:=x) (convexHull_mono inside mem)
    exact (not_lt_of_ge (show gap x (P ∘ i.succAbove) ≤ gap x P by rwa [eq])) (mem_filter.mp hi).2
  exact (Finset.card_le_card inc).trans ((card_image_le.trans (by simp : (univ : Finset T).card ≤ T.card)).trans dim)

theorem improving_halfspace {d n : ℕ} [NeZero n] {x : Space d} (P : Fin n → Space d) (miss : x∉hull P) :
    ∃ u : Space d, u≠0 ∧ ∀ z : Space d, 0≤⟪u,z-x⟫_ℝ →
      gap x (Fin.cons z P)<gap x P := by
  obtain ⟨a,ha,eq⟩ := nearest x P
  have ne : x-a≠0 := sub_ne_zero.mpr (fun e => miss (e ▸ ha))
  refine ⟨x-a,ne,?_⟩; intro z hz
  let Q : Fin (n+1) → Space d := Fin.cons z P
  have sub : hull P ⊆ hull Q := by
    apply convexHull_mono; rintro _ ⟨i,rfl⟩; exact ⟨i.succ,by simp [Q]⟩
  have weak : gap x Q ≤ gap x P := infDist_le_infDist_of_subset sub (hull_ne P)
  apply lt_of_le_of_ne weak; intro same
  have min : ‖x-a‖=⨅ w : hull Q, ‖x-(w:Space d)‖ := by
    simpa only [←dist_eq_norm,←Metric.infDist_eq_iInf] using (show dist x a=infDist x (hull Q) from eq.symm.trans same.symm)
  have zmem : z ∈ hull Q := sample_mem Q 0
  have test : ⟪x-a,z-a⟫_ℝ ≤ 0 := (norm_eq_iInf_iff_real_inner_le_zero (convex_convexHull ℝ _) (sub ha)).mp min z zmem
  rw [show z-a=(z-x)+(x-a) by abel,inner_add_right,real_inner_self_eq_norm_sq] at test
  linarith [sq_pos_of_pos (norm_pos_iff.mpr ne)]

end WetHull
end

section
namespace WetHull
open Set Finset MeasureTheory
open scoped InnerProductSpace
variable {d : ℕ}
abbrev iid (μ : Measure (Space d)) (n : ℕ) := Measure.pi fun _ : Fin n => μ
def depth (μ : Measure (Space d)) (x : Space d) : ℝ :=
  ⨅ u : Space d, μ.real {z | 0 ≤ ⟪u,z-x⟫_ℝ}
def missChance (μ : Measure (Space d)) (n : ℕ) (x : Space d) : ℝ :=
  (iid μ n).real {P | x ∉ hull P}

def wetMass (μ : Measure (Space d)) (t : ℝ) := μ.real {x | depth μ x ≤ t}
def missingMass (μ : Measure (Space d)) (n : ℕ) := ∫ x, missChance μ n x ∂μ

end WetHull
end

section
namespace WetHull
open Set Finset MeasureTheory
open scoped InnerProductSpace
variable {d : ℕ}

theorem missing_iff {x : Space d} {ι : Type*} [Fintype ι] [Nonempty ι] (P : ι → Space d) :
    x ∉ hull P ↔ 0 < gap x P := by
  exact (hull_compact P).isClosed.notMem_iff_infDist_pos (hull_ne P)

theorem gap_meas {ι : Type*} [Fintype ι] [Nonempty ι] (x : Space d) :
    Measurable (fun P : ι → Space d => gap x P) :=
  ((gap_continuous (d:=d) (ι:=ι)).comp (continuous_const.prodMk continuous_id)).measurable
theorem missing_meas {ι : Type*} [Fintype ι] [Nonempty ι] (x : Space d) :
    MeasurableSet {P : ι → Space d | x ∉ hull P} := by
  simp_rw [missing_iff]; exact measurableSet_lt measurable_const (gap_meas x)

end WetHull
end

section
namespace WetHull
open Set Finset MeasureTheory
variable {d n : ℕ} (μ : Measure (Space d)) [IsProbabilityMeasure μ] [NeZero n]

theorem joint_missing_meas : MeasurableSet {u : Space d × (Fin n → Space d) | u.1 ∉ hull u.2} := by
  simp_rw [missing_iff]
  exact measurableSet_lt measurable_const (gap_continuous (d:=d) (ι:=Fin n)).measurable

theorem missing_expectation :
    missingMass μ n = ∫ P, μ.real (hull P)ᶜ ∂iid μ n := by
  let A := {u : Space d × (Fin n → Space d) | u.1 ∉ hull u.2}
  have hm : MeasurableSet A := joint_missing_meas
  have hh : Integrable (A.indicator (fun _ => (1:ℝ))) (μ.prod (iid μ n)) :=
    (integrable_const (1:ℝ)).indicator hm
  have he := (integral_prod _ hh).symm.trans (integral_prod_symm _ hh)
  have hleft (x : Space d) : (∫ P, A.indicator (fun _ => (1:ℝ)) (x,P) ∂iid μ n) = missChance μ n x := by
    exact integral_indicator_one (missing_meas x)
  have hright (P : Fin n → Space d) : (∫ x, A.indicator (fun _ => (1:ℝ)) (x,P) ∂μ) = μ.real (hull P)ᶜ := by
    exact integral_indicator_one (hull_compact P).isClosed.measurableSet.compl
  simpa only [hleft,hright,missingMass] using he


end WetHull
end

section
namespace WetHull
namespace Shell
open Set MeasureTheory Metric Filter
open scoped InnerProductSpace ENNReal Topology Pointwise ContDiff
abbrev Plane := Space 2
abbrev Sphere := Metric.sphere (0:Plane) 1
abbrev Ray := Set.Ioi (0:ℝ)
def surface : Measure Sphere := (volume : Measure Plane).toSphere
instance : IsFiniteMeasure surface := inferInstanceAs (IsFiniteMeasure (Measure.toSphere _))
theorem surface_pos : 0<surface univ := by
  exact Measure.measure_univ_pos.mpr ((volume : Measure Plane).toSphere_ne_zero)
def angular : Measure Sphere := (surface univ)⁻¹ • surface
instance : IsProbabilityMeasure angular where
  measure_univ := by simp [angular,Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel surface_pos.ne' (measure_ne_top _ _)]
theorem unit (v : Sphere) : ‖(v:Plane)‖=1 := by simpa using v.property
instance : NullSingletonClass surface where
  measure_singleton v := by
    let L := Submodule.span ℝ ({(v : Plane)} : Set Plane)
    have proper : L≠⊤ := by
      intro top
      have h := finrank_span_le_card (R:=ℝ) ({(v:Plane)} : Set Plane)
      change Module.finrank ℝ L≤_ at h
      rw [top,finrank_top] at h
      simpa using h
    have sub : Ioo (0:ℝ) 1 • ((↑) '' ({v}:Set Sphere) : Set Plane) ⊆ L := by
      rintro _ ⟨a,_,_,⟨w,hw,rfl⟩,rfl⟩
      exact L.smul_mem a (Submodule.subset_span (by subst w; exact mem_singleton _))
    rw [surface,Measure.toSphere_apply' _ (measurableSet_singleton _),measure_mono_null sub (Measure.addHaar_submodule volume L proper),mul_zero]
instance : NullSingletonClass angular where
  measure_singleton v := by simp [angular,Measure.smul_apply]

/-- A cap cut at one half the radius has uniformly positive angular mass. -/
theorem big_balls : ∃ b>0,∀ v : Sphere,b≤angular.real (ball v 1) := by
  have raw (v : Sphere) := Measure.toSphereBallBound_mul_measure_unitBall_le_toSphere_ball
    (volume : Measure Plane) (x:=v) (zero_lt_one : (0:ℝ)<1)
  let b := (Measure.toSphereBallBound (Module.finrank ℝ Plane) 1:ℝ≥0∞) * volume (ball (0:Plane) 1)
  have pos : 0<b := ENNReal.mul_pos (by exact_mod_cast (Measure.toSphereBallBound_pos (Module.finrank ℝ Plane) 1).ne')
    (Metric.measure_ball_pos volume 0 one_pos).ne'
  have fin : b≠⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top measure_ball_lt_top.ne
  refine ⟨(surface univ)⁻¹.toReal * b.toReal,?_,fun v => ?_⟩
  · exact mul_pos (ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) (ENNReal.inv_ne_top.mpr surface_pos.ne'))
      (ENNReal.toReal_pos pos.ne' fin)
  · rw [angular,measureReal_ennreal_smul_apply]
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _) (raw v)) ENNReal.toReal_nonneg

def rayPoint (p : Sphere × Ray) : Plane := (p.2:ℝ) • (p.1:Plane)
theorem rayPoint_meas : Measurable rayPoint := by unfold rayPoint;fun_prop
theorem rayPoint_norm (p : Sphere × Ray) : ‖rayPoint p‖ = (p.2:ℝ) := by
  simp [rayPoint,norm_smul,Real.norm_eq_abs,abs_of_pos p.2.2,unit]
def polarLaw (ρ : Measure Ray) : Measure Plane := (angular.prod ρ).map rayPoint
instance (ρ : Measure Ray) [IsProbabilityMeasure ρ] : IsProbabilityMeasure (polarLaw ρ) := (Measure.isProbabilityMeasure_map_iff rayPoint_meas.aemeasurable).mpr inferInstance

end Shell
end WetHull
end

section
namespace WetHull.Shell
open Set MeasureTheory Metric Filter
open scoped InnerProductSpace ENNReal Topology Pointwise
def half (x u : Plane) := {z | 0≤⟪u,z-x⟫_ℝ}
theorem half_meas (x u : Plane) : MeasurableSet (half x u) := measurableSet_le measurable_const (by fun_prop)
def direction (x : Plane) (ne : x≠0) : Sphere :=
  ⟨‖x‖⁻¹ • x,by simp [norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _), (norm_ne_zero_iff.mpr ne)]⟩
theorem self_direction (x : Plane) (ne : x≠0) : ‖x‖ • (direction x ne:Plane)=x := by
  simp [direction,smul_smul,norm_ne_zero_iff.mpr ne]
theorem inner_dist (v w : Sphere) : (dist v w)^2 = 2-2*⟪(v:Plane),(w:Plane)⟫_ℝ := by
  change (dist (v:Plane) (w:Plane))^2=_
  rw [dist_eq_norm,norm_sub_sq_real,unit,unit];ring
theorem cap'_ge (ρ : Measure Ray) [IsProbabilityMeasure ρ] {A : Set Plane} (mA : MeasurableSet A)
    {U : Set Sphere} (mU : MeasurableSet U) (h : ∀ᵐ p ∂angular.prod ρ,p.1∈U → rayPoint p∈A) :
    angular.real U ≤ (polarLaw ρ).real A := by
  rw [polarLaw,map_measureReal_apply rayPoint_meas mA]
  calc
    _ = (angular.prod ρ).real (Prod.fst ⁻¹' U) := by rw [←map_measureReal_apply measurable_fst mU,Measure.map_fst_prod];simp
    _ ≤ _ := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

theorem inner_halfspace : ∃ b>0,∀ (ρ : Measure Ray) [IsProbabilityMeasure ρ] (A : ℝ),
    (∀ᵐ (r : Ray) ∂ρ,2*A≤(r:ℝ)) → ∀ x u : Plane,‖x‖≤A → b≤(polarLaw ρ).real (half x u) := by
  obtain ⟨b,bp,bd⟩ := big_balls
  refine ⟨b,bp,fun ρ _ A hm x u hx => ?_⟩
  by_cases ne : u=0
  · subst u
    have h : b≤1 := (bd (direction (EuclideanSpace.single 0 1) (by simp))).trans measureReal_le_one
    simpa [half] using h
  let v := direction u ne
  refine (bd v).trans (cap'_ge ρ (half_meas _ _) measurableSet_ball ?_)
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ:=angular)).ae hm] with p hr
  intro close
  have lt : dist v p.1<1 := by simpa [Metric.mem_ball,dist_comm] using close
  have dotgt : 1/2<⟪(v:Plane),(p.1:Plane)⟫_ℝ := by nlinarith [inner_dist v p.1,dist_nonneg (x:=v) (y:=p.1)]
  have test := real_inner_le_norm (v:Plane) x
  rw [unit,one_mul] at test
  change 0≤⟪u,(p.2:ℝ) • (p.1:Plane)-x⟫_ℝ
  rw [←self_direction u ne,real_inner_smul_left,inner_sub_right,real_inner_smul_right]
  exact mul_nonneg (norm_nonneg _) (by nlinarith [mul_pos (show (0:ℝ)<p.2 from p.2.2) (sub_pos.mpr dotgt)])
end WetHull.Shell
end

section
namespace WetHull.Shell
open Set MeasureTheory Metric Filter Finset
open scoped ENNReal Topology InnerProductSpace
theorem miss_lower_half {μ : Measure Plane} [IsProbabilityMeasure μ] (x : Plane) (n : ℕ) :
    (1-μ.real (half x x))^n ≤ missChance μ n x := by
  let A := (half x x)ᶜ
  have sub : Set.univ.pi (fun _ : Fin n => A) ⊆ {P | x∉hull P} := by
    intro P hP hx
    have hconv : Convex ℝ {z : Plane | ⟪x,z⟫_ℝ<⟪x,x⟫_ℝ} := convex_halfSpace_lt (innerSL ℝ x).toLinearMap.isLinear _
    have sub' : range P ⊆ {z : Plane | ⟪x,z⟫_ℝ<⟪x,x⟫_ℝ} := by
      rintro _ ⟨i,rfl⟩
      have q := hP i (Set.mem_univ i)
      change ¬0≤⟪x,P i-x⟫_ℝ at q;rw [inner_sub_right] at q
      change ⟪x,P i⟫_ℝ<⟪x,x⟫_ℝ
      linarith
    exact lt_irrefl ⟪x,x⟫_ℝ ((convexHull_min sub' hconv) hx)
  refine Eq.trans_le ?_ (measureReal_mono (μ:=iid μ n) sub)
  rw [←probReal_compl_eq_one_sub (half_meas _ _)]
  change (μ A).toReal^n = ((Measure.pi (fun _ : Fin n => μ)) _).toReal
  rw [Measure.pi_pi];simp


end WetHull.Shell
end

section
namespace WetHull.TwoCircles
open Set MeasureTheory Metric Filter
open scoped InnerProductSpace ENNReal Topology
open Shell (Plane Sphere Ray angular half)
abbrev Portion := Set.Ioo (0:ℝ) 1
theorem numeral_two : Nat.AtLeastTwo (1+1) := inferInstance
attribute [local instance 2000] numeral_two
def outer : Ray := ⟨1,one_pos⟩
def inner : Ray := ⟨1/2,by norm_num⟩
/-- The pushforward of the normalized Euclidean surface measure on the unit
circle by scaling to radius r. -/
def circle (r : Ray) : Measure Plane := angular.map (fun v : Sphere => (r:ℝ) • (v:Plane))
theorem circle_eq (r : Ray) : circle r=Shell.polarLaw (Measure.dirac r) := by
  have h : Measurable (fun x : Sphere => (x,r)) := measurable_id.prodMk measurable_const
  rw [Shell.polarLaw,Measure.prod_dirac,Measure.map_map Shell.rayPoint_meas h]
  rfl
instance (r : Ray) : IsProbabilityMeasure (circle r) := by rw [circle_eq];infer_instance
instance (r : Ray) : NullSingletonClass (circle r) where
  measure_singleton x := by
    rw [circle,Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
    apply Set.Subsingleton.measure_zero _ angular
    intro v hv w hw
    change (r:ℝ) • (v:Plane)=x at hv
    change (r:ℝ) • (w:Plane)=x at hw
    exact Subtype.ext ((smul_right_injective _ r.2.ne') (hv.trans hw.symm))
theorem support (r : Ray) : ∀ᵐ x ∂circle r,‖x‖=(r:ℝ) := by
  rw [circle,ae_map_iff (by fun_prop) (measurableSet_eq_fun continuous_norm.measurable measurable_const)]
  exact ae_of_all _ fun v => by simp [norm_smul,Real.norm_eq_abs,abs_of_pos r.2,Shell.unit]

def law (p : Portion) := (circle outer).withDensity (fun _ => ENNReal.ofReal (p:ℝ)) +
  (circle inner).withDensity (fun _ => ENNReal.ofReal (1-(p:ℝ)))
theorem law_weights (p : Portion) : law p=ENNReal.ofReal (p:ℝ) • circle outer + ENNReal.ofReal (1-(p:ℝ)) • circle inner := by
  rw [law,withDensity_const,withDensity_const]
theorem real_apply (p : Portion) (A : Set Plane) :
    (law p).real A=(p:ℝ)*(circle outer).real A+(1-(p:ℝ))*(circle inner).real A := by
  have fin (a : ℝ) (r : Ray) : (ENNReal.ofReal a • circle r) A≠⊤ := by
    rw [Measure.smul_apply,smul_eq_mul];exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [law_weights,measureReal_add_apply (fin _ _) (fin _ _),measureReal_ennreal_smul_apply,measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal p.2.1.le,ENNReal.toReal_ofReal (sub_nonneg.mpr p.2.2.le)]
instance (p : Portion) : IsProbabilityMeasure (law p) where
  measure_univ := by
    simp only [law_weights,Measure.add_apply,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
    rw [←ENNReal.ofReal_add p.2.1.le (sub_nonneg.mpr p.2.2.le)];simp
theorem law_ge (p : Portion) (A : Set Plane) : (p:ℝ)*(circle outer).real A ≤ (law p).real A := by
  rw [real_apply];exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr p.2.2.le) measureReal_nonneg)

theorem tangent_mass (p : Portion) {x : Plane} (hx : ‖x‖=1) : (law p).real (half x x)=0 := by
  have null (r : Ray) (hr : (r:ℝ)≤1) : (circle r).real (half x x)=0 := by
    have no : ∀ᵐ z ∂circle r,z∉half x x := by
      filter_upwards [support r,(circle r).ae_ne x] with z hz ne
      intro hit
      change 0≤⟪x,z-x⟫_ℝ at hit
      rw [inner_sub_right,real_inner_self_eq_norm_sq,hx] at hit
      have dist := norm_sub_sq_real x z
      rw [hx] at dist
      have bound : ‖z‖^2≤1 := by nlinarith [mul_nonneg (sub_nonneg.mpr (hz.trans_le hr)) (by linarith [norm_nonneg z] : 0≤1+‖z‖)]
      exact ne (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x-z)]))).symm
    have z : (circle r) (half x x)=0 := by simpa using ae_iff.mp no
    simp [measureReal_def,z]
  rw [real_apply,null outer (by rfl),null inner (by norm_num [inner])];ring
theorem depth_zero (p : Portion) {x : Plane} (hx : ‖x‖=1) : depth (law p) x=0 := by
  apply le_antisymm
  · exact (ciInf_le ⟨0,Set.forall_mem_range.mpr fun _ => measureReal_nonneg⟩ x).trans_eq (tangent_mass p hx)
  · exact le_ciInf (fun _ => measureReal_nonneg)

theorem inner_caps : ∃ b>0,∀ x u : Plane,‖x‖≤1/2 → b≤(circle outer).real (half x u) := by
  obtain ⟨b,pos,c⟩ := Shell.inner_halfspace
  refine ⟨b,pos,fun x u hx => ?_⟩
  rw [circle_eq]
  exact c (Measure.dirac outer) (1/2) (by simp [outer]) x u hx

theorem core {b : ℝ} (cap : ∀ x u : Plane,‖x‖≤1/2 → b≤(circle outer).real (half x u))
    (p : Portion) (x : Plane) (hx : ‖x‖=1/2) : (p:ℝ)*b≤depth (law p) x := by
  apply le_ciInf
  intro u
  exact (mul_le_mul_of_nonneg_left (cap x u hx.le) p.2.1.le).trans (law_ge p _)
theorem cmp_false {μ : Measure Plane} {S : Set Plane} (h : ∀ᵐ x ∂μ,x∉S) : μ.real S=0 := by
  have eq : μ S=0 := by simpa using ae_iff.mp h
  simp [measureReal_def,eq]
theorem cmp_true {μ : Measure Plane} [IsProbabilityMeasure μ] {S : Set Plane} (h : ∀ᵐ x ∂μ,x∈S) : μ.real S=1 := by
  have eq : S=ᵐ[μ] univ := by filter_upwards [h] with x hx;exact propext ⟨fun _=>mem_univ x,fun _=>hx⟩
  exact (measureReal_congr eq).trans probReal_univ
theorem wet_exact (p : Portion) {b : ℝ} (cap : ∀ x u : Plane,‖x‖≤1/2 → b≤(circle outer).real (half x u))
    {t : ℝ} (ht : 0≤t) (small : t<(p:ℝ)*b) : wetMass (law p) t=(p:ℝ) := by
  rw [wetMass,real_apply,cmp_true,cmp_false,mul_one,mul_zero,add_zero]
  · filter_upwards [support inner] with x hx
    exact not_le_of_gt (small.trans_le (core cap p x hx))
  · filter_upwards [support outer] with x hx
    exact (depth_zero p hx).trans_le ht

/-- Every inner-circle query has positive finite-sample miss probability. The
opposite halfspace is disjoint from its outward halfspace and carries positive
outer-circle mass. -/
theorem inner_miss (p : Portion) {b : ℝ} (bp : 0<b)
    (cap : ∀ x u : Plane,‖x‖≤1/2 → b≤(circle outer).real (half x u))
    (n : ℕ) {x : Plane} (hx : ‖x‖=1/2) : ((p:ℝ)*b)^n ≤ missChance (law p) n x := by
  have sub : half (-x) (-x) ⊆ (half x x)ᶜ := by
    intro z hz h
    change 0≤⟪-x,z-(-x)⟫_ℝ at hz
    change 0≤⟪x,z-x⟫_ℝ at h
    rw [sub_neg_eq_add,inner_neg_left,inner_add_right,real_inner_self_eq_norm_sq,hx] at hz
    rw [inner_sub_right,real_inner_self_eq_norm_sq,hx] at h;linarith
  have c := (mul_le_mul_of_nonneg_left (cap (-x) (-x) (by simpa [hx])) p.2.1.le).trans (law_ge p _)
  have bound := c.trans (measureReal_mono (μ:=law p) sub)
  rw [probReal_compl_eq_one_sub (Shell.half_meas _ _)] at bound
  exact (pow_le_pow_left₀ (mul_pos p.2.1 bp).le bound n).trans (Shell.miss_lower_half x n)
theorem outer_miss (p : Portion) (n : ℕ) {x : Plane} (hx : ‖x‖=1) : missChance (law p) n x=1 := by
  have le := Shell.miss_lower_half (μ:=law p) x n
  rw [tangent_mass p hx,sub_zero,one_pow] at le
  exact le_antisymm measureReal_le_one le

theorem missing_strict (p : Portion) (n : ℕ) : (p:ℝ)< missingMass (law p) n := by
  cases n with
  | zero =>
    have empty (P : Fin 0 → Plane) : hull P=∅ := by simp [hull]
    simpa [missingMass,missChance,empty] using p.2.2
  | succ n =>
    let m := n+1
    have : NeZero m := ⟨Nat.succ_ne_zero _⟩
    obtain ⟨b,bp,cap⟩ := inner_caps
    let g := missChance (law p) m
    have gm : Measurable g := (measurable_measure_prodMk_left (joint_missing_meas (d:=2) (n:=m)) (ν:=iid (law p) m)).ennreal_toReal
    have gi (r : Ray) : Integrable g (circle r) := Integrable.of_bound gm.aestronglyMeasurable 1
      (ae_of_all _ (fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤g x from measureReal_nonneg)];exact measureReal_le_one))
    have one : (∫ x,g x ∂circle outer)=1 := by
      rw [show (1:ℝ)=(∫ _ : Plane,(1:ℝ) ∂circle outer) by simp]
      exact integral_congr_ae ((support outer).mono fun _ h => outer_miss p m h)
    have innerBound : ((p:ℝ)*b)^m≤∫ x,g x ∂circle inner := by
      rw [show ((p:ℝ)*b)^m=(∫ _ : Plane,((p:ℝ)*b)^m ∂circle inner) by simp]
      exact integral_mono_ae (integrable_const _) (gi inner) ((support inner).mono fun _ hx => inner_miss p bp cap m hx)
    change (p:ℝ)<∫ x,g x ∂law p
    rw [law_weights,integral_add_measure ((gi outer).smul_measure ENNReal.ofReal_ne_top) ((gi inner).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure,integral_smul_measure,ENNReal.toReal_ofReal p.2.1.le,ENNReal.toReal_ofReal (sub_nonneg.mpr p.2.2.le),one,smul_eq_mul,smul_eq_mul,mul_one]
    exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr p.2.2) ((pow_pos (mul_pos p.2.1 bp) m).trans_le innerBound))

/-- For the uniform mixture on the two circles and any positive coefficient in
the wet-part argument, the literal coefficient-one inequality eventually fails. -/
theorem literal_eventually_fails (p : Portion) (c : ℝ) (hc : 0<c) :
    (∀ n : ℕ,(p:ℝ)<missingMass (law p) n) ∧
    ∀ᶠ n : ℕ in atTop,wetMass (law p) (c/n)=(p:ℝ) ∧
      wetMass (law p) (c/n)<∫ P,(law p).real (hull P)ᶜ ∂iid (law p) n := by
  obtain ⟨b,bp,cap⟩ := inner_caps
  obtain ⟨N,bound⟩ := exists_nat_gt (c/((p:ℝ)*b))
  refine ⟨missing_strict p,eventually_atTop.mpr ⟨N,fun n hn => ?_⟩⟩
  have h : c/((p:ℝ)*b)<n := bound.trans_le (by exact_mod_cast hn)
  have pb := mul_pos p.2.1 bp
  have np : (0:ℝ)<n := (div_pos hc pb).trans h
  have : NeZero n := ⟨(Nat.cast_pos.mp np).ne'⟩
  have we := wet_exact p cap (div_nonneg hc.le np.le) ((div_lt_iff₀ np).mpr (by linarith [(div_lt_iff₀ pb).mp h]))
  exact ⟨we,we.trans_lt ((missing_strict p n).trans_eq (missing_expectation (law p)))⟩
end WetHull.TwoCircles
end

section
namespace WetHull.TwoCircles
open MeasureTheory Set
open scoped Pointwise ENNReal
open Shell (Plane Sphere Ray angular surface)
def rotate (U : Plane ≃ₗᵢ[ℝ] Plane) (v : Sphere) : Sphere :=
  ⟨U v,by simpa using Shell.unit v⟩
theorem rotate_meas (U : Plane ≃ₗᵢ[ℝ] Plane) : Measurable (rotate U) := by unfold rotate;fun_prop
def cone (A : Set Sphere) : Set Plane := Ioo (0:ℝ) 1 • ((↑) '' A : Set Plane)
theorem rotated_cone (U : Plane ≃ₗᵢ[ℝ] Plane) (A : Set Sphere) :
    cone ((rotate U) ⁻¹' A)=U ⁻¹' cone A := by
  ext x
  constructor
  · rintro ⟨r,hr,_,⟨v,hv,rfl⟩,rfl⟩
    change U (r • (v:Plane))∈cone A
    rw [map_smul]
    exact ⟨r,hr,_,⟨rotate U v,hv,rfl⟩,rfl⟩
  · rintro ⟨r,hr,_,⟨v,hv,rfl⟩,eq⟩
    let w := rotate U.symm v
    have h : rotate U w=v := Subtype.ext (U.apply_symm_apply v)
    refine ⟨r,hr,_,⟨w,by simpa [h] using hv,rfl⟩,?_⟩
    apply U.injective;rw [map_smul]
    exact (show U (w:Plane)=(v:Plane) from U.apply_symm_apply v) ▸ eq
theorem angular_invariant (U : Plane ≃ₗᵢ[ℝ] Plane) : Measure.map (rotate U) angular=angular := by
  ext A ha
  rw [Measure.map_apply (rotate_meas U) ha,Shell.angular,Measure.smul_apply,Measure.smul_apply]
  congr 1
  rw [Shell.surface,Measure.toSphere_apply' _ ((rotate_meas U) ha),Measure.toSphere_apply' _ ha]
  congr 1
  change volume (cone ((rotate U) ⁻¹' A))=volume (cone A)
  rw [rotated_cone]
  exact U.measurePreserving.measure_preimage_emb U.toHomeomorph.measurableEmbedding (cone A)
theorem uniform_circle (r : Ray) (U : Plane ≃ₗᵢ[ℝ] Plane) : (circle r).map U=circle r := by
  let F := fun v : Sphere => (r:ℝ) • (v:Plane)
  have meas : Measurable F := by unfold F;fun_prop
  change (angular.map F).map U=angular.map F
  calc
    _ = angular.map (U ∘ F) := Measure.map_map U.continuous.measurable meas
    _ = angular.map (F ∘ rotate U) := by congr 1;funext v;exact U.map_smul _ _
    _ = (angular.map (rotate U)).map F := (Measure.map_map meas (rotate_meas U)).symm
    _ = _ := by rw [angular_invariant]
end WetHull.TwoCircles
end

section
namespace WetHull.TwoCircles
open Set MeasureTheory
open scoped ComplexConjugate InnerProductSpace
open Shell (Plane Sphere half)
def iso : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
def thirdZ : ℂ := ⟨-1/2,Real.sqrt 3/2⟩
def third : Circle := ⟨thirdZ,by
  change thirdZ∈Metric.sphere 0 1
  rw [Metric.mem_sphere,dist_zero_right]
  have sq : ‖thirdZ‖^2=1 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    dsimp [thirdZ];nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  nlinarith [norm_nonneg thirdZ]⟩
def R (c : Circle) := (iso.trans (rotation c)).trans iso.symm
theorem first_or_third (z : ℂ) (one : ‖z‖=1) :
    (1:ℝ)/2≤z.re ∨ 1/2≤((third:ℂ)*z).re ∨ 1/2≤((third⁻¹:Circle)*z:ℂ).re := by
  have nc := Complex.sq_norm z
  rw [one,Complex.normSq_apply] at nc
  change _ ∨ _≤(thirdZ*z).re ∨ _≤((↑(third⁻¹:Circle):ℂ)*z).re
  rw [Circle.coe_inv_eq_conj,Complex.mul_re,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  change 1/2≤z.re ∨ 1/2≤(-1/2)*z.re-(Real.sqrt 3/2)*z.im ∨ 1/2≤(-1/2)*z.re-(-(Real.sqrt 3/2))*z.im
  by_contra! no
  obtain ⟨a,b,c⟩ := no
  have L : 0<1+z.re-Real.sqrt 3*z.im := by linarith
  have H : 0<1+z.re+Real.sqrt 3*z.im := by linarith
  have eq : (1+z.re-Real.sqrt 3*z.im)*(1+z.re+Real.sqrt 3*z.im)=(1+z.re)*(4*z.re-2) := by
    nlinarith [show (Real.sqrt 3*z.im)^2=3*z.im^2 by rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]]
  have v := mul_pos L H
  rw [eq] at v
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by linarith : 0≤1+z.re) (by linarith : 4*z.re-2≤0))) v

theorem angle_rot (v z : Plane) (c : Circle) : ⟪v,R c z⟫_ℝ=((c:ℂ)*(iso z*conj (iso v))).re := by
  rw [←iso.inner_map_map v (R c z)]
  have e : iso (R c z)=(c:ℂ)*iso z := by simp [R]
  rw [e]
  change (((c:ℂ)*iso z)*conj (iso v)).re=_
  rw [mul_assoc]
theorem three_cover {x u z : Plane} (ux : ‖x‖≤1/2) (hz : ‖z‖=1) :
    z∈half x u ∨ R third z∈half x u ∨ R third⁻¹ z∈half x u := by
  by_cases ne : u=0
  · subst u;simp [half]
  let v := Shell.direction u ne
  let w := iso z*conj (iso (v:Plane))
  have wh : ‖w‖=1 := by simp [w,norm_mul,hz,Shell.unit]
  have base (y : Plane) (h : 1/2≤⟪(v:Plane),y⟫_ℝ) : y∈half x u := by
    have t := real_inner_le_norm (v:Plane) x
    rw [Shell.unit,one_mul] at t
    change 0≤⟪u,y-x⟫_ℝ
    rw [←Shell.self_direction u ne,real_inner_smul_left,inner_sub_right]
    exact mul_nonneg (norm_nonneg u) (by linarith)
  rcases first_or_third w wh with h|h|h
  · left;apply base
    rw [←iso.inner_map_map (v:Plane) z]
    exact h
  · right;left;apply base;rw [angle_rot];exact h
  · right;right;apply base;rw [angle_rot];exact h
theorem one_third_cap (x u : Plane) (hx : ‖x‖≤1/2) : 1/3≤(circle outer).real (half x u) := by
  let A := half x u
  let ν := circle outer
  have inv (c : Circle) : ν.real (R c ⁻¹' A)=ν.real A := by
    rw [←map_measureReal_apply (R c).continuous.measurable (Shell.half_meas _ _),uniform_circle]
  have cov : ∀ᵐ z ∂ν,z∈(A∪(R third ⁻¹' A))∪(R third⁻¹ ⁻¹' A) := by
    filter_upwards [support outer] with z hz
    rcases three_cover hx hz with h|h|h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have u₁ := measureReal_union_le (μ:=ν) (A∪(R third ⁻¹' A)) (R third⁻¹ ⁻¹' A)
  have u₂ := measureReal_union_le (μ:=ν) A (R third ⁻¹' A)
  rw [cmp_true cov,inv] at u₁
  rw [inv] at u₂
  change 1/3≤ν.real A
  linarith

/-- The manuscript's explicit depth cutoff is one third of the outer weight. -/
theorem wet_below_third (p : Portion) {t : ℝ} (nonneg : 0≤t) (ht : t<(p:ℝ)/3) :
    wetMass (law p) t=(p:ℝ) :=
  wet_exact p one_third_cap nonneg (by linarith)
end WetHull.TwoCircles
end

section
namespace WetHull.TwoCircles
/-- The wet-part mass stays equal to the outer-circle mass on a nontrivial
interval of nonnegative depth thresholds. -/
theorem wet_plateau (p : Portion) : ∃ t₀>0,∀ t : ℝ,0≤t → t<t₀ → wetMass (law p) t=(p:ℝ) := by
  obtain ⟨b,bp,hb⟩ := inner_caps
  exact ⟨(p:ℝ)*b,mul_pos p.2.1 bp,fun _ t ht => wet_exact p hb t ht⟩
end WetHull.TwoCircles
end
