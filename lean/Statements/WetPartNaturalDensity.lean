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
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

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

/-- Small caps have uniformly small angular probability in every direction. -/
theorem small_balls {ε : ℝ} (pos : 0<ε) : ∃ δ>0,∀ v : Sphere,angular.real (ball v δ)<ε := by
  have openCover (v : Sphere) : ∃ U : Set Sphere,v∈U ∧ IsOpen U ∧ angular U<ENNReal.ofReal ε := by
    obtain ⟨U,incl,op,lt⟩ := (isCompact_singleton (x:=v)).exists_isOpen_lt_of_lt (μ:=angular)
      (ENNReal.ofReal ε) (by simpa using (ENNReal.ofReal_pos.mpr pos))
    exact ⟨U,incl (mem_singleton v),op,lt⟩
  choose U contains op bounds using openCover
  obtain ⟨δ,posδ,hδ⟩ := lebesgue_number_lemma_of_metric (isCompact_univ (X:=Sphere)) op
    (show univ ⊆ ⋃ i,U i from fun x _ => mem_iUnion.mpr ⟨x,contains x⟩)
  refine ⟨δ,posδ,fun v => ?_⟩
  obtain ⟨z,hz⟩ := hδ v (mem_univ v)
  have lt := (measure_mono hz).trans_lt (bounds z)
  exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr lt |>.trans_eq (ENNReal.toReal_ofReal pos.le)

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
theorem rayPoint_mp : MeasurePreserving rayPoint (surface.prod (Measure.volumeIoiPow 1)) volume := by
  have hp := MeasurePreserving.symm (homeomorphUnitSphereProd Plane).toMeasurableEquiv (Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure Plane))
  have hq := measurePreserving_subtype_coe (μa:= (volume:Measure Plane)) (measurableSet_singleton (0:Plane)).compl
  rw [restrict_compl_singleton] at hq
  unfold rayPoint surface
  simpa [Function.comp_def,homeomorphUnitSphereProd_symm_apply_coe] using hq.comp hp

abbrev radialBase : Measure Ray := Measure.volumeIoiPow 1
theorem polar_density {f : ℝ→ℝ} (hm : Measurable f) :
    polarLaw (radialBase.withDensity (fun r : Ray => ENNReal.ofReal (f r))) =
      volume.withDensity (fun x : Plane => (surface univ)⁻¹ * ENNReal.ofReal (f ‖x‖)) := by
  have hf : Measurable (fun r : Ray => ENNReal.ofReal (f r)) := (hm.comp measurable_subtype_coe).ennreal_ofReal
  have hg : Measurable (fun x : Plane => ENNReal.ofReal (f ‖x‖)) := (hm.comp continuous_norm.measurable).ennreal_ofReal
  ext A ha
  rw [polarLaw,Measure.map_apply rayPoint_meas ha,angular,Measure.prod_smul_left,Measure.smul_apply,smul_eq_mul,
    MeasureTheory.prod_withDensity_right hf,withDensity_apply _ (rayPoint_meas ha),withDensity_apply _ ha,
    lintegral_const_mul _ hg]
  congr 1
  simpa only [rayPoint_norm,Function.comp_apply] using
    (rayPoint_mp.setLIntegral_comp_preimage ha hg)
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
theorem cap'_le (ρ : Measure Ray) [IsProbabilityMeasure ρ] {A : Set Plane} (mA : MeasurableSet A)
    {U : Set Sphere} (mU : MeasurableSet U) (h : ∀ᵐ p ∂angular.prod ρ, rayPoint p∈A → p.1∈U) :
    (polarLaw ρ).real A≤angular.real U := by
  rw [polarLaw,map_measureReal_apply rayPoint_meas mA]
  calc
    _ ≤ (angular.prod ρ).real (Prod.fst ⁻¹' U) := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)
    _ = _ := by rw [←map_measureReal_apply measurable_fst mU,Measure.map_fst_prod];simp
theorem cap'_ge (ρ : Measure Ray) [IsProbabilityMeasure ρ] {A : Set Plane} (mA : MeasurableSet A)
    {U : Set Sphere} (mU : MeasurableSet U) (h : ∀ᵐ p ∂angular.prod ρ,p.1∈U → rayPoint p∈A) :
    angular.real U ≤ (polarLaw ρ).real A := by
  rw [polarLaw,map_measureReal_apply rayPoint_meas mA]
  calc
    _ = (angular.prod ρ).real (Prod.fst ⁻¹' U) := by rw [←map_measureReal_apply measurable_fst mU,Measure.map_fst_prod];simp
    _ ≤ _ := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

theorem outer_halfspace {ε R : ℝ} (pos : 0<ε) (rpos : 0<R) : ∃ h>0,h≤1/10 ∧
    ∀ (ρ : Measure Ray) [IsProbabilityMeasure ρ],(∀ᵐ (r : Ray) ∂ρ,(r:ℝ)≤R+h) →
      ∀ x : Plane,R≤‖x‖ → (polarLaw ρ).real (half x x)≤ε := by
  obtain ⟨δ,dp,bd⟩ := small_balls pos
  let h := min (1/10) (R*δ^2/4)
  have hp : 0<h := lt_min (by norm_num) (by positivity)
  refine ⟨h,hp,min_le_left ..,fun ρ _ mass x hx => ?_⟩
  have nx : x≠0 := norm_pos_iff.mp (rpos.trans_le hx)
  let v := direction x nx
  have ev := (Measure.quasiMeasurePreserving_snd (μ:=angular)).ae mass
  refine (cap'_le ρ (half_meas _ _) measurableSet_ball ?_).trans (bd v).le
  filter_upwards [ev] with p hr
  intro z
  change 0≤⟪x,rayPoint p-x⟫_ℝ at z
  rw [inner_sub_right, real_inner_self_eq_norm_sq, ← self_direction x nx] at z
  change 0≤⟪‖x‖ • (v:Plane), (p.2:ℝ) • (p.1:Plane)⟫_ℝ-‖‖x‖ • (v:Plane)‖^2 at z
  simp only [real_inner_smul_left,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),unit,mul_one] at z
  have le : ‖x‖ ≤ (p.2:ℝ)*⟪(v:Plane),(p.1:Plane)⟫_ℝ := by nlinarith [norm_pos_iff.mpr nx]
  have il := real_inner_le_norm (v:Plane) (p.1:Plane)
  rw [unit,unit,one_mul] at il
  have ip : 0<⟪(v:Plane),(p.1:Plane)⟫_ℝ := pos_of_mul_pos_right ((rpos.trans_le hx).trans_le le) p.2.2.le
  have est := le.trans (mul_le_mul_of_nonneg_right hr ip.le)
  have hsmall : h≤R*δ^2/4 := min_le_right .. 
  have geom := inner_dist v p.1
  rw [Metric.mem_ball,dist_comm]
  by_contra! bad
  have ds := mul_self_le_mul_self dp.le bad
  nlinarith [mul_nonneg (sub_nonneg.mpr il) hp.le,
    mul_nonneg (sub_nonneg.mpr (show δ^2 ≤ (dist v p.1)^2 from by nlinarith)) rpos.le,
    mul_pos rpos (sq_pos_of_pos dp)]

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
open Set MeasureTheory Metric Filter
open scoped ENNReal Topology ContDiff
/-- Bounds for the squared radius of a compact smooth component. -/
structure Window where
  l : ℝ
  u : ℝ
  lu : l<u
  up : 0<u
namespace Window
variable (w : Window)
def mid := (w.l+w.u)/2
def bump : ContDiffBump w.mid := ⟨(w.u-w.l)/4,(w.u-w.l)/2,by linarith [w.lu],by linarith [w.lu]⟩
def f (r : ℝ) := w.bump (r^2)
@[local fun_prop] theorem meas_f : Measurable w.f := (w.bump.contDiff (n:=0)).continuous.measurable.comp (measurable_id.pow_const 2)
def F (x : Plane) := w.f ‖x‖
theorem pos_iff {r : ℝ} : 0<w.f r ↔ w.l<r^2 ∧ r^2<w.u := by
  constructor
  · intro h
    have mem : r^2∈Function.support (w.bump : ℝ→ℝ) := h.ne'
    rw [w.bump.support_eq] at mem
    change |r^2-w.mid|<(w.u-w.l)/2 at mem
    rw [abs_lt] at mem; unfold mid at *; constructor <;> linarith
  · intro ⟨lo,hi⟩
    apply w.bump.pos_of_mem_ball
    change |r^2-w.mid|<(w.u-w.l)/2
    rw [abs_lt];unfold mid;constructor <;> linarith
theorem nn (r : ℝ) : 0≤w.f r := w.bump.nonneg
theorem smooth : ContDiff ℝ ∞ w.F := w.bump.contDiff.comp (contDiff_norm_sq ℝ)
theorem plane_compact : HasCompactSupport w.F := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Plane) (w.u+1))
  intro x hx
  have h := (w.pos_iff.mp (lt_of_le_of_ne (w.nn _) (Ne.symm hx))).2
  simp only [mem_closedBall,dist_zero_right]
  nlinarith [sq_nonneg (‖x‖-1)]
theorem plane_positive : ∃ x : Plane,0<w.F x := by
  let t := (max w.l 0+w.u)/2
  have h₁ : max w.l 0<w.u := max_lt w.lu w.up
  have hp : 0<t := by dsimp [t]; linarith [le_max_right w.l (0:ℝ),w.up]
  refine ⟨EuclideanSpace.single 0 (Real.sqrt t),w.pos_iff.mpr ?_⟩
  simp only [PiLp.norm_single,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hp.le]
  dsimp [t]; constructor <;> linarith [le_max_left w.l (0:ℝ)]
theorem plane_integral_pos : 0<∫ x,w.F x := by
  obtain ⟨x,hx⟩ := w.plane_positive
  exact integral_pos_of_integrable_nonneg_nonzero w.smooth.continuous
    (w.smooth.continuous.integrable_of_hasCompactSupport w.plane_compact) (fun y => w.nn ‖y‖) hx.ne'

def mass := ∫ x,w.F x
def dens (x : Plane) := w.F x/w.mass
theorem dens_nn (x : Plane) : 0≤w.dens x := div_nonneg (w.nn _) w.plane_integral_pos.le
theorem dens_pos {x : Plane} (h : w.l<‖x‖^2 ∧ ‖x‖^2<w.u) : 0<w.dens x := div_pos (w.pos_iff.mpr h) w.plane_integral_pos
theorem dens_smooth : ContDiff ℝ ∞ w.dens := w.smooth.div_const _
def rayMeasure := radialBase.withDensity (fun r : Ray => ENNReal.ofReal ((surface.real univ)*w.f r/w.mass))

theorem law_eq : polarLaw w.rayMeasure=volume.withDensity (fun x : Plane => ENNReal.ofReal (w.dens x)) := by
  have hm : Measurable (fun r : ℝ => surface.real univ * w.f r / w.mass) := by fun_prop
  rw [rayMeasure,polar_density hm]
  congr 1;funext x
  have h (r : ℝ) : surface.real univ*w.f r/w.mass = surface.real univ * (w.f r/w.mass) := by ring
  rw [h,ENNReal.ofReal_mul measureReal_nonneg,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),
    ←mul_assoc,ENNReal.inv_mul_cancel surface_pos.ne' (measure_ne_top _ _),one_mul]
  rfl
instance : IsProbabilityMeasure (polarLaw w.rayMeasure) where
  measure_univ := by
    have hi : Integrable w.dens := (w.smooth.continuous.integrable_of_hasCompactSupport w.plane_compact).div_const w.mass
    rw [w.law_eq,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,←ofReal_integral_eq_lintegral_ofReal
      hi (ae_of_all _ w.dens_nn)]
    simp [dens,mass,integral_div,w.plane_integral_pos.ne']
instance : IsProbabilityMeasure w.rayMeasure where
  measure_univ := by
    have temp : SFinite w.rayMeasure := inferInstanceAs (SFinite (radialBase.withDensity _))
    have ht := measure_univ (μ:=polarLaw w.rayMeasure)
    rw [polarLaw,Measure.map_apply_of_aemeasurable rayPoint_meas.aemeasurable MeasurableSet.univ,preimage_univ,←Set.univ_prod_univ,Measure.prod_prod,measure_univ,one_mul] at ht
    exact ht
theorem ray_support : ∀ᵐ (r : Ray) ∂w.rayMeasure,w.l<(r:ℝ)^2 ∧ (r:ℝ)^2<w.u := by
  have hm : Measurable (fun r : Ray => ENNReal.ofReal (surface.real univ*w.f r/w.mass)) := by fun_prop
  apply (ae_withDensity_iff hm).2
  apply ae_of_all;intro r h
  apply w.pos_iff.mp
  by_contra! no
  exact h (by simp [le_antisymm no (w.nn _)])
end Window
end WetHull.Shell
end

section
namespace WetHull.Shell
open Filter Finset Real
open scoped Topology
def radius (k : ℕ) : ℝ := 4^(k+1)
def weight (k : ℕ) : ℝ := 1/(k+1).factorial
theorem radius_four (k : ℕ) : 4≤radius k := by
  unfold radius; rw [pow_succ]; nlinarith [one_le_pow₀ (by norm_num : (1:ℝ)≤4) (n:=k)]
theorem radius_next (k : ℕ) : radius (k+1)=4*radius k := by unfold radius;rw [pow_succ];ring
theorem radius_mono : Monotone radius := monotone_nat_of_le_succ fun k => by rw [radius_next];linarith [radius_four k]
theorem radius_cofinal (k : ℕ) : (k:ℝ)<radius k := by
  induction k with
  | zero => norm_num [radius]
  | succ k ih => rw [radius_next,Nat.cast_succ]; linarith [radius_four k]
theorem weight_pos (k : ℕ) : 0<weight k := by unfold weight; positivity
theorem weight_ratio (k : ℕ) : (k+2:ℝ)*weight (k+1)=weight k := by
  unfold weight;rw [Nat.factorial_succ (k+1),Nat.cast_mul,Nat.cast_add,Nat.cast_one];field_simp;push_cast;ring
theorem weight_halving (k : ℕ) : weight (k+1)≤(1/2)*weight k := by
  nlinarith [weight_ratio k,mul_nonneg (Nat.cast_nonneg k : 0≤(k:ℝ)) (weight_pos (k+1)).le]
theorem weight_geometric (k n : ℕ) : weight (n+k)≤weight k*(1/2)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add,pow_succ]
    exact (weight_halving _).trans (by linarith)
theorem weight_summable : Summable weight := by
  apply Summable.of_nonneg_of_le (fun n => (weight_pos n).le) (fun n => by simpa only [Nat.add_zero] using weight_geometric 0 n)
  exact (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).mul_left _
theorem weight_tail (k : ℕ) : (∑' n : ℕ,weight (n+k))≤2*weight k := by
  have b := Summable.tsum_le_tsum (fun n => weight_geometric k n) ((summable_nat_add_iff k).mpr weight_summable)
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).mul_left (weight k))
  rw [tsum_mul_left,tsum_geometric_of_abs_lt_one (by norm_num : |(1:ℝ)/2|<1)] at b
  convert b using 1 <;> ring
theorem moment_summable (m : ℕ) : Summable (fun k => weight k*(3*radius k)^m) := by
  have base := (Real.summable_pow_div_factorial ((4:ℝ)^m)).mul_left ((12:ℝ)^m)
  apply Summable.of_nonneg_of_le (fun k => by positivity [weight_pos k,(radius_four k)]) (fun k => ?_) base
  have p : 0<(k.factorial:ℝ) := by positivity
  have q : (k.factorial:ℝ)≤((k+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_le (Nat.le_succ k)
  have eq : (3*radius k)^m=12^m*(4^m)^k := by
    rw [radius,pow_succ,show (3:ℝ)*(4^k*4)=12*4^k by ring,mul_pow,←pow_mul,←pow_mul,Nat.mul_comm k m]
  rw [eq,weight]
  rw [←mul_div_assoc,one_div,←div_eq_inv_mul]
  exact div_le_div_of_nonneg_left (by positivity) p q

theorem survival_exp {a : ℝ} (ha : 0≤a) (small : a≤1/2) (n : ℕ) :
    Real.exp (-2*a*n) ≤ (1-a)^n := by
  have p : 0<1-a := by linarith
  have h := Real.one_sub_inv_le_log_of_pos p
  have inv : (1-a)⁻¹≤1+2*a := by
    rw [inv_le_iff_one_le_mul₀ p]; nlinarith [mul_nonneg ha (sub_nonneg.mpr small)]
  have l : -2*a≤Real.log (1-a) := by linarith
  rw [←Real.exp_log (pow_pos p n),Real.log_pow]
  exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (Nat.cast_nonneg n : 0≤(n:ℝ)) (sub_nonneg.mpr l)])
end WetHull.Shell
end

section
namespace WetHull.Shell
open Set MeasureTheory Metric Filter
open scoped ENNReal Topology ContDiff InnerProductSpace
def thicknessExists (k : ℕ) := outer_halfspace (div_pos (weight_pos (k+1)) (weight_pos k)) (lt_of_lt_of_le (by norm_num) (radius_four k))
def h (k : ℕ) := (thicknessExists k).choose
theorem hpos (k : ℕ) : 0<h k := (thicknessExists k).choose_spec.1
theorem htiny (k : ℕ) : h k≤1/10 := (thicknessExists k).choose_spec.2.1
def mainWindow (k : ℕ) : Window where
  l := radius k^2
  u := (radius k+h k)^2
  lu := by nlinarith [hpos k,radius_four k,mul_pos (hpos k) (by linarith [radius_four k] : 0<radius k)]
  up := sq_pos_of_pos (by linarith [hpos k,radius_four k])
def bridgeWindow (k : ℕ) : Window where
  l := if k=0 then -1 else (radius k/2)^2
  u := (3*radius k)^2
  lu := by split <;> nlinarith [sq_nonneg (radius k),radius_four k]
  up := sq_pos_of_pos (by linarith [radius_four k])
def mainLaw (k : ℕ) := polarLaw (mainWindow k).rayMeasure
def bridgeLaw (k : ℕ) := polarLaw (bridgeWindow k).rayMeasure
instance (k : ℕ) : IsProbabilityMeasure (mainLaw k) := inferInstanceAs (IsProbabilityMeasure (polarLaw _))
instance (k : ℕ) : IsProbabilityMeasure (bridgeLaw k) := inferInstanceAs (IsProbabilityMeasure (polarLaw _))
theorem mainRay (k : ℕ) : ∀ᵐ (r : Ray) ∂(mainWindow k).rayMeasure,radius k≤r ∧ (r:ℝ)≤radius k+h k := by
  filter_upwards [(mainWindow k).ray_support] with r hr
  change radius k^2 < (r:ℝ)^2 ∧ (r:ℝ)^2<(radius k+h k)^2 at hr
  constructor
  · by_contra! bad;exact (not_lt_of_ge (pow_le_pow_left₀ r.2.le bad.le 2)) hr.1
  · by_contra! bad;exact (not_lt_of_ge (pow_le_pow_left₀ (by linarith [radius_four k,hpos k]) bad.le 2)) hr.2
theorem window_ae (w : Window) : ∀ᵐ x ∂polarLaw w.rayMeasure,w.l<‖x‖^2 ∧ ‖x‖^2<w.u := by
  have sqm : Measurable (fun x : Plane => ‖x‖^2) := continuous_norm.measurable.pow_const 2
  have measurable : MeasurableSet {x : Plane | w.l<‖x‖^2 ∧ ‖x‖^2<w.u} := (measurableSet_lt measurable_const sqm).inter (measurableSet_lt sqm measurable_const)
  rw [polarLaw,ae_map_iff rayPoint_meas.aemeasurable measurable]
  simpa only [rayPoint_norm] using (Measure.quasiMeasurePreserving_snd (μ:=angular)).ae w.ray_support
theorem main_ae (k : ℕ) : ∀ᵐ x ∂mainLaw k,radius k≤‖x‖ ∧ ‖x‖≤radius k+h k := by
  filter_upwards [window_ae (mainWindow k)] with x hx
  change radius k^2 < ‖x‖^2 ∧ ‖x‖^2<(radius k+h k)^2 at hx
  constructor <;> nlinarith [norm_nonneg x,radius_four k,hpos k]
theorem bridge_ae (k : ℕ) : ∀ᵐ x ∂bridgeLaw k,‖x‖≤3*radius k := by
  filter_upwards [window_ae (bridgeWindow k)] with x hx
  have hi : ‖x‖^2<(3*radius k)^2 := hx.2
  nlinarith [norm_nonneg x,radius_four k]
theorem main_cap (k : ℕ) {x : Plane} (hx : radius k≤‖x‖) :
    (mainLaw k).real (half x x) ≤ weight (k+1)/weight k :=
  (thicknessExists k).choose_spec.2.2 _ ((mainRay k).mono (fun _ h => h.2)) _ hx
theorem close_misses {x : Plane} {r : ℝ} {ν : Measure Plane} (hr : ∀ᵐ z ∂ν,‖z‖≤r) (hx : r<‖x‖) :
    ν.real (half x x)=0 := by
  have no : ∀ᵐ z ∂ν,z∉half x x := by
    filter_upwards [hr] with z hz
    intro hit
    change 0≤⟪x,z-x⟫_ℝ at hit
    rw [inner_sub_right,real_inner_self_eq_norm_sq] at hit
    have xpos : 0<‖x‖ := (norm_nonneg z).trans_lt (hz.trans_lt hx)
    nlinarith [real_inner_le_norm x z,mul_pos xpos (sub_pos.mpr (hz.trans_lt hx))]
  have zero : ν (half x x)=0 := by simpa using ae_iff.mp no
  simp [measureReal_def,zero]
theorem main_before {j k : ℕ} (lt : j<k) : radius j+h j<radius k := by
  have inc := radius_mono (show j+1≤k from lt)
  rw [radius_next] at inc; linarith [radius_four j,htiny j]
theorem bridge_before {j k : ℕ} (lt : j<k) : 3*radius j<radius k := by
  have inc := radius_mono (show j+1≤k from lt)
  rw [radius_next] at inc;linarith [radius_four j]
theorem bridge_covers (x : Plane) : ∃ k,0<(bridgeWindow k).dens x := by
  have ex : ∃ k : ℕ, ‖x‖<3*radius k := by
    obtain ⟨k,hk⟩ := exists_nat_gt ‖x‖
    exact ⟨k,by linarith [radius_cofinal k,radius_four k]⟩
  let k := Nat.find ex
  have upper : ‖x‖<3*radius k := Nat.find_spec ex
  refine ⟨k,(bridgeWindow k).dens_pos ⟨?_,by dsimp [bridgeWindow];nlinarith [norm_nonneg x,radius_four k]⟩⟩
  cases e : k with
  | zero => simp [bridgeWindow];linarith [sq_nonneg ‖x‖]
  | succ j =>
    have below : 3*radius j ≤ ‖x‖ := le_of_not_gt (Nat.find_min ex (by omega : j<k))
    simp only [bridgeWindow,Nat.succ_ne_zero,if_false,radius_next]
    nlinarith [norm_nonneg x,radius_four j,sq_nonneg (‖x‖-3*radius j)]
theorem local_support (x : Plane) : ∃ K : ℕ,∀ y∈ball x 1,∀ k≥K,(mainWindow k).dens y=0 ∧ (bridgeWindow k).dens y=0 := by
  obtain ⟨K,hK⟩ := exists_nat_gt (2*(‖x‖+1)+2)
  refine ⟨K,fun y hy k hk => ?_⟩
  have bound : ‖y‖<radius k/2 := by
    have tr := norm_le_insert' y x
    have d : ‖y-x‖<1 := by simpa [Metric.mem_ball,dist_eq_norm] using hy
    have inc : (K:ℝ)≤(k:ℝ) := by exact_mod_cast hk
    linarith [radius_cofinal k]
  have nz : k≠0 := by intro eq;subst k;norm_num at hk;subst K; norm_num at hK; linarith [norm_nonneg x]
  have z (w : Window) (hh : ‖y‖^2≤w.l):w.dens y=0 := by
    have no : ¬0<w.f ‖y‖ := fun h => (not_lt_of_ge hh) (w.pos_iff.mp h).1
    simp [Window.dens,Window.F,le_antisymm (le_of_not_gt no) (w.nn _)]
  constructor
  · apply z;change _≤radius k^2
    nlinarith [norm_nonneg y,radius_four k,sq_nonneg (radius k/2-‖y‖)]
  · apply z;simp only [bridgeWindow,nz,if_false]
    exact sq_le_sq' (by linarith [norm_nonneg y,radius_four k]) bound.le
end WetHull.Shell
end

section
namespace WetHull.Shell
open Set MeasureTheory Metric Filter Finset
open scoped ENNReal Topology ContDiff
def Z := ∑' k : ℕ,(weight k + weight (k+1))
theorem sums : Summable (fun k : ℕ => weight k+weight (k+1)) := weight_summable.add ((summable_nat_add_iff 1).mpr weight_summable)
theorem Zpos : 0<Z := (add_pos (weight_pos 0) (weight_pos (0+1))).trans_le (sums.le_tsum 0 fun k _ => add_nonneg (weight_pos k).le (weight_pos (k+1)).le)
def a (k : ℕ) := weight k/Z
theorem a_pos (k : ℕ) : 0<a k := div_pos (weight_pos k) Zpos
theorem a_sums : Summable a := weight_summable.div_const _
theorem a_next_sums : Summable (fun k : ℕ => a (k+1)) := (summable_nat_add_iff 1).mpr a_sums
theorem a_total : (∑' k : ℕ,(a k+a (k+1)))=1 := by
  simp_rw [a,←add_div]
  rw [tsum_div_const]; exact div_self Zpos.ne'
theorem a_tail (k : ℕ) : (∑' n : ℕ,a (n+k))≤2*a k := by
  simp only [a,tsum_div_const]
  rw [←mul_div_assoc]; exact div_le_div_of_nonneg_right (weight_tail _) Zpos.le

def term (k : ℕ) : Measure Plane := ENNReal.ofReal (a k) • mainLaw k + ENNReal.ofReal (a (k+1)) • bridgeLaw k
def law : Measure Plane := Measure.sum term
def val (A : Set Plane) (k : ℕ) := a k*(mainLaw k).real A+a (k+1)*(bridgeLaw k).real A
theorem val_nn (A : Set Plane) (k : ℕ) : 0≤val A k := add_nonneg (mul_nonneg (a_pos _).le measureReal_nonneg) (mul_nonneg (a_pos _).le measureReal_nonneg)
theorem val_le (A : Set Plane) (k : ℕ) : val A k≤a k+a (k+1) :=
  add_le_add (mul_le_of_le_one_right (a_pos _).le measureReal_le_one) (mul_le_of_le_one_right (a_pos _).le measureReal_le_one)
theorem val_summable (A : Set Plane) : Summable (val A) :=
  Summable.of_nonneg_of_le (val_nn A) (val_le A) (a_sums.add a_next_sums)
theorem law_apply (A : Set Plane) : law A = ENNReal.ofReal (∑' k,val A k) := by
  rw [law,Measure.sum_apply_of_countable,ENNReal.ofReal_tsum_of_nonneg (val_nn A) (val_summable A)]
  congr 1; funext k
  unfold val
  rw [ENNReal.ofReal_add (mul_nonneg (a_pos k).le measureReal_nonneg) (mul_nonneg (a_pos (k+1)).le measureReal_nonneg)]
  simp [term,Measure.smul_apply,smul_eq_mul,ENNReal.ofReal_mul (a_pos _).le,measureReal_def]
theorem law_real (A : Set Plane) : law.real A=∑' k,val A k := by rw [measureReal_def,law_apply,ENNReal.toReal_ofReal (tsum_nonneg (val_nn A))]
instance : IsProbabilityMeasure law where
  measure_univ := by simp [law_apply,val,a_total]

def densTerm (k : ℕ) (x : Plane) := a k*(mainWindow k).dens x+a (k+1)*(bridgeWindow k).dens x
def density (x : Plane) := ∑' k : ℕ,densTerm k x
theorem dt_nn (k : ℕ) (x : Plane) : 0≤densTerm k x := add_nonneg (mul_nonneg (a_pos _).le (Window.dens_nn ..)) (mul_nonneg (a_pos _).le (Window.dens_nn ..))
theorem dt_smooth (k : ℕ) : ContDiff ℝ ∞ (densTerm k) := (contDiff_const.mul (Window.dens_smooth _)).add (contDiff_const.mul (Window.dens_smooth _))
theorem local_zero (x : Plane) : ∃ K : ℕ,∀ y∈ball x 1,∀ k∉range K,densTerm k y=0 := by
  obtain ⟨K,HK⟩ := local_support x
  refine ⟨K,fun y hy k hk => ?_⟩
  obtain ⟨a,b⟩ := HK y hy k (by simpa using hk)
  simp [densTerm,a,b]
theorem dt_sums (x : Plane) : Summable (fun k => densTerm k x) := by
  obtain ⟨K,hK⟩ := local_zero x
  exact summable_of_ne_finset_zero (s:=range K) (hK x (mem_ball_self one_pos))
theorem density_pos (x : Plane) : 0<density x := by
  obtain ⟨k,hh⟩ := bridge_covers x
  have h : 0<densTerm k x := add_pos_of_nonneg_of_pos (mul_nonneg (a_pos _).le (Window.dens_nn ..)) (mul_pos (a_pos _) hh)
  exact h.trans_le ((dt_sums x).le_tsum k fun j _ => dt_nn j x)
theorem density_smooth : ContDiff ℝ ∞ density := by
  rw [contDiff_iff_contDiffAt]; intro x
  obtain ⟨K,hK⟩ := local_zero x
  have eq : density =ᶠ[𝓝 x] (fun y => ∑ k ∈range K,densTerm k y) := by
    filter_upwards [ball_mem_nhds x one_pos] with y hy
    exact tsum_eq_sum (hK y hy)
  exact ((ContDiff.sum (fun k _ => dt_smooth k)).contDiffAt).congr_of_eventuallyEq eq
theorem radial {x y : Plane} (hxy : ‖x‖=‖y‖) : density x=density y := by simp [density,densTerm,Window.dens,Window.F,hxy]

theorem law_density : law=volume.withDensity (fun x => ENNReal.ofReal (density x)) := by
  have funEq : (fun x => ENNReal.ofReal (density x))=∑' k : ℕ,(fun x => ENNReal.ofReal (densTerm k x)) := by
    funext x;rw [ENNReal.tsum_apply,density,ENNReal.ofReal_tsum_of_nonneg (fun k => dt_nn k x) (dt_sums x)]
  rw [law,funEq,withDensity_tsum (fun k => (dt_smooth k).continuous.measurable.ennreal_ofReal)]
  congr 1;funext k
  have he (j : ℕ) (w : Window) :
      ENNReal.ofReal (a j) • polarLaw w.rayMeasure = volume.withDensity (fun x : Plane => ENNReal.ofReal (a j*w.dens x)) := by
    rw [w.law_eq,←withDensity_smul (ENNReal.ofReal (a j)) w.dens_smooth.continuous.measurable.ennreal_ofReal]
    congr 1;funext x;exact (ENNReal.ofReal_mul (a_pos _).le).symm
  change ENNReal.ofReal (a k) • polarLaw _ + ENNReal.ofReal (a (k+1)) • polarLaw _=_
  rw [he k (mainWindow k),he (k+1) (bridgeWindow k),←withDensity_add_left]
  · congr 1;funext x;exact (ENNReal.ofReal_add (mul_nonneg (a_pos _).le (Window.dens_nn ..)) (mul_nonneg (a_pos _).le (Window.dens_nn ..))).symm
  · exact (measurable_const.mul (Window.dens_smooth _).continuous.measurable).ennreal_ofReal

end WetHull.Shell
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
theorem better_meas {n : ℕ} [NeZero n] (x : Space d) (i : Fin (n+1)) :
    MeasurableSet {P : Fin (n+1) → Space d | gap x P < gap x (P ∘ i.succAbove)} :=
  measurableSet_lt (gap_meas x) ((gap_meas x).comp (Measurable.of_eval fun j => measurable_pi_apply (i.succAbove j)))

theorem gap_insert {n : ℕ} (x z : Space d) (P : Fin n → Space d) (i : Fin (n+1)) :
    gap x (i.insertNth z P) = gap x (Fin.cons z P) := by
  simp only [gap,hull,Fin.range_insertNth,Fin.range_cons]
  rfl

theorem depth_le_chance (μ : Measure (Space d)) [IsProbabilityMeasure μ] {n : ℕ} [NeZero n]
    (x : Space d) (P : Fin n → Space d) (miss : x∉hull P) :
    depth μ x ≤ μ.real {z | gap x (Fin.cons z P)<gap x P} := by
  obtain ⟨u,_,hu⟩ := improving_halfspace P miss
  exact (ciInf_le ⟨0,Set.forall_mem_range.mpr fun _ => measureReal_nonneg⟩ u).trans
    (measureReal_mono (fun z hz => hu z hz))

theorem deletion_probability (μ : Measure (Space d)) [IsProbabilityMeasure μ] {n : ℕ} [NeZero n]
    (x : Space d) (i : Fin (n+1)) :
    (iid μ (n+1)).real {P | gap x P < gap x (P ∘ i.succAbove)} =
      ∫ P, μ.real {z | gap x (Fin.cons z P) < gap x P} ∂iid μ n := by
  let B := {P : Fin (n+1) → Space d | gap x P < gap x (P ∘ i.succAbove)}
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Space d) i
  have hp := (measurePreserving_piFinSuccAbove (fun _ => μ) i).symm
  have hB : MeasurableSet B := better_meas x i
  rw [← integral_indicator_one hB,← hp.integral_comp']
  let f := fun t : Space d × (Fin n → Space d) => B.indicator (fun _ => (1:ℝ)) (E.symm t)
  have hf : Integrable f (μ.prod (iid μ n)) := (hp.integrable_comp_emb E.symm.measurableEmbedding).mpr ((integrable_const (1:ℝ)).indicator hB)
  change (∫ t, f t ∂μ.prod (iid μ n)) = _
  rw [integral_prod_symm f hf]
  apply integral_congr_ae; filter_upwards with P
  have hm : MeasurableSet {z | gap x (Fin.cons z P) < gap x P} := by
    apply measurableSet_lt _ measurable_const
    apply (gap_meas x).comp
    apply Measurable.of_eval; intro j; refine Fin.cases ?_ (fun k => ?_) j
    · exact measurable_id
    · exact measurable_const
  rw [← integral_indicator_one hm]
  apply integral_congr_ae; filter_upwards with z
  simp only [f,E,B,Set.indicator,Set.mem_setOf_eq,MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv,Equiv.coe_fn_mk,Function.comp_def,Fin.insertNth_apply_succAbove,gap_insert,Pi.one_apply]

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

theorem deletion_bound (x : Space d) :
    (n+1:ℝ) * (depth μ x * missChance μ n x) ≤ d+1 := by
  classical
  let B (i : Fin (n+1)) := {P : Fin (n+1) → Space d | gap x P < gap x (P ∘ i.succAbove)}
  let v (P : Fin n → Space d) := μ.real {z | gap x (Fin.cons z P) < gap x P}
  have hm (i : Fin (n+1)) : MeasurableSet (B i) := better_meas x i
  have joint : MeasurableSet {w : Space d × (Fin n → Space d) |
      gap x (Fin.cons w.1 w.2) < gap x w.2} := by
    apply measurableSet_lt _ ((gap_meas x).comp measurable_snd)
    apply (gap_meas x).comp; apply Measurable.of_eval
    intro j; refine Fin.cases ?_ (fun k => ?_) j
    · exact measurable_fst
    · exact (measurable_pi_apply k).comp measurable_snd
  have hv : Integrable v (iid μ n) := by
    apply (integrable_const (1:ℝ)).mono' (measurable_measure_prodMk_right (μ:=μ) joint).ennreal_toReal.aestronglyMeasurable
    filter_upwards with P
    change ‖v P‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ v P from measureReal_nonneg)]
    exact measureReal_le_one
  have hb (i : Fin (n+1)) : depth μ x * missChance μ n x ≤ (iid μ (n+1)).real (B i) := by
    rw [show (iid μ (n+1)).real (B i) = ∫ P, v P ∂iid μ n from deletion_probability μ x i]
    let A := {P : Fin n → Space d | x∉hull P}
    have ma : MeasurableSet A := missing_meas x
    have hh : ∫ P, A.indicator (fun _ => depth μ x) P ∂iid μ n = depth μ x * missChance μ n x := by
      rw [integral_indicator ma,setIntegral_const,smul_eq_mul,mul_comm]; rfl
    rw [←hh]
    apply integral_mono ((integrable_const _).indicator ma) hv
    intro P
    by_cases hP : P∈A
    · rw [Set.indicator_of_mem hP]; exact depth_le_chance μ x P hP
    · rw [Set.indicator_of_notMem hP]; exact measureReal_nonneg
  have hc := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hb i)
  have hi (i : Fin (n+1)) : Integrable ((B i).indicator (1 : (Fin (n+1) → Space d) → ℝ)) (iid μ (n+1)) :=
    (integrable_const (1:ℝ)).indicator (hm i)
  have he : ∑ i, (iid μ (n+1)).real (B i) ≤ (d:ℝ)+1 := by
    simp_rw [←integral_indicator_one (hm _)]
    rw [← integral_finsetSum Finset.univ (fun i _ => hi i)]
    simpa using integral_mono (integrable_finsetSum _ (fun i _ => hi i))
      (integrable_const ((d:ℝ)+1)) (fun P => by
        simpa only [B,Set.indicator_apply,Set.mem_ofPred_eq,Pi.one_apply,Finset.sum_boole,
          Nat.cast_add,Nat.cast_one] using
          (Nat.cast_le (α:=ℝ)).mpr (touches_deletion x P))
  simpa [nsmul_eq_mul] using hc.trans he

end WetHull
end

section
namespace WetHull.Shell
open Set MeasureTheory Metric Filter Finset
open scoped ENNReal Topology InnerProductSpace
theorem main_lower (A : Set Plane) (k : ℕ) : a k*(mainLaw k).real A≤law.real A := by
  rw [law_real]
  exact (le_add_of_nonneg_right (mul_nonneg (a_pos _).le measureReal_nonneg)).trans
    ((val_summable A).le_tsum k fun j _ => val_nn A j)
theorem budget {A : Set Plane} (k : ℕ) (early : ∀ j<k,(mainLaw j).real A=0 ∧ (bridgeLaw j).real A=0)
    (own : (mainLaw k).real A≤weight (k+1)/weight k) : law.real A≤6*a (k+1) := by
  have cut := (val_summable A).sum_add_tsum_nat_add (k+1)
  have first : ∑ i ∈range (k+1),val A i=val A k := by
    rw [sum_range_succ,show ∑ i ∈range k,val A i=0 from sum_eq_zero (fun i hi => by simp [val,(early i (mem_range.mp hi)).1,(early i (mem_range.mp hi)).2]),zero_add]
  have valK : val A k≤2*a (k+1) := by
    have pay := mul_le_mul_of_nonneg_left own (a_pos k).le
    have cancel : a k*(weight (k+1)/weight k)=a (k+1) := by unfold a;field_simp [(weight_pos k).ne']
    rw [cancel] at pay
    unfold val;linarith [mul_le_of_le_one_right (a_pos (k+1)).le (measureReal_le_one (μ:=bridgeLaw k) (s:=A))]
  have tail1 : Summable (fun i : ℕ => a (i+(k+1))) := (summable_nat_add_iff _).mpr a_sums
  have tail2 : Summable (fun i : ℕ => a ((i+(k+1))+1)) := (summable_nat_add_iff _).mpr a_next_sums
  have tail := Summable.tsum_le_tsum (fun i => val_le A (i+(k+1))) ((summable_nat_add_iff _).mpr (val_summable A)) (tail1.add tail2)
  rw [Summable.tsum_add tail1 tail2] at tail
  have tail2le : (∑' n : ℕ,a ((n+(k+1))+1)) ≤ 2*a (k+2) := by simpa only [Nat.add_assoc] using a_tail (k+2)
  have step : a (k+2) ≤ a (k+1) := div_le_div_of_nonneg_right (by linarith [weight_halving (k+1),weight_pos (k+1)]) Zpos.le
  rw [law_real,←cut,first]; linarith [a_tail (k+1)]
theorem own_half (k : ℕ) {x : Plane} (hx : radius k≤‖x‖) : law.real (half x x)≤6*a (k+1) := by
  apply budget k _ (main_cap k hx)
  intro j lt
  exact ⟨close_misses ((main_ae j).mono fun _ h => h.2) ((main_before lt).trans_le hx),
    close_misses (bridge_ae j) ((bridge_before lt).trans_le hx)⟩
theorem tail_ball (k : ℕ) : law.real {x : Plane | radius k+h k<‖x‖}≤6*a (k+1) := by
  have vanish {μ : Measure Plane} (hm : ∀ᵐ x ∂μ,‖x‖≤radius k+h k) : μ.real {x : Plane | radius k+h k<‖x‖}=0 := by
    have hh : μ {x : Plane | radius k+h k<‖x‖}=0 := by simpa only [ae_iff,not_le] using hm
    simp [measureReal_def,hh]
  apply budget k
  · intro j lt
    exact ⟨vanish ((main_ae j).mono fun _ hz => by linarith [hz.2,main_before lt,hpos k]),
      vanish ((bridge_ae j).mono fun _ hz => by linarith [bridge_before lt,hpos k])⟩
  · rw [vanish ((main_ae k).mono fun _ h => h.2)];exact div_nonneg (weight_pos _).le (weight_pos _).le
theorem wet_bound : ∃ b>0,∀ (k : ℕ) (t : ℝ),t<b*a (k+1) → wetMass law t≤6*a (k+1) := by
  obtain ⟨b,bp,cap⟩ := inner_halfspace
  refine ⟨b,bp,fun k t ht => (measureReal_mono ?_).trans (tail_ball k)⟩
  intro x shallow
  change depth law x≤t at shallow
  change radius k+h k < ‖x‖
  by_contra! small
  have hRay : ∀ᵐ (r : Ray) ∂(mainWindow (k+1)).rayMeasure,2*(radius k+h k)≤(r:ℝ) := by
    filter_upwards [mainRay (k+1)] with r hr
    have rr:=hr.1;rw [radius_next] at rr;linarith [radius_four k,htiny k]
  have d : b*a (k+1)≤depth law x := by
    apply le_ciInf
    intro u
    have q := cap (mainWindow (k+1)).rayMeasure (radius k+h k) hRay x u small
    exact ((mul_comm ..).trans_le (mul_le_mul_of_nonneg_left q (a_pos _).le)).trans (main_lower (half x u) (k+1))
  linarith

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

theorem miss_integrable (n : ℕ) [NeZero n] : Integrable (missChance law n) law := by
  have hm : Measurable (missChance law n) := (measurable_measure_prodMk_left (joint_missing_meas (d:=2) (n:=n)) (ν:=iid law n)).ennreal_toReal
  exact Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤missChance law n x from measureReal_nonneg)]; exact measureReal_le_one)

theorem shell_miss (k n : ℕ) [NeZero n] (small : 6*a (k+1)≤1/2) :
    a k * Real.exp (-2*(6*a (k+1))*n) ≤ missingMass law n := by
  have sub : ENNReal.ofReal (a k) • mainLaw k≤law :=
    (le_add_of_nonneg_right (show 0 ≤ ENNReal.ofReal (a (k+1)) • bridgeLaw k from bot_le)).trans (Measure.le_sum term k)
  have hi := miss_integrable n
  have hpri := integral_mono_measure sub (show 0≤ᵐ[law] missChance law n from ae_of_all _ fun _ => measureReal_nonneg) hi
  rw [integral_smul_measure,ENNReal.toReal_ofReal (a_pos k).le,smul_eq_mul] at hpri
  apply le_trans _ hpri
  apply mul_le_mul_of_nonneg_left _ (a_pos _).le
  have mi : Integrable (missChance law n) (mainLaw k) := (integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr (a_pos k)) ENNReal.ofReal_ne_top).mp (hi.mono_measure sub)
  rw [show Real.exp (-2*(6*a (k+1))*n)=(∫ _ : Plane,Real.exp (-2*(6*a (k+1))*n) ∂mainLaw k) by simp]
  apply integral_mono_ae (integrable_const _) mi
  filter_upwards [main_ae k] with x hx
  exact (survival_exp (mul_nonneg (by norm_num) (a_pos _).le) small n).trans ((pow_le_pow_left₀ (by linarith) (by linarith [own_half k hx.1]) n).trans (miss_lower_half x n))
end WetHull.Shell
end

section
namespace WetHull.Shell
open MeasureTheory Filter Set
open scoped ENNReal Topology
theorem rotation (U : Plane ≃ₗᵢ[ℝ] Plane) : law.map U = law := by
  rw [law_density]
  ext A ha
  rw [Measure.map_apply U.continuous.measurable ha,withDensity_apply _ (U.continuous.measurable ha),withDensity_apply _ ha]
  have m : Measurable (fun x => ENNReal.ofReal (density x)) := density_smooth.continuous.measurable.ennreal_ofReal
  have hp := U.measurePreserving.setLIntegral_comp_preimage ha m
  simpa only [Function.comp_apply,radial (U.norm_map _)] using hp
theorem all_moments (m : ℕ) : Integrable (fun x : Plane => ‖x‖^m) law := by
  let g := fun x : Plane => ‖x‖^m
  have gm : Measurable g := continuous_norm.measurable.pow_const m
  have nn (x : Plane) : 0≤g x := pow_nonneg (norm_nonneg _) _
  have hb (ν : Measure Plane) [IsProbabilityMeasure ν] (k : ℕ) (ub : ∀ᵐ x ∂ν,‖x‖≤3*radius k) :
      Integrable g ν ∧ (∫ x,‖g x‖ ∂ν)≤(3*radius k)^m := by
    have bd : ∀ᵐ x ∂ν,‖g x‖≤(3*radius k)^m := ub.mono (fun x hx => by
      rw [Real.norm_eq_abs,abs_of_nonneg (nn _)];exact pow_le_pow_left₀ (norm_nonneg _) hx _)
    have hi := Integrable.of_bound gm.aestronglyMeasurable _ bd
    exact ⟨hi,by simpa using integral_mono_ae hi.norm (integrable_const ((3*radius k)^m)) bd⟩
  have hmain (k : ℕ) := hb (mainLaw k) k ((main_ae k).mono (fun _ hh => by linarith [hh.2,htiny k,radius_four k]))
  have hbridge (k : ℕ) := hb (bridgeLaw k) k (bridge_ae k)
  have im (k : ℕ) := (hmain k).1.smul_measure (c:=ENNReal.ofReal (a k)) ENNReal.ofReal_ne_top
  have ib (k : ℕ) := (hbridge k).1.smul_measure (c:=ENNReal.ofReal (a (k+1))) ENNReal.ofReal_ne_top
  apply integrable_sum_measure (fun k => (im k).add_measure (ib k))
  apply Summable.of_nonneg_of_le (fun k => integral_nonneg (fun _ => norm_nonneg _)) _ ((moment_summable m).mul_left (2/Z))
  intro k
  rw [integral_add_measure (im k).norm (ib k).norm,integral_smul_measure,integral_smul_measure]
  simp only [ENNReal.toReal_ofReal (a_pos _).le,smul_eq_mul]
  have hal : a (k+1)≤a k := div_le_div_of_nonneg_right (by linarith [weight_halving k,weight_pos k]) Zpos.le
  have rad : 0≤(3*radius k)^m := pow_nonneg (by linarith [radius_four k]) _
  calc
    _ ≤ (a k+a (k+1))*(3*radius k)^m := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hmain k).2 (a_pos _).le) (mul_le_mul_of_nonneg_left (hbridge k).2 (a_pos _).le)
    _ ≤ (2*a k)*(3*radius k)^m := mul_le_mul_of_nonneg_right (by linarith) rad
    _ = _ := by unfold a;ring
end WetHull.Shell
end

section
namespace WetHull
open Set Finset Real Filter MeasureTheory
open scoped Topology ContDiff
open scoped Classical in
def goodFraction (S : Set ℕ) (N : ℕ) : ℝ := ((Finset.range N).filter (fun i => i+1∈S)).card/(N:ℝ)
def lowerNaturalDensity (S : Set ℕ) := Filter.liminf (goodFraction S) atTop
def goodSizes (μ : Measure (Space 2)) (C c : ℝ) := {n : ℕ | missingMass μ n ≤ C*wetMass μ (c/n)}
namespace Shell
def denominator (k : ℕ) := (k+2).factorial
theorem a_den (k : ℕ) : a (k+1)=1/((denominator k : ℝ)*Z) := by unfold a weight denominator;ring
theorem a_rat (k : ℕ) : a k=(k+2:ℝ)*a (k+1) := by unfold a;rw [←mul_div_assoc,weight_ratio]
theorem bad_block {b C c : ℝ} (bp : 0<b) (cp : 0<c) (Cp : 0<C)
    (wet : ∀ (k : ℕ) (t : ℝ),t<b*a (k+1)→wetMass law t≤6*a (k+1)) {L T k n : ℕ}
    (start : c*Z/b<L) (floor : 12≤(denominator k:ℝ)*Z)
    (size : 6*C<(k+2:ℝ)*Real.exp (-12*T/Z))
    (lo : L*denominator k<n) (hi : n≤T*denominator k) : n∉goodSizes law C c := by
  have pd : (0:ℝ)<denominator k := by unfold denominator;positivity
  have pn : 0<n := (Nat.zero_le _).trans_lt lo
  haveI : NeZero n := ⟨pn.ne'⟩
  have rn : (0:ℝ)<n := by exact_mod_cast pn
  have gl : (L:ℝ)*denominator k<n := by exact_mod_cast lo
  have gh : (n:ℝ)≤T*denominator k := by exact_mod_cast hi
  have ls : c*Z<L*b := (div_lt_iff₀ bp).mp start
  have low : c/n<b*a (k+1) := by
    rw [a_den,mul_one_div,div_lt_div_iff₀ rn (mul_pos pd Zpos)]
    nlinarith [mul_lt_mul_of_pos_right ls pd,mul_lt_mul_of_pos_right gl bp]
  have sm : 6*a (k+1)≤1/2 := by
    rw [a_den,mul_one_div,div_le_div_iff₀ (mul_pos pd Zpos) (by norm_num : (0:ℝ)<2)];linarith
  have expbound : Real.exp (-12*T/Z) ≤ Real.exp (-2*(6*a (k+1))*n) := by
    apply Real.exp_le_exp.mpr
    rw [a_den]
    calc
      _ = (-12*((T:ℝ)*denominator k))/((denominator k:ℝ)*Z) := by field_simp [Zpos.ne',pd.ne']
      _ ≤ (-12*n)/((denominator k:ℝ)*Z) := div_le_div_of_nonneg_right (by linarith) (mul_pos pd Zpos).le
      _ = _ := by ring
  have miss := (mul_le_mul_of_nonneg_left expbound (a_pos k).le).trans (shell_miss k n sm)
  have l := mul_lt_mul_of_pos_right size (a_pos (k+1))
  intro good
  change missingMass law n≤C*wetMass law (c/n) at good
  rw [a_rat] at miss
  nlinarith [mul_le_mul_of_nonneg_left (wet k _ low) Cp.le]

theorem arbitrarily_sparse {C c ε : ℝ} (Cp : 0<C) (cp : 0<c) (ep : 0<ε) (N₀ : ℕ) :
    ∃ N≥N₀,goodFraction (goodSizes law C c) N≤ε := by
  classical
  obtain ⟨b,bp,wet⟩ := wet_bound
  obtain ⟨L,start⟩ := exists_nat_gt (c*Z/b)
  obtain ⟨T,ht⟩ := exists_nat_gt ((L:ℝ)/ε+1)
  have tp : 0<T := by exact_mod_cast (show (0:ℝ)<T by linarith [div_nonneg (Nat.cast_nonneg L : (0:ℝ)≤L) ep.le])
  let E := Real.exp (-12*T/Z)
  have epos : 0<E := exp_pos _
  obtain ⟨k,hk⟩ := exists_nat_gt ((N₀:ℝ)+12/Z+(6*C)/E+2)
  have dpos : 0<denominator k := (k+2).factorial_pos
  have dge : k+2≤denominator k := Nat.self_le_factorial _
  have kfar : N₀≤k := by exact_mod_cast (show (N₀:ℝ)≤k by linarith [div_pos (by norm_num : (0:ℝ)<12) Zpos, div_pos (by linarith : 0<6*C) epos])
  have floor : 12≤(denominator k:ℝ)*Z := (div_le_iff₀ Zpos).mp (by
    have d' : (k:ℝ)+2≤denominator k := by exact_mod_cast dge
    linarith [(Nat.cast_nonneg N₀ : (0:ℝ)≤N₀),div_pos (by linarith : 0<6*C) epos])
  have size : 6*C<(k+2:ℝ)*E := (div_lt_iff₀ epos).mp (by linarith [(Nat.cast_nonneg N₀ : (0:ℝ)≤N₀),div_pos (by norm_num : (0:ℝ)<12) Zpos])
  let D := denominator k
  have card : ((Finset.range (T*D)).filter (fun i => i+1∈goodSizes law C c)).card≤L*D := by
    apply (Finset.card_le_card (t:=Finset.range (L*D)) ?_).trans_eq (Finset.card_range _)
    intro i hi
    obtain ⟨hin,hgood⟩ := mem_filter.mp hi
    rw [Finset.mem_range] at hin ⊢
    by_contra! low
    exact bad_block bp cp Cp wet start floor size (Nat.lt_succ_of_le low) hin hgood
  refine ⟨T*D,kfar.trans ((by omega : k≤D).trans (Nat.le_mul_of_pos_left D tp)),?_⟩
  change (_:ℝ)/((T*D:ℕ):ℝ)≤ε
  apply (div_le_iff₀ (by exact_mod_cast Nat.mul_pos tp dpos)).mpr
  push_cast
  have le : (L:ℝ)≤ε*T := (div_le_iff₀ ep).mp (by linarith) |>.trans_eq (mul_comm ..)
  exact (by exact_mod_cast card : (_:ℝ)≤(L:ℝ)*D).trans (by nlinarith [mul_le_mul_of_nonneg_right le (Nat.cast_nonneg D : (0:ℝ)≤D)])

theorem lower_density_zero {C c : ℝ} (Cp : 0<C) (cp : 0<c) : lowerNaturalDensity (goodSizes law C c)=0 := by
  let S := goodSizes law C c
  have nn (N : ℕ) : 0≤goodFraction S N := by unfold goodFraction;positivity
  have ub (N : ℕ) : goodFraction S N≤1 := by
    cases N with
    | zero => simp [goodFraction]
    | succ N =>
      classical
      apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos N))).mpr
      simpa using (show (((range (N+1)).filter (fun i => i+1∈S)).card:ℝ)≤N+1 by exact_mod_cast (card_filter_le _ _).trans_eq (card_range (N+1)))
  apply le_antisymm
  · apply le_of_forall_gt
    intro ε ep
    exact (liminf_le_of_frequently_le (frequently_atTop.mpr (arbitrarily_sparse Cp cp (half_pos ep))) (isBoundedUnder_of ⟨0,nn⟩)).trans_lt (half_lt_self ep)
  · exact le_liminf_of_le (isBoundedUnder_of ⟨1,ub⟩).isCoboundedUnder_ge (Eventually.of_forall nn)
end Shell

/-- A rotationally invariant everywhere-positive smooth probability density in the
plane, with all norm moments finite, disproves every positive natural-density
constant-factor wet-part bound. -/
theorem smooth_shell_counterexample :
    ∃ (μ : Measure (Space 2)) (f : Space 2 → ℝ), IsProbabilityMeasure μ ∧
    μ=volume.withDensity (fun x => ENNReal.ofReal (f x)) ∧ ContDiff ℝ ∞ f ∧ (∀ x,0<f x) ∧
    (∀ U : Space 2 ≃ₗᵢ[ℝ] Space 2,μ.map U=μ) ∧ (∀ m : ℕ,Integrable (fun x : Space 2 => ‖x‖^m) μ) ∧
    ∀ C>0,∀ c>0,lowerNaturalDensity (goodSizes μ C c)=0 :=
  ⟨Shell.law,Shell.density,inferInstance,Shell.law_density,Shell.density_smooth,Shell.density_pos,
    Shell.rotation,Shell.all_moments,fun _ C _ c => Shell.lower_density_zero C c⟩

/-- One and the same law and its positive factorial weights meet the two shell
estimates. The inequalities use the actual halfspace depths and iid hulls. -/
theorem smooth_shell_estimates :
    ∃ (μ : Measure (Space 2)) (α : ℕ → ℝ) (b : ℝ),IsProbabilityMeasure μ ∧ 0<b ∧
      (∀ k,0<α k ∧ α k=(k+2:ℝ)*α (k+1)) ∧
      (∀ (k : ℕ) (t : ℝ),t<b*α (k+1) → wetMass μ t≤6*α (k+1)) ∧
      (∀ (k n : ℕ),0<n → 6*α (k+1)≤1/2 →
        α k * Real.exp (-2*(6*α (k+1))*n) ≤ ∫ P,μ.real (hull P)ᶜ ∂iid μ n) := by
  obtain ⟨b,bp,hw⟩ := Shell.wet_bound
  refine ⟨Shell.law,Shell.a,b,inferInstance,bp,fun k => ⟨Shell.a_pos k,Shell.a_rat k⟩,hw,fun k n hn small => ?_⟩
  have : NeZero n := ⟨hn.ne'⟩
  rw [←missing_expectation Shell.law]
  exact Shell.shell_miss k n small

/-- The same counterexample stated with the expected probability mass outside the
convex hull of the independent sample, as in the manuscript. -/
theorem smooth_shell_expected :
    ∃ (μ : Measure (Space 2)) (f : Space 2 → ℝ), IsProbabilityMeasure μ ∧
    μ=volume.withDensity (fun x => ENNReal.ofReal (f x)) ∧ ContDiff ℝ ∞ f ∧ (∀ x,0<f x) ∧
    (∀ U : Space 2 ≃ₗᵢ[ℝ] Space 2,μ.map U=μ) ∧ (∀ m : ℕ,Integrable (fun x : Space 2 => ‖x‖^m) μ) ∧
    ∀ C>0,∀ c>0,lowerNaturalDensity {n : ℕ | (∫ P,μ.real (hull P)ᶜ ∂iid μ n) ≤ C*wetMass μ (c/n)}=0 := by
  obtain ⟨μ,f,prob,eq,sm,pos,rot,mom,th⟩ := smooth_shell_counterexample
  letI := prob
  refine ⟨μ,f,prob,eq,sm,pos,rot,mom,fun C Cp c cp => ?_⟩
  let S := {n : ℕ | (∫ P,μ.real (hull P)ᶜ ∂iid μ n) ≤ C*wetMass μ (c/n)}
  have fractions (N : ℕ) : goodFraction S N=goodFraction (goodSizes μ C c) N := by
    classical
    unfold goodFraction
    congr 2
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro i _
    change ((∫ P,μ.real (hull P)ᶜ ∂iid μ (i+1)) ≤ C*wetMass μ (c/(i+1:ℕ))) ↔ _
    rw [←missing_expectation (n:=i+1) μ]
    rfl
  exact (congrArg (fun g => Filter.liminf g atTop) (funext fractions)).trans (th C Cp c cp)
end WetHull
end
