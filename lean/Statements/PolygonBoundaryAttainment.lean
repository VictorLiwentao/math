module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.MeasureTheory.Function.SimpleFuncDense
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
public import Mathlib.Data.Fin.VecNotation

@[expose] public section
noncomputable section

section
namespace FullPolygonSphere
open MeasureTheory Set Metric
open scoped Pointwise ENNReal
variable {ι : Type*} [Fintype ι] [Nonempty ι]
abbrev Space (ι : Type*) [Fintype ι] := EuclideanSpace ℝ ι
abbrev Sphere (ι : Type*) [Fintype ι] := Metric.sphere (0 : Space ι) 1
abbrev area (ι : Type*) [Fintype ι] : Measure (Sphere ι) := (volume : Measure (Space ι)).toSphere

def rotate (R : Space ι ≃ₗᵢ[ℝ] Space ι) : Sphere ι ≃ₜ Sphere ι :=
  R.toHomeomorph.subtype (p:=fun x => x∈Sphere ι) (q:=fun x => x∈Sphere ι) fun x => by
    change dist x 0=1 ↔ dist (R x) 0=1
    simp

theorem area_invariant (R : Space ι ≃ₗᵢ[ℝ] Space ι) :
    MeasurePreserving (rotate R) (area ι) (area ι) := by
  have mr := (rotate R).continuous.measurable
  refine ⟨mr,Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply mr hs,Measure.toSphere_apply' _ (mr hs),Measure.toSphere_apply' _ hs]
  congr 1
  let U := Set.Ioo (0:ℝ) 1
  have cone : U • ((↑) '' ((rotate R) ⁻¹' s)) = R ⁻¹' (U • ((↑) '' s)) := by
    ext x
    constructor
    · rintro ⟨r,hr,_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨r,hr,_,⟨rotate R y,hy,rfl⟩,(R.map_smul r (y:Space ι)).symm⟩
    · rintro ⟨r,hr,_,⟨y,hy,rfl⟩,he⟩
      refine ⟨r,hr,_,⟨(rotate R).symm y,?_,rfl⟩,?_⟩
      · simpa using hy
      · change r • R.symm (y:Space ι)=x
        change r • (y:Space ι) = R x at he
        rw [←R.symm.map_smul,he,R.symm_apply_apply]
  rw [cone]
  exact R.measurePreserving.measure_preimage_emb R.toMeasurableEquiv.measurableEmbedding _

/-- Unit mass with respect to the usual Euclidean surface area measure. -/
def uniformArea (ι : Type*) [Fintype ι] : Measure (Sphere ι) := ((area ι) univ)⁻¹ • area ι

instance : IsProbabilityMeasure (uniformArea ι) := by
  constructor
  simp only [uniformArea,Measure.smul_apply,smul_eq_mul]
  exact ENNReal.inv_mul_cancel ((Measure.measure_univ_ne_zero).mpr (Measure.toSphere_ne_zero _)) (measure_ne_top _ _)

theorem uniform_invariant (R : Space ι ≃ₗᵢ[ℝ] Space ι) :
    MeasurePreserving (rotate R) (uniformArea ι) (uniformArea ι) := by
  have h := area_invariant R
  refine ⟨h.measurable,Measure.ext (fun s hs => ?_)⟩
  rw [Measure.map_apply h.measurable hs]
  simp only [uniformArea,Measure.smul_apply]
  rw [h.measure_preimage hs.nullMeasurableSet]

def potential (μ : Measure (Sphere ι)) (x : Sphere ι) := ∫ y,dist (x:Space ι) (y:Space ι) ∂μ

/-- Normalized area on each round Euclidean sphere is a positive chordal
distance equilibrium with mass one. -/
theorem sphere_equilibrium (x z : Sphere ι) :
    potential (uniformArea ι) x=potential (uniformArea ι) z := by
  let R := (ℝ ∙ ((x:Space ι)-(z:Space ι)))ᗮ.reflection
  have eq : R (x:Space ι)=z := Submodule.reflection_sub (by
    obtain hx := x.property
    obtain hz := z.property
    simp only [Metric.mem_sphere,dist_zero_right] at hx hz
    exact hx.trans hz.symm)
  have h := (uniform_invariant R).integral_comp (rotate R).toMeasurableEquiv.measurableEmbedding
    (fun y : Sphere ι => dist (z:Space ι) (y:Space ι))
  unfold potential
  refine Eq.trans ?_ h
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun y => by change dist _ _=dist _ (R _);rw [←eq,R.dist_map])

end FullPolygonSphere
end

section
namespace FullPolygonSphere
open MeasureTheory Set Metric
open scoped RealInnerProductSpace
variable {ι : Type*} [Fintype ι] [Nonempty ι]

def projectionMean (z : Space ι) := ∫ u : Sphere ι,|⟪(u:Space ι),z⟫| ∂area ι

theorem mean_radial : Function.IsRadial (projectionMean (ι:=ι)) := by
  apply (Function.isRadial_iff_comp_linearIsometryEquiv _).mpr
  intro R
  funext z
  have eq := (area_invariant R).integral_comp (rotate R).toMeasurableEquiv.measurableEmbedding
    (fun u : Sphere ι => |⟪(u:Space ι),R z⟫|)
  change (∫ u : Sphere ι,|⟪(u:Space ι),R z⟫| ∂area ι)=_
  rw [←eq]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by change |⟪R _,R _⟫|=_;rw [R.inner_map_map]

theorem projectionMean_smul (c : ℝ) (z : Space ι) :
    projectionMean (c • z)=|c| *projectionMean z := by
  simp [projectionMean,real_inner_smul_right,abs_mul,integral_const_mul]

theorem projectionMean_pos (e : Sphere ι) : 0<projectionMean (e:Space ι) := by
  unfold projectionMean
  apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x:=e) (by fun_prop)
    (HasCompactSupport.of_compactSpace _) (fun _ => abs_nonneg _)
  have hn : ‖(e:Space ι)‖=1 := by simpa [Metric.mem_sphere] using e.property
  simp [real_inner_self_eq_norm_sq,hn]

/-- Euclidean norm as an average of one-dimensional projected distances
over the rotation-invariant Euclidean area measure. -/
theorem projectionMean_eq (e : Sphere ι) (z : Space ι) :
    projectionMean z=‖z‖*projectionMean (e:Space ι) := by
  have hn : ‖(e:Space ι)‖=1 := by simpa [Metric.mem_sphere] using e.property
  have eq := (mean_radial (ι:=ι)) (a:=z) (b:=‖z‖ • (e:Space ι)) (by simp [norm_smul,hn])
  simpa [projectionMean_smul] using eq

end FullPolygonSphere
end

section
namespace FullPolygonCutLine
open MeasureTheory Finset Set
variable {ι : Type*} [Fintype ι]
abbrev interval (a b : ℝ) := volume.restrict (Ioc a b)

def cut (x s : ℝ) : ℝ := if x<s then 1 else 0
theorem separation {a b x y : ℝ} (hx : x∈Icc a b) (hy : y∈Icc a b) :
    (∫ s,(cut x s-cut y s)^2 ∂interval a b)=|x-y| := by
  have ordered {x y : ℝ} (ax : a≤x) (yb : y≤b) (xy : x≤y) :
      (∫ s,(cut x s-cut y s)^2 ∂interval a b)=y-x := by
    have eq : (fun s => (cut x s-cut y s)^2)=(Ioc x y).indicator (fun _ => (1:ℝ)) := by
      funext s
      by_cases l : x<s <;> by_cases r : y<s <;> simp [cut,Set.indicator,l,r,Set.mem_Ioc] <;> grind
    rw [eq,integral_indicator measurableSet_Ioc,setIntegral_const]
    simp only [smul_eq_mul,mul_one,Measure.real,Measure.restrict_apply measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc ax yb),Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr xy)]
  rcases le_total x y with h|h
  · rw [ordered hx.1 hy.2 h,abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
  · simp_rw [sub_sq_comm (cut x _) (cut y _)]
    rw [ordered hy.1 hx.2 h,abs_of_nonneg (sub_nonneg.mpr h)]

end FullPolygonCutLine
end

section
namespace FullPolygonStrictEnergy
open MeasureTheory Set Function
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
variable (μ : Measure Ω) [IsFiniteMeasure μ]

def sep (b : Ω→X→ℝ) (z : Ω) (x y : X) := (b z x-b z y)^2
def cutDistance (b : Ω→X→ℝ) (x y : X) := ∫ z,sep b z x y ∂μ
def expectation (b : Ω→X→ℝ) (P : Measure X) (z : Ω) := ∫ x,b z x ∂P
def pairEnergy (d : X→X→ℝ) (P Q : Measure X) := ∫ p : X×X,d p.1 p.2 ∂P.prod Q

theorem bounded_integral {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν] {f : α→ℝ}
    (hm : Measurable f) {k : ℝ} (h : ∀ x,‖f x‖≤k) : Integrable f ν :=
  (integrable_const k).mono' hm.aestronglyMeasurable <| Filter.Eventually.of_forall h

variable {b : Ω→X→ℝ} (hb : Measurable (uncurry b)) (bit : ∀ z x,b z x=0 ∨ b z x=1)

include bit

theorem bounded_bit (z : Ω) (x : X) : ‖b z x‖≤1 := by rcases bit z x with h|h <;> simp [h]
theorem bounded_sep (z : Ω) (x y : X) : ‖sep b z x y‖≤1 := by
  rcases bit z x with h|h <;> rcases bit z y with h'|h' <;> norm_num [sep,h,h']

include hb

theorem expected_bounds (P : Measure X) [IsFiniteMeasure P] (z : Ω) :
    0 ≤ expectation b P z ∧ expectation b P z ≤ P.real univ := by
  have hm : Measurable (b z) := hb.comp (measurable_const.prodMk measurable_id)
  have f := bounded_integral (ν:=P) hm (bounded_bit bit z)
  refine ⟨integral_nonneg (fun x => by rcases bit z x with h|h <;> simp [h]),?_⟩
  calc
    _ ≤ ∫ _,(1:ℝ) ∂P := integral_mono f (integrable_const _) (fun x => by rcases bit z x with h|h <;> simp [h])
    _ = _ := by simp

theorem cut_pair_energy (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    pairEnergy (cutDistance μ b) P Q =
    ∫ z,expectation b P z*Q.real univ+P.real univ*expectation b Q z-2*expectation b P z*expectation b Q z ∂μ := by
  let F (xy : X×X) (z : Ω) := sep b z xy.1 xy.2
  have joint : Measurable (uncurry F) := by
    exact ((hb.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).sub
      (hb.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).pow_const 2
  have int := bounded_integral (ν:=(P.prod Q).prod μ) joint (fun p => bounded_sep bit p.2 p.1.1 p.1.2)
  change (∫ xy,∫ z,F xy z ∂μ ∂P.prod Q)=_
  rw [integral_integral_swap int]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  have hm : Measurable (b z) := hb.comp (measurable_const.prodMk measurable_id)
  have ip (S : Measure X) [IsFiniteMeasure S] := bounded_integral (ν:=S) hm (bounded_bit bit z)
  have fn (x y : X) : F (x,y) z=b z x+b z y-2*b z x*b z y := by
    rcases bit z x with h|h <;> rcases bit z y with h'|h' <;> norm_num [F,sep,h,h']
  have ipq : Integrable (fun xy : X×X => F xy z) (P.prod Q) := bounded_integral
    (joint.comp (measurable_id.prodMk measurable_const)) (fun xy => bounded_sep bit z xy.1 xy.2)
  dsimp only
  rw [integral_prod _ ipq]
  simp_rw [fn]
  have inner (x : X) : (∫ y,b z x+b z y-2*b z x*b z y ∂Q)=
      Q.real univ*b z x+expectation b Q z-(2*expectation b Q z)*b z x := by
    have add : Integrable (fun y => b z x + b z y) Q := (integrable_const _).add (ip Q)
    rw [integral_sub add ((ip Q).const_mul (2*b z x)),integral_add (integrable_const (b z x)) (ip Q),
      integral_const,integral_const_mul]
    unfold expectation
    simp only [smul_eq_mul]
    ring
  simp_rw [inner]
  have add : Integrable (fun x => Q.real univ*b z x+expectation b Q z) P := ((ip P).const_mul _).add (integrable_const _)
  rw [integral_sub add ((ip P).const_mul (2*expectation b Q z)),
    integral_add ((ip P).const_mul (Q.real univ)) (integrable_const (expectation b Q z)),integral_const_mul,integral_const_mul,integral_const]
  unfold expectation
  simp only [smul_eq_mul]
  ring

theorem cut_identity (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] (same : P.real univ=Q.real univ) :
    2*pairEnergy (cutDistance μ b) P Q-pairEnergy (cutDistance μ b) P P-pairEnergy (cutDistance μ b) Q Q =
    2*∫ z,(expectation b P z-expectation b Q z)^2 ∂μ := by
  let A := expectation b P
  let B := expectation b Q
  let m := P.real univ
  have bounded (S : Measure X) [IsFiniteMeasure S] (z : Ω) : ‖expectation b S z‖≤S.real univ := by
    rw [Real.norm_eq_abs,abs_of_nonneg (expected_bounds hb bit S z).1]
    exact (expected_bounds hb bit S z).2
  have meas (S : Measure X) [IsFiniteMeasure S] : Measurable (expectation b S) :=
    hb.stronglyMeasurable.integral_prod_right.measurable
  have I (S : Measure X) [IsFiniteMeasure S] : Integrable (expectation b S) μ := bounded_integral (meas S) (bounded S)
  have II (S T : Measure X) [IsFiniteMeasure S] [IsFiniteMeasure T] :
      Integrable (fun z => expectation b S z * expectation b T z) μ :=
    (I T).bdd_mul (meas S).aestronglyMeasurable (.of_forall (bounded S))
  have U (S T : Measure X) [IsFiniteMeasure S] [IsFiniteMeasure T] :
      Integrable (fun z => expectation b S z*m+m*expectation b T z-2*expectation b S z*expectation b T z) μ := by
    have h : Integrable (fun z => expectation b S z*m+m*expectation b T z-2*(expectation b S z*expectation b T z)) μ := (((I S).mul_const m).add ((I T).const_mul m)).sub ((II S T).const_mul 2)
    simpa only [mul_assoc] using h
  rw [cut_pair_energy μ hb bit P Q,cut_pair_energy μ hb bit P P,cut_pair_energy μ hb bit Q Q,←same]
  change 2*(∫ z,A z*m+m*B z-2*A z*B z ∂μ)-(∫ z,A z*m+m*A z-2*A z*A z ∂μ)-
    (∫ z,B z*m+m*B z-2*B z*B z ∂μ)=_
  erw [←integral_const_mul,←integral_sub ((U P Q).const_mul 2) (U P P),
    ←integral_sub (((U P Q).const_mul 2).sub (U P P)) (U Q Q),←integral_const_mul]
  apply integral_congr_ae
  exact .of_forall (fun z => by dsimp [A,B]; ring)
end FullPolygonStrictEnergy
end

section
namespace FullPolygonStrictEnergy
open MeasureTheory Set FullPolygonSphere
open scoped RealInnerProductSpace Topology ENNReal

theorem measure_eq_of_Iio_ae (P Q : Measure ℝ) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : ∀ᵐ x : ℝ ∂volume,P (Iio x)=Q (Iio x)) : P=Q := by
  have le (A B : Measure ℝ) [IsFiniteMeasure B] (dense : Dense {x | A (Iio x)=B (Iio x)}) (x : ℝ) :
      A (Iic x)≤B (Iic x) := by
    let I := {q : ℚ // x<(q:ℝ)}
    let cut (i : I) : Set ℝ := Iic (i.val:ℝ)
    have eq : Iic x=⋂ i,cut i := by
      ext y
      rw [mem_iInter]
      constructor
      · exact fun hy i => (show y≤x from hy).trans i.property.le
      · intro all
        by_contra! ne
        have xy : x<y := lt_of_not_ge ne
        obtain ⟨r,hxr,hry⟩ := exists_rat_btwn xy
        exact (not_le_of_gt hry) (all ⟨r,hxr⟩)
    have dir : Directed (· ⊇ ·) cut := by
      intro i j
      rcases le_total i.val j.val with e|e
      · exact ⟨i,Subset.rfl,Iic_subset_Iic.mpr (by exact_mod_cast e)⟩
      · exact ⟨j,Iic_subset_Iic.mpr (by exact_mod_cast e),Subset.rfl⟩
    obtain ⟨r,hr⟩ := exists_rat_gt x
    calc
      _ ≤ ⨅ i,B (cut i) := by
        apply le_iInf
        intro i
        obtain ⟨s,he,hs,hs'⟩ := dense.exists_between i.property
        exact (measure_mono (Iic_subset_Iio.mpr hs)).trans (he ▸ measure_mono (Iio_subset_Iic_self.trans (Iic_subset_Iic.mpr hs'.le)))
      _ = _ := by
        rw [eq,dir.measure_iInter (fun _ => measurableSet_Iic.nullMeasurableSet) ⟨⟨r,hr⟩,measure_ne_top _ _⟩]
  apply Measure.ext_of_Iic
  exact fun x => le_antisymm (le P Q (Measure.dense_of_ae h) x) (le Q P (Measure.dense_of_ae (h.mono fun _ => Eq.symm)) x)

variable {ι X : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace X]
theorem projected_measures_determine (p : X→Space ι) (hp : MeasurableEmbedding p)
    (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (he : ∀ᵐ u : Sphere ι ∂area ι,P.map (fun x => ⟪p x,u.val⟫)=Q.map (fun x => ⟪p x,u.val⟫)) :
    P=Q := by
  classical
  apply hp.map_injective
  apply Measure.ext_of_charFun
  funext t
  have comp (μ : Measure X) (u : Sphere ι) (r : ℝ) :
      charFun (μ.map p) (r • u.val)=charFun ((μ.map (fun x => ⟪p x,u.val⟫)).map (fun y : ℝ => r*y)) 1 := by
    rw [charFun_map_eq_charFun_map_inner_one hp.measurable.aemeasurable,
      Measure.map_map (by fun_prop) (by fun_prop (disch:=exact hp.measurable))]
    simp [Function.comp_def,real_inner_smul_right]
  have all (r : ℝ) : (fun u : Sphere ι => charFun (P.map p) (r • u.val))=
      (fun u : Sphere ι => charFun (Q.map p) (r • u.val)) := by
    have c : Continuous (fun u : Sphere ι => r • u.val) := by fun_prop
    apply ((continuous_charFun.comp c).ae_eq_iff_eq (area ι) (continuous_charFun.comp c)).mp
    filter_upwards [he] with u hu
    change charFun _ (r • u.val)=charFun _ _
    rw [comp P,comp Q,hu]
  by_cases ht : t=0
  · obtain ⟨u⟩ : Nonempty (Sphere ι) := by
      let i : ι := Classical.choice inferInstance
      exact ⟨⟨EuclideanSpace.single i 1,by simp [Metric.mem_sphere,PiLp.norm_single]⟩⟩
    simpa [ht] using congrFun (all 0) u
  · let u : Sphere ι := ⟨‖t‖⁻¹ • t,by simp [Metric.mem_sphere,norm_smul,ht]⟩
    simpa [u,smul_smul,ht] using congrFun (all ‖t‖) u
end FullPolygonStrictEnergy
end

section
namespace FullPolygonStrictEnergy
open FullPolygonSphere MeasureTheory Set Filter Function
open scoped RealInnerProductSpace Topology
variable {ι X : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace X]
abbrev slices (ι : Type*) [Fintype ι] := Sphere ι × ℝ
abbrev sliceMeasure (ι : Type*) [Fintype ι] (R : ℝ) : Measure (slices ι) :=
  (area ι).prod (FullPolygonCutLine.interval (-R) R)
def halfspace (p : X→Space ι) (z : slices ι) (x : X) := FullPolygonCutLine.cut ⟪p x,z.1.val⟫ z.2

theorem measurable_halfspace {p : X→Space ι} (hp : Measurable p) :
    Measurable (uncurry (halfspace p)) := by
  unfold halfspace FullPolygonCutLine.cut uncurry
  apply Measurable.ite _ measurable_const measurable_const
  exact measurableSet_lt (continuous_inner.measurable.comp ((hp.comp measurable_snd).prodMk (measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)))) (measurable_snd.comp measurable_fst)

theorem halfspace_bit (p : X→Space ι) (z : slices ι) (x : X) : halfspace p z x=0 ∨ halfspace p z x=1 := by
  unfold halfspace FullPolygonCutLine.cut
  split_ifs <;> simp

theorem projected_bounded {p : X→Space ι} {R : ℝ} (hr : ∀ x,‖p x‖≤R) (u : Sphere ι) (x : X) :
    ⟪p x,u.val⟫∈Icc (-R) R := by
  have hi := abs_real_inner_le_norm (p x) u.val
  have un : ‖u.val‖=1 := by simpa [Metric.mem_sphere] using u.property
  rw [un,mul_one] at hi
  exact abs_le.mp (hi.trans (hr x))

theorem slice_distance {p : X→Space ι} {R : ℝ} (hr : ∀ x,‖p x‖≤R) (e : Sphere ι) (x y : X) :
    cutDistance (sliceMeasure ι R) (halfspace p) x y = projectionMean e.val * dist (p x) (p y) := by
  unfold cutDistance
  have m (x : X) : Measurable (fun z : slices ι => halfspace p z x) := by
    unfold halfspace FullPolygonCutLine.cut
    apply Measurable.ite _ measurable_const measurable_const
    exact measurableSet_lt (continuous_inner.measurable.comp (measurable_const.prodMk (measurable_subtype_coe.comp measurable_fst))) measurable_snd
  have f := bounded_integral (ν:=sliceMeasure ι R) (((m x).sub (m y)).pow_const 2) (fun z => bounded_sep (halfspace_bit p) z x y)
  change Integrable (fun z : slices ι => sep (halfspace p) z x y) ((area ι).prod (FullPolygonCutLine.interval (-R) R)) at f
  rw [integral_prod _ f]
  have line (u : Sphere ι) : (∫ s,sep (halfspace p) (u,s) x y ∂FullPolygonCutLine.interval (-R) R)=|⟪u.val,p x-p y⟫| := by
    rw [inner_sub_right,real_inner_comm (p x) u.val,real_inner_comm (p y) u.val]
    exact FullPolygonCutLine.separation (projected_bounded hr u x) (projected_bounded hr u y)
  simp_rw [line]
  change projectionMean (p x-p y)=_
  rw [projectionMean_eq e,dist_eq_norm,mul_comm]

theorem halfspace_cdf {p : X→Space ι} (hp : Measurable p) (P : Measure X) [IsFiniteMeasure P] (u : Sphere ι) (s : ℝ) :
    expectation (halfspace p) P (u,s)=(P.map (fun x => ⟪p x,u.val⟫)).real (Iio s) := by
  let g (x : X) := ⟪p x,u.val⟫
  have hg : Measurable g := continuous_inner.measurable.comp (hp.prodMk measurable_const)
  change (∫ x,(g ⁻¹' Iio s).indicator (fun _ => (1:ℝ)) x ∂P)=_
  rw [integral_indicator (hg measurableSet_Iio),setIntegral_const]
  simp [Measure.real,Measure.map_apply hg measurableSet_Iio,g]

theorem directions_of_cdf_eq {p : X→Space ι} (hp : Measurable p) (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {R : ℝ} (hr : ∀ x,‖p x‖≤R) (same : P.real univ=Q.real univ)
    (ae : ∀ᵐ z ∂sliceMeasure ι R,expectation (halfspace p) P z=expectation (halfspace p) Q z) :
    ∀ᵐ u : Sphere ι ∂area ι,P.map (fun x => ⟪p x,u.val⟫)=Q.map (fun x => ⟪p x,u.val⟫) := by
  have mb (A : Measure X) [IsFiniteMeasure A] : Measurable (expectation (halfspace p) A) :=
    (measurable_halfspace hp).stronglyMeasurable.integral_prod_right.measurable
  have both := (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (mb P) (mb Q))).mp ae
  filter_upwards [both] with u hu
  apply measure_eq_of_Iio_ae
  let g (x : X) := ⟪p x,u.val⟫
  have hg : Measurable g := continuous_inner.measurable.comp (hp.prodMk measurable_const)
  rw [ae_restrict_iff' measurableSet_Ioc] at hu
  filter_upwards [hu] with s hs
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (P.map g).real (Iio s)=(Q.map g).real (Iio s)
  by_cases inside : s∈Ioc (-R) R
  · exact (halfspace_cdf hp P u s).symm.trans ((hs inside).trans (halfspace_cdf hp Q u s))
  · by_cases low : s≤ -R
    · have e : g ⁻¹' Iio s=∅ := by ext x;exact ⟨fun hx => (not_lt_of_ge ((projected_bounded hr u x).1.trans' low)) hx,False.elim⟩
      simp [Measure.real,Measure.map_apply hg measurableSet_Iio,e]
    · have high : R<s := by by_contra! le;exact inside ⟨lt_of_not_ge low,le⟩
      have e : g ⁻¹' Iio s=univ := Set.eq_univ_of_forall fun x => ((projected_bounded hr u x).2.trans_lt high)
      simpa [Measure.real,Measure.map_apply hg measurableSet_Iio,e] using same

/-- Strict negative type for arbitrary finite measures of equal mass on
any bounded measurably embedded Euclidean subset. -/
theorem chordal_strict {p : X→Space ι} (hp : MeasurableEmbedding p) {R : ℝ} (hr : ∀ x,‖p x‖≤R)
    (e : Sphere ι) (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (same : P.real univ=Q.real univ) (ne : P≠Q) :
    let d := fun x y => dist (p x) (p y)
    0<2*pairEnergy d P Q-pairEnergy d P P-pairEnergy d Q Q := by
  let μ := sliceMeasure ι R
  let b := halfspace p
  let k := projectionMean e.val
  let d (x y : X) := dist (p x) (p y)
  have hb := measurable_halfspace hp.measurable
  have ident := cut_identity μ hb (halfspace_bit p) P Q same
  have energy_scale (A B : Measure X) [IsFiniteMeasure A] [IsFiniteMeasure B] :
      pairEnergy (cutDistance μ b) A B=k*pairEnergy d A B := by
    unfold pairEnergy
    simp_rw [show ∀ x y,cutDistance μ b x y=k*d x y from slice_distance hr e]
    rw [integral_const_mul]
  rw [energy_scale,energy_scale,energy_scale] at ident
  have kp : 0<k := projectionMean_pos e
  have h := integral_nonneg (μ:=μ) (fun z => sq_nonneg (expectation b P z-expectation b Q z))
  have pos : 0<∫ z,(expectation b P z-expectation b Q z)^2 ∂μ := by
    apply lt_of_le_of_ne h
    intro zero
    have meas (A : Measure X) [IsFiniteMeasure A] : Measurable (expectation b A) :=
      hb.stronglyMeasurable.integral_prod_right.measurable
    have bound (z : slices ι) : ‖(expectation b P z-expectation b Q z)^2‖ ≤ (P.real univ+Q.real univ)^2 := by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      have hP := expected_bounds hb (halfspace_bit p) P z
      have hQ := expected_bounds hb (halfspace_bit p) Q z
      exact sq_le_sq.mpr (by rw [abs_of_nonneg (by positivity : 0≤P.real univ+Q.real univ)];rw [abs_le];constructor <;> linarith)
    have aeq := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg _) (bounded_integral (ν:=μ) (((meas P).sub (meas Q)).pow_const 2) bound)).mp zero.symm
    exact ne (projected_measures_determine p hp P Q (directions_of_cdf_eq hp.measurable P Q hr same (aeq.mono fun z h => sub_eq_zero.mp (by simpa using h))))
  dsimp only
  change 0<2*pairEnergy d P Q-pairEnergy d P P-pairEnergy d Q Q
  apply pos_of_mul_pos_right (a:=k) _ kp.le
  linarith only [show k*(2*pairEnergy d P Q-pairEnergy d P P-pairEnergy d Q Q)=2*(∫ z,(expectation b P z-expectation b Q z)^2 ∂μ) from by linarith only [ident],pos]
end FullPolygonStrictEnergy
end

section
namespace FullPolygonStrictEnergy
open MeasureTheory Set FullPolygonSphere Function
variable {ι X : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace X]

def distancePotential (p : X→Space ι) (P : Measure X) (x : X) := ∫ y,dist (p x) (p y) ∂P
abbrev plus (s : SignedMeasure X) := s.toJordanDecomposition.posPart
abbrev minus (s : SignedMeasure X) := s.toJordanDecomposition.negPart

def signedPotential (p : X→Space ι) (s : SignedMeasure X) (x : X) := distancePotential p (plus s) x-distancePotential p (minus s) x
def distEnergy (p : X→Space ι) := pairEnergy (fun x y => dist (p x) (p y))
def signedEnergy (p : X→Space ι) (s : SignedMeasure X) :=
  distEnergy p (plus s) (plus s)+distEnergy p (minus s) (minus s)-2*distEnergy p (plus s) (minus s)

theorem potential_fubini {p : X→Space ι} (hp : Measurable p) {R : ℝ} (hr : ∀ x,‖p x‖≤R) (P Q : Measure X)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    (∫ x,distancePotential p Q x ∂P)=distEnergy p P Q ∧
    Integrable (distancePotential p Q) P ∧ distEnergy p P Q=distEnergy p Q P := by
  have joint : Measurable (fun xy : X×X => dist (p xy.1) (p xy.2)) := (hp.comp measurable_fst).dist (hp.comp measurable_snd)
  have integ (A B : Measure X) [IsFiniteMeasure A] [IsFiniteMeasure B] : Integrable (fun xy : X×X => dist (p xy.1) (p xy.2)) (A.prod B) :=
    bounded_integral joint (fun xy => by rw [Real.norm_eq_abs,abs_of_nonneg dist_nonneg];exact (dist_le_norm_add_norm ..).trans (add_le_add (hr _) (hr _)))
  exact ⟨(integral_prod _ (integ P Q)).symm,(integ P Q).integral_prod_left,by
    unfold distEnergy pairEnergy
    rw [integral_prod _ (integ P Q),integral_prod_symm _ (integ Q P)]
    simp_rw [dist_comm]⟩

theorem energy_add {p : X→Space ι} (hp : Measurable p) {R : ℝ} (hr : ∀ x,‖p x‖≤R)
    (P Q S : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] [IsFiniteMeasure S] :
    distEnergy p (P+Q) S=distEnergy p P S+distEnergy p Q S := by
  rw [←(potential_fubini hp hr _ _).1,integral_add_measure (potential_fubini hp hr P S).2.1 (potential_fubini hp hr Q S).2.1,
    (potential_fubini hp hr P S).1,(potential_fubini hp hr Q S).1]

/-- An actual finite signed Borel measure of mass one with constant chordal
potential strictly maximizes signed distance energy among all other such
mass-one measures on a bounded measurably embedded Euclidean subset. -/
theorem strictly_optimal {p : X→Space ι} (hp : MeasurableEmbedding p) {R : ℝ} (hr : ∀ x,‖p x‖≤R)
    (e : Sphere ι) {s t : SignedMeasure X} (hs : s univ=1) (ht : t univ=1)
    (const : ∃ c,∀ x,signedPotential p s x=c) (ne : t≠s) :
    signedEnergy p t<signedEnergy p s := by
  let A := plus s
  let B := minus s
  let C := plus t
  let D := minus t
  have ms : A.real univ - B.real univ=1 := (s.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ).symm.trans hs
  have mt : C.real univ - D.real univ=1 := (t.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ).symm.trans ht
  have mass : (C+B).real univ=(D+A).real univ := by
    rw [measureReal_add_apply (measure_ne_top C _) (measure_ne_top B _), measureReal_add_apply (measure_ne_top D _) (measure_ne_top A _)]
    linarith
  have unequal : C+B≠D+A := by
    intro eq
    apply ne
    have ee := congrArg (fun m : Measure X => fun i => m.real i) eq
    ext i hi
    rw [t.apply_eq_posPart_real_sub_negPart_real hi,s.apply_eq_posPart_real_sub_negPart_real hi]
    have at_i := congrFun ee i
    change (C+B).real i=(D+A).real i at at_i
    rw [measureReal_add_apply (measure_ne_top C _) (measure_ne_top B _),measureReal_add_apply (measure_ne_top D _) (measure_ne_top A _)] at at_i
    change C.real i-D.real i=A.real i-B.real i
    linarith
  have strict := chordal_strict hp hr e (C+B) (D+A) mass unequal
  change 0<2*distEnergy p (C+B) (D+A)-distEnergy p (C+B) (C+B)-distEnergy p (D+A) (D+A) at strict
  have flip (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] := (potential_fubini hp.measurable hr P Q).2.2
  have right (P Q S : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] [IsFiniteMeasure S] :
      distEnergy p S (P+Q)=distEnergy p S P+distEnergy p S Q := by
    rw [flip,energy_add hp.measurable hr,flip P S,flip Q S]
  simp only [energy_add hp.measurable hr,right] at strict
  obtain ⟨k,hk⟩ := const
  have pot (P : Measure X) [IsFiniteMeasure P] : distEnergy p P A-distEnergy p P B=P.real univ*k := by
    have eq : (fun x => distancePotential p A x-distancePotential p B x)=fun _ => k := funext hk
    have h := congrArg (fun f : X→ℝ => ∫ x,f x ∂P) eq
    rw [integral_sub (potential_fubini hp.measurable hr P A).2.1 (potential_fubini hp.measurable hr P B).2.1,
      (potential_fubini hp.measurable hr P A).1,(potential_fubini hp.measurable hr P B).1,integral_const,smul_eq_mul] at h
    exact h
  have a := pot A; have b := pot B; have c := pot C; have d := pot D
  rw [flip B A] at b
  rw [flip B D,flip B C,flip A D,flip B A] at strict
  change distEnergy p C C+distEnergy p D D-2*distEnergy p C D < distEnergy p A A+distEnergy p B B-2*distEnergy p A B
  nlinarith only [strict,a,b,c,d,congrArg (fun r : ℝ => r*k) ms,congrArg (fun r : ℝ => r*k) mt]

theorem equilibrium_unique {p : X→Space ι} (hp : MeasurableEmbedding p) {R : ℝ} (hr : ∀ x,‖p x‖≤R)
    (e : Sphere ι) {s t : SignedMeasure X} (hs : s univ=1) (ht : t univ=1)
    (cs : ∃ c,∀ x,signedPotential p s x=c) (ct : ∃ c,∀ x,signedPotential p t x=c) : s=t := by
  by_contra ne
  exact (lt_asymm (strictly_optimal hp hr e hs ht cs (Ne.symm ne))) (strictly_optimal hp hr e ht hs ct ne)
end FullPolygonStrictEnergy
end

section
namespace FullPolygonMixture
open MeasureTheory Set Finset FullPolygonStrictEnergy FullPolygonSphere
open scoped ENNReal
variable {X J : Type*} [MeasurableSpace X] [Fintype J]
def mix (w : J→ℝ) (m : J→Measure X) := ∑ i,ENNReal.ofReal (w i) • m i

instance finite_mix (w : J→ℝ) (m : J→Measure X) [∀ i,IsFiniteMeasure (m i)] : IsFiniteMeasure (mix w m) := by
  haveI (i : J) : IsFiniteMeasure (ENNReal.ofReal (w i) • m i) := (m i).smul_finite ENNReal.ofReal_ne_top
  unfold mix
  infer_instance

theorem mix_integral (w : J→ℝ) (m : J→Measure X) {f : X→ℝ} (hf : ∀ i,Integrable f (m i)) :
    (∫ x,f x ∂mix w m)=∑ i,max (w i) 0*(∫ x,f x ∂m i) := by
  unfold mix
  rw [integral_finsetSum_measure (fun i _ => (hf i).smul_measure ENNReal.ofReal_ne_top)]
  simp [integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal',max_comm]

theorem mix_real_apply (w : J→ℝ) (m : J→Measure X) [∀ i,IsFiniteMeasure (m i)] (S : Set X) (hS : MeasurableSet S) :
    (mix w m).real S=∑ i,max (w i) 0*(m i).real S := by
  have eq (ν : Measure X) : (∫ x,S.indicator (fun _ => (1:ℝ)) x ∂ν)=ν.real S := by
    rw [integral_indicator hS,setIntegral_const,smul_eq_mul,mul_one]
  have h := mix_integral w m (f:=S.indicator (fun _ => (1:ℝ))) (fun i => (integrable_const _).indicator hS)
  simpa only [eq] using h

def mixedSigned (w : J→ℝ) (m : J→Measure X) [∀ i,IsFiniteMeasure (m i)] : SignedMeasure X :=
  (mix w m).toSignedMeasure-(mix (fun i => -w i) m).toSignedMeasure

theorem diff_max (t : ℝ) : max t 0-max (-t) 0=t := by
  rcases le_total t 0 with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)];ring
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
theorem signed_mix_apply (w : J→ℝ) (m : J→Measure X) [∀ i,IsFiniteMeasure (m i)] (S : Set X) (hS : MeasurableSet S) :
    mixedSigned w m S=∑ i,w i*(m i).real S := by
  simp only [mixedSigned,VectorMeasure.sub_apply,Measure.toSignedMeasure_apply_measurable hS,mix_real_apply w m S hS,mix_real_apply (fun i => -w i) m S hS]
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [←sub_mul,diff_max]

theorem jordan_balance (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    let s := P.toSignedMeasure-Q.toSignedMeasure
    plus s+Q=minus s+P := by
  intro s
  ext S hS
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (plus s+Q).real S=(minus s+P).real S
  rw [measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _),measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _)]
  have h := s.apply_eq_posPart_real_sub_negPart_real hS
  change P.toSignedMeasure S-Q.toSignedMeasure S = (plus s).real S-(minus s).real S at h
  rw [Measure.toSignedMeasure_apply_measurable hS,Measure.toSignedMeasure_apply_measurable hS] at h
  linarith

variable {ι : Type*} [Fintype ι] [Nonempty ι]
theorem dist_integrable {p : X→Space ι} (hp : Measurable p) {R : ℝ} (hr : ∀ x,‖p x‖≤R)
    (m : Measure X) [IsFiniteMeasure m] (x : X) : Integrable (fun y => dist (p x) (p y)) m :=
  FullPolygonStrictEnergy.bounded_integral (measurable_const.dist hp) (fun y => by rw [Real.norm_eq_abs,abs_of_nonneg dist_nonneg];exact (dist_le_norm_add_norm _ _).trans (add_le_add (hr x) (hr y)))

theorem signed_mix_potential (w : J→ℝ) (m : J→Measure X) [∀ i,IsFiniteMeasure (m i)]
    {p : X→Space ι} (hp : Measurable p) {R : ℝ} (hr : ∀ x,‖p x‖≤R) (x : X) :
    signedPotential p (mixedSigned w m) x=∑ i,w i*distancePotential p (m i) x := by
  let P := mix w m
  let Q := mix (fun i => -w i) m
  let s := mixedSigned w m
  have balance := jordan_balance P Q
  change plus s+Q=minus s+P at balance
  have h := congrArg (fun μ => ∫ y,dist (p x) (p y) ∂μ) balance
  rw [integral_add_measure (dist_integrable hp hr _ x) (dist_integrable hp hr _ x),integral_add_measure (dist_integrable hp hr _ x) (dist_integrable hp hr _ x)] at h
  change distancePotential p (plus s) x+distancePotential p Q x=distancePotential p (minus s) x+distancePotential p P x at h
  change distancePotential p (plus s) x-distancePotential p (minus s) x=_
  calc _ = distancePotential p P x-distancePotential p Q x := by linarith
       _ = _ := by
         unfold distancePotential
         rw [mix_integral w m (fun i => dist_integrable hp hr _ x),mix_integral (fun i => -w i) m (fun i => dist_integrable hp hr _ x),←Finset.sum_sub_distrib]
         exact Finset.sum_congr rfl fun i _ => by rw [←sub_mul,diff_max]

theorem probability_optimal {p : X→Space ι} (hp : MeasurableEmbedding p) {R : ℝ} (hr : ∀ x,‖p x‖≤R)
    (e : Sphere ι) (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {c : ℝ}
    (hP : distEnergy p P P=c) (maxP : ∀ x,distancePotential p P x≤c) (ne : Q≠P) :
    distEnergy p Q Q<distEnergy p P P := by
  have q := chordal_strict hp hr e Q P (by simp) ne
  change 0<2*distEnergy p Q P-distEnergy p Q Q-distEnergy p P P at q
  have hm := integral_mono (potential_fubini hp.measurable hr Q P).2.1 (integrable_const (μ:=Q) c) maxP
  rw [(potential_fubini hp.measurable hr Q P).1] at hm
  simp only [integral_const,probReal_univ,one_smul] at hm
  linarith
end FullPolygonMixture
end

section
namespace PolygonEquilibrium
open Matrix Finset Set
variable {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
def mass (a : J→ℝ) := ∑ i,a i
def form (D : Matrix J J ℝ) (a b : J→ℝ) := a ⬝ᵥ (D *ᵥ b)
def StrictNegative (D : Matrix J J ℝ) := ∀ a,mass a=0 → a≠0 → form D a a<0
def finiteValue (D : Matrix J J ℝ) := (mass (D⁻¹ *ᵥ 1))⁻¹
def principalWeight (D : Matrix J J ℝ) := finiteValue D • (D⁻¹ *ᵥ 1)

theorem form_flip {D : Matrix J J ℝ} (sy : Dᵀ=D) (a b : J→ℝ) : form D a b=form D b a := by
  unfold form
  rw [dotProduct_mulVec,←mulVec_transpose,sy,dotProduct_comm]
theorem form_diff {D : Matrix J J ℝ} (sy : Dᵀ=D) (a b : J→ℝ) :
    form D (a-b) (a-b)=form D a a-2*form D a b+form D b b := by
  unfold form
  rw [mulVec_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub]
  have h := form_flip sy b a
  unfold form at h
  rw [h]
  ring

theorem strict_comparison {D : Matrix J J ℝ} (sy : Dᵀ=D) (negative : StrictNegative D)
    {p q : J→ℝ} {k : ℝ} (mp : mass p=1) (mq : mass q=1) (eq : D *ᵥ p=fun _ => k) (ne : q≠p) :
    form D q q<form D p p := by
  have d := negative (q-p) (by simp [mass,Finset.sum_sub_distrib] at mp mq ⊢;linarith) (sub_ne_zero.mpr ne)
  rw [form_diff sy] at d
  have row (a : J→ℝ) : form D a p=mass a*k := by simp [form,eq,mass,dotProduct,Finset.sum_mul]
  rw [row q,row p,mp,mq] at d
  rw [row p,mp]
  linarith

theorem grid_unit {D : Matrix J J ℝ} (sy : Dᵀ=D) (negative : StrictNegative D)
    (positive : ∃ q,mass q=1 ∧ 0<form D q q) : IsUnit D := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x z h
  let a := x-z
  have null : D *ᵥ a=0 := by simp [a,mulVec_sub,h]
  have ae : form D a a=0 := by simp [form,null]
  by_contra non
  have az : a≠0 := sub_ne_zero.mpr non
  by_cases zero : mass a=0
  · exact (negative a zero az).ne ae
  · let p := (mass a)⁻¹ • a
    have m : mass p=1 := by simp [p,mass,←Finset.mul_sum,Pi.smul_apply,smul_eq_mul,show (∑ i,a i)≠0 from zero]
    have eq : D *ᵥ p=0 := by simp [p,mulVec_smul,null]
    obtain ⟨q,mq,good⟩ := positive
    have qe : q≠p := by intro qeq;simp [qeq,form,eq] at good
    have impossible := strict_comparison sy negative m mq (k:=0) eq qe
    simp [form,eq] at impossible
    exact (not_lt_of_ge good.le) impossible

theorem finite_maximum {D : Matrix J J ℝ} (sy : Dᵀ=D) (negative : StrictNegative D)
    (positive : ∃ q,mass q=1 ∧ 0<form D q q) :
    IsUnit D ∧ mass (principalWeight D)=1 ∧ form D (principalWeight D) (principalWeight D)=finiteValue D ∧
    (∀ q,mass q=1 → q≠principalWeight D → form D q q<finiteValue D) := by
  classical
  have unit := grid_unit sy negative positive
  let z := D⁻¹ *ᵥ (1 : J→ℝ)
  have eq : D *ᵥ z=1 := by rw [show z=D⁻¹ *ᵥ (1 : J→ℝ) from rfl,mulVec_mulVec,D.mul_nonsing_inv (D.isUnit_iff_isUnit_det.mp unit),one_mulVec]
  have zm : mass z≠0 := by
    intro h
    have nz : z≠0 := by intro zero;rw [zero,mulVec_zero] at eq;exact zero_ne_one eq
    have d := negative z h nz
    have id : form D z z=mass z := by simp [form,eq,mass,dotProduct]
    linarith
  have m : mass (principalWeight D)=1 := by
    change mass ((mass z)⁻¹ • z)=1
    simp [mass,Pi.smul_apply,smul_eq_mul,←Finset.mul_sum,show (∑ i,z i)≠0 from zm]
  have row : D *ᵥ principalWeight D=fun _ => finiteValue D := by
    change D *ᵥ (finiteValue D • z)=_
    rw [Matrix.mulVec_smul,eq]
    ext;simp
  have val : form D (principalWeight D) (principalWeight D)=finiteValue D := by
    unfold form
    rw [row]
    change (∑ i,principalWeight D i*finiteValue D)=_
    rw [←Finset.sum_mul,show (∑ i,principalWeight D i)=1 from m,one_mul]
  exact ⟨unit,m,val,fun q mq ne => (strict_comparison sy negative m mq row ne).trans_eq val⟩
end PolygonEquilibrium
end

section
namespace PolygonEquilibrium
open FullPolygonSphere MeasureTheory FullPolygonStrictEnergy FullPolygonMixture Finset Set Matrix
variable {J ι : Type*} [Fintype J] [DecidableEq J] [Nonempty J] [MeasurableSpace J] [MeasurableSingletonClass J]
variable [Fintype ι] [Nonempty ι]
def distanceMatrix (p : J→Space ι) : Matrix J J ℝ := fun i j => dist (p i) (p j)
abbrev atomic (a : J→ℝ) := mix a (fun j => Measure.dirac j)

theorem distance_symmetric (p : J→Space ι) : (distanceMatrix p)ᵀ=distanceMatrix p := by
  ext i j;exact dist_comm (p j) (p i)
theorem atomic_cross (p : J→Space ι) (a b : J→ℝ) :
    distEnergy p (atomic a) (atomic b)=form (distanceMatrix p) (fun i => max (a i) 0) (fun i => max (b i) 0) := by
  obtain ⟨R,hr⟩ := (Set.finite_range (fun i => ‖p i‖)).bddAbove
  have bound (i : J) : ‖p i‖≤R := hr ⟨i,rfl⟩
  have mp := measurable_of_countable p
  rw [←(potential_fubini mp bound _ _).1,mix_integral _ _ (fun i => (potential_fubini mp bound (Measure.dirac i) (atomic b)).2.1)]
  simp only [integral_dirac]
  unfold form Matrix.mulVec dotProduct distanceMatrix
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  unfold distancePotential
  rw [mix_integral _ _ (fun j => dist_integrable mp bound _ i)]
  simp [mul_comm,integral_dirac]

theorem negative_discrete (p : J→Space ι) (hp : Function.Injective p) : StrictNegative (distanceMatrix p) := by
  intro a m ne
  have me : MeasurableEmbedding p := ⟨hp,measurable_of_countable p,fun s _ => ((Set.toFinite s).image p).measurableSet⟩
  obtain ⟨R,hr⟩ := (Set.finite_range (fun i => ‖p i‖)).bddAbove
  have bound (i : J) : ‖p i‖≤R := hr ⟨i,rfl⟩
  let b (i : J) := -a i
  let u (i : J) := max (a i) 0
  let v (i : J) := max (-a i) 0
  have split : u-v=a := funext (fun i => diff_max _)
  have total (g : J→ℝ) : (atomic g).real univ=∑ i,max (g i) 0 := by
    rw [mix_real_apply _ _ _ MeasurableSet.univ]
    simp
  have same : (atomic a).real univ=(atomic b).real univ := by
    rw [total,total]
    apply sub_eq_zero.mp
    change (∑ i,u i)-(∑ i,v i)=0
    rw [←Finset.sum_sub_distrib]
    change mass (u-v)=0
    rwa [split]
  have unequal : atomic a≠atomic b := by
    intro eq
    apply ne
    funext i
    have h := congrArg (fun μ : Measure J => μ.real {i}) eq
    simp only [mix_real_apply _ _ _ (measurableSet_singleton i)] at h
    simp [Measure.real,b,Pi.single_apply,apply_ite,mul_ite,eq_comm] at h
    have zero := diff_max (a i)
    rw [h,sub_self] at zero
    exact zero.symm
  obtain ⟨e,he⟩ := (NormedSpace.sphere_nonempty (E:=Space ι) (x:=0)).mpr (zero_le_one : (0:ℝ)≤1)
  have strict := chordal_strict me bound ⟨e,he⟩ (atomic a) (atomic b) same unequal
  change 0<2*distEnergy p (atomic a) (atomic b)-distEnergy p (atomic a) (atomic a)-distEnergy p (atomic b) (atomic b) at strict
  rw [atomic_cross,atomic_cross,atomic_cross] at strict
  change 0<2*form (distanceMatrix p) u v-form (distanceMatrix p) u u-form (distanceMatrix p) v v at strict
  rw [←split,form_diff (distance_symmetric p)]
  linarith
theorem grid_witness (p : J→Space ι) (hp : Function.Injective p) (i j : J) (ne : i≠j) :
    ∃ q,mass q=1 ∧ 0<form (distanceMatrix p) q q := by
  let z (k : J) := ((if k=i then (1:ℝ) else 0)+(if k=j then 1 else 0))/2
  refine ⟨z,by simp [z,mass,←Finset.sum_div,sum_add_distrib],?_⟩
  have zn (k : J) : 0≤z k := by dsimp [z];split_ifs <;> norm_num
  have zi : 0<z i := by simp [z,ne]
  have zj : 0<z j := by simp [z,Ne.symm ne]
  unfold form dotProduct Matrix.mulVec
  apply Finset.sum_pos'
  · intro k _
    exact mul_nonneg (zn _) (Finset.sum_nonneg fun l _ => mul_nonneg dist_nonneg (zn _))
  · refine ⟨i,Finset.mem_univ _,mul_pos zi ?_⟩
    apply Finset.sum_pos' (fun l _ => mul_nonneg dist_nonneg (zn _))
    exact ⟨j,Finset.mem_univ _,mul_pos (dist_pos.mpr (fun h => ne (hp h))) zj⟩
theorem grid_matrix_formula (p : J→Space ι) (hp : Function.Injective p) (i j : J) (ne : i≠j) :
    let D := distanceMatrix p
    IsUnit D ∧ mass (principalWeight D)=1 ∧ form D (principalWeight D) (principalWeight D)=finiteValue D ∧
    (∀ q,mass q=1 → q≠principalWeight D → form D q q<finiteValue D) :=
  finite_maximum (distance_symmetric p) (negative_discrete p hp) (grid_witness p hp i j ne)
end PolygonEquilibrium
end

section
namespace PolygonEquilibrium
open FullPolygonSphere Set Finset
variable {J : Type*} [Fintype J] [Nonempty J]
abbrev Plane := Space (Fin 2)
def edge (a b : Plane) (t : ℝ) := a+t • (b-a)
def boundary (a b : J→Plane) : Set Plane := ⋃ i,edge (a i) (b i) '' Icc 0 1
def grid (a b : J→Plane) (n : ℕ) : Finset Plane := by
  classical
  exact Finset.univ.image (fun ik : J×Fin (2^n+1) => edge (a ik.1) (b ik.1) ((ik.2.val:ℝ)/2^n))

theorem edge_cont (a b : Plane) : Continuous (edge a b) := by unfold edge;fun_prop
theorem edge_dist (a b : Plane) (t u : ℝ) : dist (edge a b t) (edge a b u)=abs (t-u)*dist a b := by
  rw [edge,edge,dist_add_left,dist_eq_norm,←sub_smul,norm_smul,Real.norm_eq_abs,←dist_eq_norm,dist_comm b a]
theorem boundary_compact (a b : J→Plane) : IsCompact (boundary a b) :=
  isCompact_iUnion (fun i => isCompact_Icc.image (edge_cont _ _))
theorem mem_grid (a b : J→Plane) (n : ℕ) (x : Plane) :
    x∈grid a b n ↔ ∃ i:J,∃ k : Fin (2^n+1),edge (a i) (b i) ((k.val:ℝ)/2^n)=x := by
  classical
  simp [grid]
theorem grid_zero (a b : J→Plane) (n : ℕ) (i : J) : a i∈grid a b n := by
  apply (mem_grid ..).mpr
  exact ⟨i,0,by simp [edge]⟩
theorem grid_last (a b : J→Plane) (n : ℕ) (i : J) : b i∈grid a b n := by
  apply (mem_grid ..).mpr
  refine ⟨i,⟨2^n,Nat.lt_succ_self _⟩,?_⟩
  simp [edge]
theorem grid_nested (a b : J→Plane) (n : ℕ) : grid a b n ⊆ grid a b (n+1) := by
  intro x hx
  obtain ⟨i,k,rfl⟩ := (mem_grid ..).mp hx
  apply (mem_grid ..).mpr
  refine ⟨i,⟨2*k.val,by have h := k.isLt;rw [pow_succ];omega⟩,?_⟩
  congr 1
  push_cast
  rw [pow_succ]
  ring
theorem grid_boundary (a b : J→Plane) (n : ℕ) {x : Plane} (hx : x∈grid a b n) : x∈boundary a b := by
  obtain ⟨i,k,rfl⟩ := (mem_grid ..).mp hx
  apply Set.mem_iUnion.mpr
  refine ⟨i,_,⟨by positivity,?_⟩,rfl⟩
  apply (div_le_one (by positivity)).mpr
  exact_mod_cast Nat.le_of_lt_succ k.isLt

theorem dyadic_mesh (a b : J→Plane) (L : ℝ) (bound : ∀ i,dist (a i) (b i)≤L)
    (n : ℕ) {x : Plane} (hx : x∈boundary a b) : ∃ y∈grid a b n,dist x y≤L/(2:ℝ)^n := by
  obtain ⟨i,t,ht,rfl⟩ := Set.mem_iUnion.mp hx
  let N := (2:ℕ)^n
  have Npos : 0<(N:ℝ) := by dsimp [N];positivity
  let k := ⌊t*N⌋₊
  have kN : k≤N := Nat.floor_le_of_le (mul_le_of_le_one_left Npos.le ht.2)
  let q : Fin (2^n+1) := ⟨k,Nat.lt_succ_of_le kN⟩
  let u := (k:ℝ)/N
  have ncast : (N:ℝ)=(2:ℝ)^n := by simp [N]
  refine ⟨edge (a i) (b i) u,(mem_grid ..).mpr ⟨i,q,by simp [q,u,ncast]⟩,?_⟩
  have low : u≤t := (div_le_iff₀ Npos).mpr (Nat.floor_le (mul_nonneg ht.1 Npos.le))
  have high : t-u≤1/(N:ℝ) := by
    have lt := Nat.lt_floor_add_one (t*N)
    change t-(k:ℝ)/N≤1/N
    rw [sub_le_iff_le_add,←add_div,le_div_iff₀ Npos]
    linarith
  rw [edge_dist,abs_of_nonneg (sub_nonneg.mpr low),←ncast]
  calc _ ≤ (1/(N:ℝ))*L := mul_le_mul high (bound i) dist_nonneg (by positivity)
       _ = _ := by ring
end PolygonEquilibrium
end

section
namespace PolygonEquilibrium
open FullPolygonSphere MeasureTheory FullPolygonStrictEnergy Finset Set Matrix
variable {X ι : Type*} [MeasurableSpace X] [Fintype ι] [Nonempty ι]

theorem cross_error {p q : X→Space ι} (mp : Measurable p) (mq : Measurable q)
    {R S δ : ℝ} (br : ∀ x,‖p x‖≤R) (bs : ∀ x,‖q x‖≤S) (near : ∀ x,dist (p x) (q x)≤δ)
    (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    abs (distEnergy p P Q-distEnergy q P Q)≤2*δ*P.real univ*Q.real univ := by
  let k (f : X→Space ι) (w : X×X) := dist (f w.1) (f w.2)
  let μ := P.prod Q
  have ki (f : X→Space ι) (m : Measurable f) {T : ℝ} (b : ∀ x,‖f x‖≤T) : Integrable (k f) μ :=
    bounded_integral ((m.comp measurable_fst).dist (m.comp measurable_snd)) (fun w => by
      rw [Real.norm_eq_abs,abs_of_nonneg dist_nonneg];exact (dist_le_norm_add_norm ..).trans (add_le_add (b _) (b _)))
  have pt (w : X×X) : abs (k p w-k q w)≤2*δ := by
    exact (dist_dist_dist_le (p _) (p _) (q _) (q _)).trans (by linarith only [near w.1,near w.2])
  change abs ((∫ w,k p w ∂μ)-(∫ w,k q w ∂μ))≤_
  rw [←integral_sub (ki _ mp br) (ki _ mq bs)]
  have h := norm_integral_le_integral_norm (μ:=μ) (fun w => k p w-k q w)
  rw [Real.norm_eq_abs] at h
  apply h.trans
  have b := integral_mono ((ki _ mp br).sub (ki _ mq bs)).norm (integrable_const (μ:=μ) (2*δ)) (fun w => by simpa [Real.norm_eq_abs] using pt w)
  have m : μ.real univ=P.real univ*Q.real univ := by
    simpa [μ] using (measureReal_prod_prod (μ:=P) (ν:=Q) (univ:Set X) univ)
  simpa [m,smul_eq_mul,mul_comm,mul_left_comm,mul_assoc] using b

theorem signed_error {p q : X→Space ι} (mp : Measurable p) (mq : Measurable q)
    {R S δ : ℝ} (br : ∀ x,‖p x‖≤R) (bs : ∀ x,‖q x‖≤S) (near : ∀ x,dist (p x) (q x)≤δ)
    (s : SignedMeasure X) :
    abs (signedEnergy p s-signedEnergy q s)≤2*δ*(s.totalVariation.real univ)^2 := by
  have h (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :=
    abs_le.mp (cross_error mp mq br bs near P Q)
  have e : s.totalVariation.real univ=(plus s).real univ+(minus s).real univ :=
    measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _)
  rw [e,abs_le]
  unfold signedEnergy
  have a := h (plus s) (plus s);have b := h (minus s) (minus s);have c := h (plus s) (minus s)
  constructor <;> linarith only [a.1,a.2,b.1,b.2,c.1,c.2]

variable {J : Type*} [Fintype J] [Nonempty J] [DecidableEq J] [MeasurableSpace J] [MeasurableSingletonClass J]
def cellMass (q : X→J) (P : Measure X) (i : J) := P.real (q ⁻¹' {i})
theorem integral_cells (q : X→J) (mq : Measurable q) (P : Measure X) [IsFiniteMeasure P] (g : J→ℝ) :
    (∫ x,g (q x) ∂P)=∑ i,cellMass q P i*g i := by
  classical
  have h (x : X) : g (q x)=∑ i,(q ⁻¹' {i}).indicator (fun _ => g i) x := by simp [Set.indicator,eq_comm]
  simp_rw [h]
  rw [integral_finsetSum _ fun i _ => (integrable_const (g i)).indicator (mq (measurableSet_singleton _))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_indicator (mq (measurableSet_singleton _)),setIntegral_const,smul_eq_mul]
  rfl

theorem cross_cells (q : X→J) (mq : Measurable q) (p : J→Space ι) (P Q : Measure X)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    distEnergy (p ∘ q) P Q=form (fun i j => dist (p i) (p j)) (cellMass q P) (cellMass q Q) := by
  obtain ⟨R,hr⟩ := (Set.finite_range (fun i => ‖p i‖)).bddAbove
  have br (x : X) : ‖p (q x)‖≤R := hr ⟨q x,rfl⟩
  rw [←(potential_fubini ((measurable_of_countable _).comp mq) br P Q).1]
  unfold distancePotential
  simp only [Function.comp_apply]
  have row (x : X) : (∫ y,dist (p (q x)) (p (q y)) ∂Q)=∑ j,cellMass q Q j*dist (p (q x)) (p j) :=
    integral_cells q mq Q (fun j => dist (p (q x)) (p j))
  simp only [row]
  rw [integral_cells q mq P (fun i => ∑ j,cellMass q Q j * dist (p i) (p j))]
  simp [form,dotProduct,Matrix.mulVec,mul_comm]

theorem signed_cells (q : X→J) (mq : Measurable q) (p : J→Space ι) (s : SignedMeasure X) :
    let w := fun i => s (q ⁻¹' {i})
    signedEnergy (p ∘ q) s=form (fun i j => dist (p i) (p j)) w w ∧ mass w=s univ := by
  classical
  intro w
  have sy : (fun i j => dist (p i) (p j) : Matrix J J ℝ)ᵀ=(fun i j => dist (p i) (p j)) := by
    ext i j;exact dist_comm (p j) (p i)
  have split : w=cellMass q (plus s)-cellMass q (minus s) := funext (fun i => s.apply_eq_posPart_real_sub_negPart_real (mq (measurableSet_singleton i)))
  rw [split]
  constructor
  · simp only [signedEnergy,cross_cells q mq p,form_diff sy]
    ring
  · have total (P : Measure X) [IsFiniteMeasure P] : (∑ i,cellMass q P i)=P.real univ := by
      simpa using (integral_cells q mq P (fun _ => 1)).symm
    simp [mass,Finset.sum_sub_distrib,total,s.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ]
end PolygonEquilibrium
end

section
namespace PolygonEquilibrium
open FullPolygonSphere MeasureTheory FullPolygonStrictEnergy FullPolygonMixture Finset Set Matrix
variable {X J ι : Type*} [Fintype J] [MeasurableSpace X] [Fintype ι] [Nonempty ι]
theorem signed_integral_mix (q : J→ℝ) (m : J→Measure X) [∀ i,IsFiniteMeasure (m i)]
    {f : X→ℝ} (mf : Measurable f) {R : ℝ} (bf : ∀ x,‖f x‖≤R) :
    let s := mixedSigned q m
    (∫ x,f x ∂plus s)-(∫ x,f x ∂minus s)=∑ i,q i*(∫ x,f x ∂m i) := by
  intro s
  let A := mix q m
  let B := mix (fun i => -q i) m
  have balance := jordan_balance A B
  change plus s+B=minus s+A at balance
  have eq := congrArg (fun P : Measure X => ∫ x,f x ∂P) balance
  have fi (P : Measure X) [IsFiniteMeasure P] : Integrable f P := bounded_integral mf bf
  rw [integral_add_measure (fi _) (fi _),integral_add_measure (fi _) (fi _)] at eq
  calc _ = (∫ x,f x ∂A)-(∫ x,f x ∂B) := by linarith only [eq]
       _ = _ := by
         rw [mix_integral _ _ (fun i => fi _),mix_integral _ _ (fun i => fi _),←Finset.sum_sub_distrib]
         exact Finset.sum_congr rfl fun i _ => by rw [←sub_mul,diff_max]

theorem signed_energy_atoms (a : J→X) (q : J→ℝ) {p : X→Space ι} (mp : Measurable p)
    {R : ℝ} (br : ∀ x,‖p x‖≤R) :
    let s := mixedSigned q (fun i => Measure.dirac (a i))
    signedEnergy p s=form (fun i j => dist (p (a i)) (p (a j))) q q ∧ s univ=mass q := by
  intro s
  let f (x : X) := ∑ i,q i * dist (p x) (p (a i))
  have fm : Measurable f := by dsimp [f];fun_prop
  have bound (x : X) : ‖f x‖≤∑ i,abs (q i)*(R+R) := by
    apply (norm_sum_le ..).trans
    apply Finset.sum_le_sum
    intro i _
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg dist_nonneg]
    exact mul_le_mul_of_nonneg_left ((dist_le_norm_add_norm ..).trans (add_le_add (br _) (br _))) (abs_nonneg _)
  have rep (x : X) : signedPotential p s x=f x := by
    rw [signed_mix_potential q _ mp br]
    simp [f,distancePotential,integral_dirac,mp.stronglyMeasurable,(measurable_const.dist mp).stronglyMeasurable]
  have eval (P : Measure X) [IsFiniteMeasure P] : (∫ x,f x ∂P)=distEnergy p P (plus s)-distEnergy p P (minus s) := by
    simp_rw [←rep]
    unfold signedPotential
    rw [integral_sub (potential_fubini mp br _ _).2.1 (potential_fubini mp br _ _).2.1,(potential_fubini mp br _ _).1,(potential_fubini mp br _ _).1]
  have e := signed_integral_mix q (fun i => Measure.dirac (a i)) fm bound
  change (∫ x,f x ∂plus s)-(∫ x,f x ∂minus s)=_ at e
  rw [eval,eval,(potential_fubini mp br (minus s) (plus s)).2.2] at e
  have ef (i : J) : (∫ x,f x ∂Measure.dirac (a i))=f (a i) := integral_dirac' _ _ fm.stronglyMeasurable
  simp_rw [ef] at e
  have val : form (fun i j => dist (p (a i)) (p (a j))) q q = ∑ i,q i*f (a i) := by
    simp only [form,dotProduct,Matrix.mulVec,f,mul_comm]
  exact ⟨by unfold signedEnergy;rw [val];linarith only [e],
    by rw [signed_mix_apply q _ univ MeasurableSet.univ];simp [mass]⟩
end PolygonEquilibrium
end

section
namespace PolygonEquilibrium
open FullPolygonSphere MeasureTheory FullPolygonStrictEnergy FullPolygonMixture Finset Set Matrix
def gridValue (G : Finset Plane) : ℝ := by classical exact finiteValue (distanceMatrix ((↑) : G→Plane))
def Distinct (G : Finset Plane) := ∃ i∈G,∃ j∈G,i≠j

theorem best (G : Finset Plane) (h : Distinct G) :
    IsUnit (distanceMatrix ((↑) : G→Plane)) ∧
    (∃ w : G→ℝ,mass w=1 ∧ form (distanceMatrix ((↑) : G→Plane)) w w=gridValue G) ∧
    (∀ w : G→ℝ,mass w=1 → form (distanceMatrix ((↑) : G→Plane)) w w≤gridValue G) := by
  classical
  obtain ⟨x,hx,y,hy,ne⟩ := h
  haveI : Nonempty G := ⟨⟨x,hx⟩⟩
  obtain ⟨u,m,v,le⟩ := grid_matrix_formula ((↑) : G→Plane) Subtype.val_injective ⟨x,hx⟩ ⟨y,hy⟩ (fun e => ne (congrArg Subtype.val e))
  refine ⟨u,⟨_,m,v⟩,fun w hw => ?_⟩
  by_cases h : w=principalWeight (distanceMatrix ((↑) : G→Plane))
  · exact h ▸ v.le
  · exact (le w hw h).le

theorem selector {X : Type*} [MeasurableSpace X] (p : X→Plane) (mp : Measurable p) (G : Finset Plane)
    [Nonempty G] : ∃ q : X→G,Measurable q ∧ ∀ x (y : G),dist (p x) (q x).val≤dist (p x) y.val := by
  classical
  let e := Fintype.equivFin G
  let N := Fintype.card G
  have hn : 0<N := Fintype.card_pos
  let v (k : ℕ) : G := e.symm ⟨k%N,Nat.mod_lt _ hn⟩
  let point (k : ℕ) := (v k).val
  let q (x : X) := v (SimpleFunc.nearestPtInd point N (p x))
  refine ⟨q,(measurable_of_countable v).comp ((SimpleFunc.nearestPtInd point N).measurable.comp mp),?_⟩
  intro x y
  let k := (e y).val
  have hk : k<N := (e y).isLt
  have vy : v k=y := by simpa [v,k,Nat.mod_eq_of_lt hk] using e.symm_apply_apply y
  have b := SimpleFunc.edist_nearestPt_le point (p x) hk.le
  have h := ENNReal.toReal_mono (edist_ne_top _ _) b
  rw [←dist_edist,←dist_edist] at h
  change dist (q x).val (p x)≤dist (v k).val (p x) at h
  simpa [vy,dist_comm] using h

theorem competitor_bound {X : Type*} [MeasurableSpace X] (p : X→Plane) (mp : Measurable p)
    {R δ : ℝ} (br : ∀ x,‖p x‖≤R) (G : Finset Plane) (hg : Distinct G)
    (net : ∀ x,∃ y∈G,dist (p x) y≤δ) (s : SignedMeasure X) (m : s univ=1) :
    signedEnergy p s≤gridValue G+2*δ*(s.totalVariation.real univ)^2 := by
  classical
  obtain ⟨i,hi,j,hj,nj⟩ := hg
  haveI : Nonempty G := ⟨⟨i,hi⟩⟩
  obtain ⟨q,mq,near⟩ := selector p mp G
  have b (x : X) : dist (p x) (q x).val≤δ := by
    obtain ⟨y,hy,by'⟩ := net x
    exact (near x ⟨y,hy⟩).trans by'
  obtain ⟨S,bs⟩ := (G.finite_toSet.image (norm : Plane→ℝ)).bddAbove
  let site (i : G) := i.val
  have err := signed_error mp (measurable_subtype_coe.comp mq) br
    (fun x => bs ⟨(q x).val,(q x).property,rfl⟩) b s
  obtain ⟨energy,mass⟩ := signed_cells q mq site s
  have h := (best G ⟨i,hi,j,hj,nj⟩).2.2 _ (mass.trans m)
  have upper := (abs_le.mp err).2
  change signedEnergy p s-signedEnergy (site ∘ q) s≤_ at upper
  rw [energy] at upper
  change form (fun i j => dist (site i) (site j)) (fun i => s (q ⁻¹' {i})) (fun i => s (q ⁻¹' {i}))≤gridValue G at h
  linarith only [upper,h]

theorem grid_realized {X : Type*} [MeasurableSpace X] (p : X→Plane) (mp : Measurable p)
    {R : ℝ} (br : ∀ x,‖p x‖≤R) (G : Finset Plane) (hg : Distinct G)
    (inside : ∀ i : G,∃ x,p x=i.val) :
    ∃ s : SignedMeasure X,s univ=1 ∧ signedEnergy p s=gridValue G := by
  classical
  choose a ha using inside
  obtain ⟨w,m,v⟩ := (best G hg).2.1
  obtain ⟨eq,ms⟩ := signed_energy_atoms a w mp br
  refine ⟨_,ms.trans m,?_⟩
  rw [eq]
  have ev : (fun i j => dist (p (a i)) (p (a j)) : Matrix G G ℝ)=distanceMatrix ((↑) : G→Plane) := by
    ext i j;rw [ha,ha];rfl
  rw [ev]
  exact v

theorem gridValue_mono {G H : Finset Plane} (hg : Distinct G) (hh : Distinct H) (sub : G⊆H) :
    gridValue G≤gridValue H := by
  classical
  let p (i : G) := i.val
  obtain ⟨R,b⟩ := (G.finite_toSet.image (norm : Plane→ℝ)).bddAbove
  have br (i : G) : ‖p i‖≤R := b ⟨i.val,i.property,rfl⟩
  obtain ⟨s,ms,es⟩ := grid_realized p measurable_subtype_coe br G hg (fun i => ⟨i,rfl⟩)
  have h := competitor_bound p measurable_subtype_coe br H hh (δ:=0) (fun x => ⟨x.val,sub x.property,(dist_self _).le⟩) s ms
  simpa only [es,mul_zero,zero_mul,add_zero] using h
end PolygonEquilibrium
end

section
namespace PolygonEquilibrium
open FullPolygonSphere MeasureTheory FullPolygonStrictEnergy Set
variable {X ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace X]

theorem bounded_energies {p : X→Space ι} (mp : Measurable p) {R : ℝ} (br : ∀ x,‖p x‖≤R)
    (e : Sphere ι) : ∃ C,∀ s : SignedMeasure X,s univ=1 → signedEnergy p s≤C := by
  let μ := sliceMeasure ι R
  let b := halfspace p
  let k := projectionMean e.val
  have kp : 0<k := projectionMean_pos e
  refine ⟨(μ.real univ/2)/k,?_⟩
  intro s m
  let f (A B : Measure X) (z : slices ι) :=
    expectation b A z*B.real univ+A.real univ*expectation b B z-2*expectation b A z*expectation b B z
  have hb := measurable_halfspace mp
  have bit := halfspace_bit p
  have scale (A B : Measure X) [IsFiniteMeasure A] [IsFiniteMeasure B] :
      k*distEnergy p A B=∫ z,f A B z ∂μ := by
    rw [←show pairEnergy (cutDistance μ b) A B=k*distEnergy p A B by
      unfold pairEnergy distEnergy
      change (∫ w : X×X,cutDistance μ b w.1 w.2 ∂A.prod B)=_
      simp_rw [show ∀ x y,cutDistance μ b x y=k*dist (p x) (p y) from slice_distance br e]
      rw [integral_const_mul];rfl]
    exact cut_pair_energy μ hb bit A B
  have bd (P : Measure X) [IsFiniteMeasure P] (z : slices ι) : ‖expectation b P z‖≤P.real univ := by
    rw [Real.norm_eq_abs,abs_of_nonneg (expected_bounds hb bit P z).1]
    exact (expected_bounds hb bit P z).2
  have meas (P : Measure X) [IsFiniteMeasure P] : Measurable (expectation b P) :=
    hb.stronglyMeasurable.integral_prod_right.measurable
  have it (P : Measure X) [IsFiniteMeasure P] := bounded_integral (ν:=μ) (meas P) (bd P)
  have fi (A B : Measure X) [IsFiniteMeasure A] [IsFiniteMeasure B] : Integrable (f A B) μ := by
    have y := (it B).bdd_mul (meas A).aestronglyMeasurable (.of_forall (bd A))
    have h : Integrable (fun z => expectation b A z*B.real univ+A.real univ*expectation b B z-2*(expectation b A z*expectation b B z)) μ := (((it A).mul_const (B.real univ)).add ((it B).const_mul (A.real univ))).sub (y.const_mul 2)
    simpa only [f,mul_assoc] using h
  let A := plus s
  let B := minus s
  have sm : A.real univ-B.real univ=1 := (s.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ).symm.trans m
  have point (z : slices ι) : f A A z+f B B z-2*f A B z≤1/2 := by
    dsimp only [f]
    nlinarith only [sq_nonneg (expectation b A z-expectation b B z-1/2),
      congrArg (fun r : ℝ => r*(2*expectation b A z)) sm,congrArg (fun r : ℝ => r*(2*expectation b B z)) sm]
  have h := integral_mono (((fi A A).add (fi B B)).sub ((fi A B).const_mul 2)) (integrable_const (μ:=μ) (1/2:ℝ)) point
  simp only [Pi.sub_apply,Pi.add_apply] at h
  erw [integral_sub ((fi A A).add (fi B B)) ((fi A B).const_mul 2),integral_add (fi A A) (fi B B),integral_const_mul,←scale,←scale,←scale,integral_const,smul_eq_mul] at h
  apply (le_div_iff₀ kp).mpr
  change (distEnergy p A A+distEnergy p B B-2*distEnergy p A B)*k≤_
  linarith only [h]
end PolygonEquilibrium
end

section
namespace PolygonEquilibrium
open FullPolygonSphere MeasureTheory FullPolygonStrictEnergy Finset Set Filter
open scoped Topology
variable {J : Type*} [Fintype J] [Nonempty J]
def boundaryValues (a b : J→Plane) : Set ℝ :=
  {u | ∃ s : SignedMeasure (boundary a b),s univ=1 ∧ signedEnergy ((↑) : boundary a b→Plane) s=u}
def supremum (a b : J→Plane) := sSup (boundaryValues a b)
def longest (a b : J→Plane) := Finset.univ.sup' Finset.univ_nonempty (fun i => dist (a i) (b i))
def subdivisionValue (a b : J→Plane) (n : ℕ) := gridValue (grid a b n)

theorem boundary_norm_bound (a b : J→Plane) : ∃ R:ℝ,∀ x : boundary a b,‖x.val‖≤R := by
  obtain ⟨R,h⟩ := ((boundary_compact a b).image continuous_norm).bddAbove
  exact ⟨R,fun x => h ⟨x,x.property,rfl⟩⟩
theorem nondegenerate_grid (a b : J→Plane) (h : ∃ i,a i≠b i) (n : ℕ) : Distinct (grid a b n) := by
  obtain ⟨i,ne⟩ := h
  exact ⟨a i,grid_zero ..,b i,grid_last ..,ne⟩

theorem dyadic_bound (a b : J→Plane) (h : ∃ i,a i≠b i) (s : SignedMeasure (boundary a b)) (m : s univ=1) (n : ℕ) :
    signedEnergy ((↑) : boundary a b→Plane) s≤subdivisionValue a b n+2*longest a b*(s.totalVariation.real univ)^2/(2:ℝ)^n := by
  obtain ⟨R,br⟩ := boundary_norm_bound a b
  have le (i : J) : dist (a i) (b i)≤longest a b := Finset.le_sup' (fun j => dist (a j) (b j)) (Finset.mem_univ i)
  have bound := competitor_bound ((↑) : boundary a b→Plane) measurable_subtype_coe br _ (nondegenerate_grid a b h n)
    (fun x => dyadic_mesh a b (longest a b) le n x.property) s m
  dsimp only [subdivisionValue]
  convert bound using 1 <;> ring

theorem dyadic_realized (a b : J→Plane) (h : ∃ i,a i≠b i) (n : ℕ) :
    subdivisionValue a b n∈boundaryValues a b := by
  obtain ⟨R,br⟩ := boundary_norm_bound a b
  exact grid_realized ((↑) : boundary a b→Plane) measurable_subtype_coe br _ (nondegenerate_grid a b h n)
    (fun i => ⟨⟨i.val,grid_boundary a b n i.property⟩,rfl⟩)

theorem boundaryValues_bdd (a b : J→Plane) : BddAbove (boundaryValues a b) := by
  obtain ⟨R,br⟩ := boundary_norm_bound a b
  obtain ⟨e,he⟩ := (NormedSpace.sphere_nonempty (E:=Plane) (x:=0)).mpr (zero_le_one : (0:ℝ)≤1)
  obtain ⟨C,h⟩ := bounded_energies measurable_subtype_coe br ⟨e,he⟩
  exact ⟨C,fun _ ⟨s,m,eq⟩ => eq ▸ h s m⟩

/-- Exact recovery of the supremum over all signed Borel measures by
nested finite distance matrices on the dyadic subdivisions of the edges. -/
theorem dyadic_series (a b : J→Plane) (h : ∃ i,a i≠b i) :
    let m := subdivisionValue a b
    Monotone m ∧ Tendsto m atTop (𝓝 (supremum a b)) ∧
    HasSum (fun n => m (n+1)-m n) (supremum a b-m 0) ∧
    supremum a b=m 0+(∑' n,(m (n+1)-m n)) := by
  intro m
  have mono : Monotone m := monotone_nat_of_le_succ (fun n =>
    gridValue_mono (nondegenerate_grid a b h n) (nondegenerate_grid a b h _) (grid_nested a b n))
  have bd := boundaryValues_bdd a b
  have ub (n : ℕ) : m n≤supremum a b := le_csSup bd (dyadic_realized a b h n)
  have bm : BddAbove (Set.range m) := ⟨_,fun _ ⟨n,hn⟩ => hn ▸ ub n⟩
  have lim := tendsto_atTop_ciSup mono bm
  have lower : supremum a b≤⨆ n,m n := by
    apply csSup_le (s:=boundaryValues a b) ⟨_,dyadic_realized a b h 0⟩
    rintro _ ⟨s,ms,rfl⟩
    let C := 2*longest a b*(s.totalVariation.real univ)^2
    have zero : Tendsto (fun n : ℕ => C/(2:ℝ)^n) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv,←inv_pow,mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤2⁻¹) (by norm_num : (2:ℝ)⁻¹<1)).const_mul C
    have l := lim.add zero
    rw [add_zero] at l
    exact ge_of_tendsto l (.of_forall (fun n => dyadic_bound a b h s ms n))
  have eq := le_antisymm (ciSup_le ub) lower
  rw [eq] at lim
  have hs : HasSum (fun n => m (n+1)-m n) (supremum a b-m 0) := by
    apply (hasSum_iff_tendsto_nat_of_nonneg (fun i => sub_nonneg.mpr (mono (Nat.le_succ i))) _).mpr
    simpa only [Finset.sum_range_sub] using lim.sub_const (m 0)
  exact ⟨mono,lim,hs,by rw [hs.tsum_eq];ring⟩

/-- The manuscript's geometric tail constant for any signed measure
that attains the supremum. -/
theorem geometric_tail (a b : J→Plane) (h : ∃ i,a i≠b i) (s : SignedMeasure (boundary a b))
    (ms : s univ=1) (attains : signedEnergy ((↑) : boundary a b→Plane) s=supremum a b) (n : ℕ) :
    0≤supremum a b-subdivisionValue a b n ∧
    supremum a b-subdivisionValue a b n≤2*longest a b*(s.totalVariation.real univ)^2/(2:ℝ)^n := by
  exact ⟨sub_nonneg.mpr (le_csSup (boundaryValues_bdd a b) (dyadic_realized a b h n)),
    by have t := dyadic_bound a b h s ms n;rw [attains] at t;linarith⟩
end PolygonEquilibrium
end

section
namespace PolygonEquilibrium
open FullPolygonSphere MeasureTheory FullPolygonStrictEnergy FullPolygonMixture Set Filter
open scoped Topology NNReal
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] [CompactSpace X]

theorem weak_limit {I : Type*} (U : Ultrafilter I) (A : I→FiniteMeasure X) (C : ℝ≥0)
    (b : ∀ n,(A n).mass≤C) :
    ∃ P : FiniteMeasure X,∀ g : X→ℝ,Continuous g →
      Tendsto (fun n => ∫ x,g x ∂(A n : Measure X)) (U:Filter I) (𝓝 (∫ x,g x ∂(P:Measure X))) := by
  let K : Set (FiniteMeasure X) := {μ | μ.mass≤C}
  have ck : IsCompact K := isCompact_setOfPred_finiteMeasure_le_of_compactSpace X C
  have hk : K∈U.map A := by change {i | (A i).mass≤C}∈(U:Filter I);exact Filter.Eventually.of_forall b
  obtain ⟨P,_,lim⟩ := ck.ultrafilter_le_nhds' (U.map A) hk
  have conv : Tendsto A (U:Filter I) (𝓝 P) := lim
  refine ⟨P,fun g hg => ?_⟩
  exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp conv (BoundedContinuousFunction.mkOfCompact ⟨g,hg⟩)

theorem potential_of_difference {p : X→Plane} (mp : Measurable p) {R : ℝ} (br : ∀ x,‖p x‖≤R)
    (A B : Measure X) [IsFiniteMeasure A] [IsFiniteMeasure B] (x : X) :
    signedPotential p (A.toSignedMeasure-B.toSignedMeasure) x=distancePotential p A x-distancePotential p B x := by
  let s := A.toSignedMeasure-B.toSignedMeasure
  have b := jordan_balance A B
  change plus s+B=minus s+A at b
  have h := congrArg (fun μ => ∫ y,dist (p x) (p y) ∂μ) b
  rw [integral_add_measure (dist_integrable mp br _ x) (dist_integrable mp br _ x),integral_add_measure (dist_integrable mp br _ x) (dist_integrable mp br _ x)] at h
  change distancePotential p (plus s) x+distancePotential p B x=distancePotential p (minus s) x+distancePotential p A x at h
  change distancePotential p (plus s) x-distancePotential p (minus s) x=_
  linarith only [h]

theorem weak_equilibrium (p : X→Plane) (cp : Continuous p) {R : ℝ} (br : ∀ x,‖p x‖≤R)
    (A B : ℕ→FiniteMeasure X) (C : ℝ≥0) (ba : ∀ n,(A n).mass≤C) (bb : ∀ n,(B n).mass≤C)
    {d c : ℝ} (ms : Tendsto (fun n => (A n : Measure X).real univ-(B n : Measure X).real univ) atTop (𝓝 d))
    (near : ∀ x,Tendsto (fun n => distancePotential p (A n) x-distancePotential p (B n) x) atTop (𝓝 c)) :
    ∃ s : SignedMeasure X,s univ=d ∧ ∀ x,signedPotential p s x=c := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨P,wp⟩ := weak_limit U A C ba
  obtain ⟨Q,wq⟩ := weak_limit U B C bb
  let s := (P:Measure X).toSignedMeasure-(Q:Measure X).toSignedMeasure
  have m := (wp (fun _ => 1) continuous_const).sub (wq (fun _ => 1) continuous_const)
  have lim : Tendsto (fun n => (A n : Measure X).real univ-(B n : Measure X).real univ) (U:Filter ℕ)
      (𝓝 ((P:Measure X).real univ-(Q:Measure X).real univ)) := by simpa using m
  have mass := tendsto_nhds_unique lim (ms.mono_left (Ultrafilter.of_le _))
  refine ⟨s,by simpa [s,VectorMeasure.sub_apply,Measure.toSignedMeasure_apply_measurable MeasurableSet.univ] using mass,?_⟩
  intro x
  rw [show s=(P:Measure X).toSignedMeasure-(Q:Measure X).toSignedMeasure from rfl,potential_of_difference cp.measurable br]
  have v := (wp (fun y => dist (p x) (p y)) (continuous_const.dist cp)).sub (wq (fun y => dist (p x) (p y)) (continuous_const.dist cp))
  exact tendsto_nhds_unique v ((near x).mono_left (Ultrafilter.of_le _))
end PolygonEquilibrium
end

section
namespace PolygonEquilibrium
open FullPolygonSphere MeasureTheory FullPolygonStrictEnergy FullPolygonMixture Set Filter Metric
open scoped Topology NNReal
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] [CompactSpace X]
theorem null_measures_equal {p : X→Plane} (me : MeasurableEmbedding p) {R : ℝ} (br : ∀ x,‖p x‖≤R)
    (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] (m : P.real univ=Q.real univ)
    {c : ℝ} (const : ∀ x,distancePotential p P x-distancePotential p Q x=c) : P=Q := by
  by_contra ne
  obtain ⟨e,he⟩ := (NormedSpace.sphere_nonempty (E:=Plane) (x:=0)).mpr (zero_le_one : (0:ℝ)≤1)
  have strict := chordal_strict me br ⟨e,he⟩ P Q m ne
  change 0<2*distEnergy p P Q-distEnergy p P P-distEnergy p Q Q at strict
  have val (A : Measure X) [IsFiniteMeasure A] : distEnergy p A P-distEnergy p A Q=A.real univ*c := by
    have h := congrArg (fun f : X→ℝ => ∫ x,f x ∂A) (funext const)
    rw [integral_sub (potential_fubini me.measurable br A P).2.1 (potential_fubini me.measurable br A Q).2.1,
      (potential_fubini me.measurable br A P).1,(potential_fubini me.measurable br A Q).1,integral_const] at h
    exact h
  have a := val P;have b := val Q
  rw [m] at a
  rw [(potential_fubini me.measurable br Q P).2.2] at b
  linarith only [strict,a,b]

/-- A bounded sequence of signed charges whose masses and potential
oscillations tend to zero vanishes weakly on the compact embedded set. -/
theorem null_tests {p : X→Plane} (cp : Continuous p) (me : MeasurableEmbedding p) {R : ℝ} (br : ∀ x,‖p x‖≤R) (z : X)
    (A B : ℕ→FiniteMeasure X) (C : ℝ≥0) (ba : ∀ n,(A n).mass≤C) (bb : ∀ n,(B n).mass≤C)
    (ms : Tendsto (fun n => (A n : Measure X).real univ-(B n : Measure X).real univ) atTop (𝓝 0))
    (osc : ∀ x,Tendsto (fun n => (distancePotential p (A n) x-distancePotential p (B n) x)-
      (distancePotential p (A n) z-distancePotential p (B n) z)) atTop (𝓝 0)) (g : X→ℝ) (hg : Continuous g) :
    Tendsto (fun n => (∫ x,g x ∂(A n : Measure X))-(∫ x,g x ∂(B n : Measure X))) atTop (𝓝 0) := by
  apply (tendsto_iff_ultrafilter ..).mpr
  intro U hu
  obtain ⟨P,wp⟩ := weak_limit U A C ba
  obtain ⟨Q,wq⟩ := weak_limit U B C bb
  have m := (wp (fun _ => 1) continuous_const).sub (wq (fun _ => 1) continuous_const)
  have lim : Tendsto (fun n => (A n : Measure X).real univ-(B n : Measure X).real univ) (U:Filter ℕ)
      (𝓝 ((P:Measure X).real univ-(Q:Measure X).real univ)) := by simpa using m
  have mass := sub_eq_zero.mp (tendsto_nhds_unique lim (ms.mono_left hu))
  have ll (x : X) : Tendsto (fun n => distancePotential p (A n) x-distancePotential p (B n) x)
      (U:Filter ℕ) (𝓝 (distancePotential p P x-distancePotential p Q x)) :=
    (wp (fun y => dist (p x) (p y)) (continuous_const.dist cp)).sub (wq (fun y => dist (p x) (p y)) (continuous_const.dist cp))
  have eq := null_measures_equal me br P Q mass (fun x =>
    sub_eq_zero.mp (tendsto_nhds_unique ((ll x).sub (ll z)) ((osc x).mono_left hu)))
  have h := (wp g hg).sub (wq g hg)
  rwa [eq,sub_self] at h
end PolygonEquilibrium
end

section
namespace PolygonEquilibrium
open Set Filter Metric Finset MeasureTheory
open scoped Topology
variable {X T : Type*} [PseudoMetricSpace X] [CompactSpace X] [PseudoMetricSpace T] [CompactSpace T]
variable {I : ℕ→Type*} [∀ n,Fintype (I n)]
def evaluate (p : (n : ℕ)→I n→X) (w : (n : ℕ)→I n→ℝ) (n : ℕ) (g : X→ℝ) :=
  ∑ i,w n i*g (p n i)
theorem eval_bound (p : (n : ℕ)→I n→X) (w : (n : ℕ)→I n→ℝ) (n : ℕ) {g : X→ℝ}
    {A : ℝ} (hb : ∀ x,abs (g x)≤A) : abs (evaluate p w n g)≤(∑ i,abs (w n i))*A := by
  unfold evaluate
  rw [Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  exact Finset.sum_le_sum (fun i _ => (abs_mul ..).le.trans (mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)))
theorem eval_sub (p : (n : ℕ)→I n→X) (w : (n : ℕ)→I n→ℝ) (n : ℕ) (f g : X→ℝ) :
    evaluate p w n (fun x => f x-g x)=evaluate p w n f-evaluate p w n g := by
  simp [evaluate,mul_sub,Finset.sum_sub_distrib]

/-- Uniform weak convergence on any jointly continuous compact family of tests. -/
theorem uniform_tests (p : (n : ℕ)→I n→X) (w : (n : ℕ)→I n→ℝ) (tv : ∀ n,(∑ i,abs (w n i))≤1)
    (weak : ∀ g : X→ℝ,Continuous g → Tendsto (fun n => evaluate p w n g) atTop (𝓝 0))
    (K : T→X→ℝ) (ck : Continuous (Function.uncurry K)) {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ n in atTop,∀ t,abs (evaluate p w n (K t))≤ε := by
  have eps : 0<ε/2 := half_pos ep
  obtain ⟨δ,dp,d⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous ck) (ε/2) eps
  obtain ⟨F,_,ff,cover⟩ := (isCompact_univ (X:=T)).finite_cover_balls dp
  have event : ∀ᶠ n in atTop,∀ t∈F,abs (evaluate p w n (K t))<ε/2 := by
    apply ff.eventually_all.mpr
    intro t _
    have ct : Continuous (K t) := ck.comp (continuous_const.prodMk continuous_id)
    simpa only [Real.dist_eq,sub_zero] using (Metric.tendsto_nhds.mp (weak (K t) ct) (ε/2) eps)
  filter_upwards [event] with n hn
  intro t
  obtain ⟨u,hu⟩ := Set.mem_iUnion.mp (cover (Set.mem_univ t))
  obtain ⟨uf,du⟩ := Set.mem_iUnion.mp hu
  have bd (x : X) : abs (K t x-K u x)≤ε/2 := by
    have close : dist (t,x) (u,x)<δ := by simpa [Prod.dist_eq] using (show dist t u<δ from du)
    exact (d close).le
  have le := eval_bound p w n bd
  rw [eval_sub] at le
  have le' := le.trans (mul_le_mul_of_nonneg_right (tv n) eps.le)
  have h := abs_add_le (evaluate p w n (K t)-evaluate p w n (K u)) (evaluate p w n (K u))
  rw [sub_add_cancel] at h
  linarith only [h,le',hn u uf]
end PolygonEquilibrium
end

section
namespace PolygonEquilibrium
open FullPolygonSphere MeasureTheory FullPolygonStrictEnergy FullPolygonMixture Set Filter Finset
open scoped Topology NNReal
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] [CompactSpace X]
variable {I : ℕ→Type*} [∀ n,Fintype (I n)]
def charges (p : (n : ℕ)→I n→X) (w : (n : ℕ)→I n→ℝ) (n : ℕ) : FiniteMeasure X :=
  ⟨mix (w n) (fun i => Measure.dirac (p n i)),inferInstance⟩
theorem charges_test (p : (n : ℕ)→I n→X) (w : (n : ℕ)→I n→ℝ) (n : ℕ) {g : X→ℝ} (hg : Measurable g) :
    (∫ x,g x ∂(charges p w n : Measure X))=∑ i,max (w n i) 0*g (p n i) := by
  have eq := mix_integral (w n) (fun i => Measure.dirac (p n i)) (f:=g) (fun i => integrable_dirac (by simp))
  change (∫ x,g x ∂mix (w n) (fun i => Measure.dirac (p n i)))=_
  simpa only [integral_dirac' _ _ hg.stronglyMeasurable] using eq
theorem charges_difference (p : (n : ℕ)→I n→X) (w : (n : ℕ)→I n→ℝ) (n : ℕ) {g : X→ℝ} (hg : Measurable g) :
    (∫ x,g x ∂(charges p w n : Measure X))-(∫ x,g x ∂(charges p (fun k i => -w k i) n : Measure X))=
      ∑ i,w n i*g (p n i) := by
  rw [charges_test _ _ _ hg,charges_test _ _ _ hg,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [←sub_mul,diff_max]
theorem charges_mass_bound (p : (n : ℕ)→I n→X) (w : (n : ℕ)→I n→ℝ) (n : ℕ) :
    ((charges p w n).mass:ℝ)≤∑ i,abs (w n i) := by
  have m := charges_test p w n (g:=fun _ => 1) measurable_const
  simp only [integral_const,smul_eq_mul,mul_one] at m
  change (charges p w n : Measure X).real univ≤_
  rw [m]
  exact Finset.sum_le_sum (fun i _ => max_le (le_abs_self _) (abs_nonneg _))

theorem atomic_weak_null {f : X→Plane} (cf : Continuous f) (me : MeasurableEmbedding f) {R : ℝ} (br : ∀ x,‖f x‖≤R) (z : X)
    (p : (n : ℕ)→I n→X) (w : (n : ℕ)→I n→ℝ) (tv : ∀ n,(∑ i,abs (w n i))≤1)
    (mass : Tendsto (fun n => ∑ i,w n i) atTop (𝓝 0))
    (osc : ∀ x,Tendsto (fun n => (∑ i,w n i*dist (f x) (f (p n i)))-(∑ i,w n i*dist (f z) (f (p n i)))) atTop (𝓝 0)) :
    ∀ g : X→ℝ,Continuous g → Tendsto (fun n => ∑ i,w n i*g (p n i)) atTop (𝓝 0) := by
  let A n := charges p w n
  let B n := charges p (fun k i => -w k i) n
  have ba (n : ℕ) : (A n).mass≤1 := NNReal.coe_le_coe.mp ((charges_mass_bound p w n).trans (tv n))
  have bb (n : ℕ) : (B n).mass≤1 := by
    apply NNReal.coe_le_coe.mp
    apply (charges_mass_bound _ _ _).trans
    simpa using tv n
  have m (n : ℕ) : (A n : Measure X).real univ-(B n : Measure X).real univ=∑ i,w n i := by
    simpa using charges_difference p w n (g:=fun _ => 1) measurable_const
  have pot (x : X) (n : ℕ) : distancePotential f (A n) x-distancePotential f (B n) x=∑ i,w n i*dist (f x) (f (p n i)) :=
    charges_difference p w n (g:=fun y => dist (f x) (f y)) (measurable_const.dist cf.measurable)
  intro g cg
  have weak := null_tests cf me br z A B 1 ba bb (by simpa only [m] using mass) (fun x => by simpa only [pot] using osc x) g cg
  simpa only [A,B,charges_difference p w _ cg.measurable] using weak
end PolygonEquilibrium
end

section
namespace PolygonEquilibrium
open FullPolygonSphere MeasureTheory FullPolygonStrictEnergy FullPolygonMixture Finset Set Filter Matrix
open scoped Topology NNReal
variable {J : Type*} [Fintype J] [Nonempty J]
def siteWeight (G : Finset Plane) : G→ℝ := by classical exact principalWeight (distanceMatrix ((↑) : G→Plane))
def weightVariation (G : Finset Plane) := ∑ i,abs (siteWeight G i)
def sitePotential (G : Finset Plane) (x : Plane) := ∑ i,siteWeight G i*dist x i.val
theorem basic_weights (G : Finset Plane) (hg : Distinct G) :
    mass (siteWeight G)=1 ∧ (∀ i : G,sitePotential G i.val=gridValue G) := by
  classical
  obtain ⟨x,hx,y,hy,ne⟩ := hg
  haveI : Nonempty G := ⟨⟨x,hx⟩⟩
  let D := distanceMatrix ((↑) : G→Plane)
  obtain ⟨unit,m,_,_⟩ := grid_matrix_formula ((↑) : G→Plane) Subtype.val_injective ⟨x,hx⟩ ⟨y,hy⟩ (fun e => ne (congrArg Subtype.val e))
  refine ⟨m,fun i => ?_⟩
  have e : D *ᵥ (D⁻¹ *ᵥ 1)=1 := by rw [mulVec_mulVec,D.mul_nonsing_inv (D.isUnit_iff_isUnit_det.mp unit),one_mulVec]
  have row : D *ᵥ principalWeight D=fun _ => finiteValue D := by
    rw [principalWeight,Matrix.mulVec_smul,e];ext;simp
  have at_i := congrFun row i
  change (∑ j,dist i.val j.val*siteWeight G j)=gridValue G at at_i
  simpa only [sitePotential,mul_comm] using at_i

theorem weight_lipschitz (G : Finset Plane) (x y : Plane) :
    abs (sitePotential G x-sitePotential G y)≤weightVariation G*dist x y := by
  unfold sitePotential weightVariation
  rw [←Finset.sum_sub_distrib,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro i _
  rw [←mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_dist_sub_le x y i.val) (abs_nonneg _)

def siteIn (a b : J→Plane) (n : ℕ) (i : grid a b n) : boundary a b :=
  ⟨i.val,grid_boundary a b n i.property⟩
def siteMixture (a b : J→Plane) (n : ℕ) (sgn : ℝ) : FiniteMeasure (boundary a b) :=
  ⟨mix (fun i => sgn*siteWeight (grid a b n) i) (fun i => Measure.dirac (siteIn a b n i)),inferInstance⟩

theorem mixture_integrates (a b : J→Plane) (n : ℕ) (c : ℝ) {g : boundary a b→ℝ} (mg : Measurable g) :
    (∫ x,g x ∂(siteMixture a b n c : Measure (boundary a b)))=
      ∑ i,max (c*siteWeight (grid a b n) i) 0*g (siteIn a b n i) := by
  apply (mix_integral _ _ (fun i => integrable_dirac (by simp) : ∀ i,Integrable g (Measure.dirac (siteIn a b n i)))).trans
  simp [integral_dirac,mg.stronglyMeasurable]

theorem mixture_signed_integral (a b : J→Plane) (n : ℕ) {g : boundary a b→ℝ} (mg : Measurable g) :
    (∫ x,g x ∂(siteMixture a b n 1 : Measure (boundary a b)))-
     (∫ x,g x ∂(siteMixture a b n (-1) : Measure (boundary a b)))=
      ∑ i,siteWeight (grid a b n) i*g (siteIn a b n i) := by
  rw [mixture_integrates a b n 1 mg,mixture_integrates a b n (-1) mg,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [←sub_mul,one_mul,neg_one_mul,diff_max]

theorem mixture_bound (a b : J→Plane) (n : ℕ) (c : ℝ) (hc : |c|=1) :
    ((siteMixture a b n c).mass:ℝ)≤weightVariation (grid a b n) := by
  have h := mixture_integrates a b n c (g:=fun _ => 1) measurable_const
  simp only [integral_const,smul_eq_mul,mul_one] at h
  change (siteMixture a b n c : Measure (boundary a b)).real univ≤_
  rw [h]
  apply Finset.sum_le_sum
  intro i _
  exact max_le ((le_abs_self _).trans_eq (by rw [abs_mul,hc,one_mul])) (abs_nonneg _)

theorem variation_attainment (a b : J→Plane) (h : ∃ i,a i≠b i) (C : ℝ≥0)
    (bounded : ∀ n,weightVariation (grid a b n)≤(C:ℝ)) :
    ∃ s : SignedMeasure (boundary a b),s univ=1 ∧
      (∀ x,signedPotential ((↑) : boundary a b→Plane) s x=supremum a b) ∧
      (∀ t : SignedMeasure (boundary a b),t univ=1 → t≠s →
        signedEnergy ((↑) : boundary a b→Plane) t<signedEnergy ((↑) : boundary a b→Plane) s) := by
  let K := boundary a b
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp (boundary_compact a b)
  obtain ⟨R,br⟩ := boundary_norm_bound a b
  let A n := siteMixture a b n 1
  let B n := siteMixture a b n (-1)
  have ba (n : ℕ) : (A n).mass≤C := by exact_mod_cast (mixture_bound a b n _ (abs_one (α:=ℝ))).trans (bounded n)
  have bb (n : ℕ) : (B n).mass≤C := by apply NNReal.coe_le_coe.mp;exact (mixture_bound a b n _ (by norm_num : |(-1:ℝ)|=1)).trans (bounded n)
  have m (n : ℕ) : (A n : Measure K).real univ-(B n : Measure K).real univ=1 := by
    have eq := mixture_signed_integral a b n (g:=fun _ => 1) measurable_const
    simp only [integral_const,smul_eq_mul,mul_one] at eq
    exact eq.trans (basic_weights _ (nondegenerate_grid a b h n)).1
  have val := (dyadic_series a b h).2.1
  have near (x : K) (n : ℕ) : abs (sitePotential (grid a b n) x.val-subdivisionValue a b n)≤(C:ℝ)*(longest a b/(2:ℝ)^n) := by
    obtain ⟨y,hy,d⟩ := dyadic_mesh a b (longest a b) (fun i => Finset.le_sup' (fun j => dist (a j) (b j)) (Finset.mem_univ i)) n x.property
    rw [show subdivisionValue a b n=sitePotential (grid a b n) y from ((basic_weights _ (nondegenerate_grid a b h n)).2 ⟨y,hy⟩).symm]
    exact (weight_lipschitz _ _ _).trans (mul_le_mul (bounded n) d dist_nonneg C.property)
  have lim (x : K) : Tendsto (fun n => distancePotential ((↑) : K→Plane) (A n) x-distancePotential ((↑) : K→Plane) (B n) x) atTop (𝓝 (supremum a b)) := by
    have eq (n : ℕ) : distancePotential ((↑) : K→Plane) (A n) x-distancePotential ((↑) : K→Plane) (B n) x=sitePotential (grid a b n) x.val :=
      mixture_signed_integral a b n (g:=fun y => dist x.val y.val) (measurable_const.dist measurable_subtype_coe)
    simp only [eq]
    have zero : Tendsto (fun n : ℕ => (C:ℝ)*(longest a b/(2:ℝ)^n)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv,←inv_pow,mul_zero] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤2⁻¹) (by norm_num : (2:ℝ)⁻¹<1)).const_mul (longest a b)).const_mul (C:ℝ)
    have limdiff := squeeze_zero' (Eventually.of_forall (fun n => abs_nonneg (sitePotential (grid a b n) x.val-subdivisionValue a b n))) (Eventually.of_forall (near x)) zero
    have d := ((tendsto_zero_iff_abs_tendsto_zero _).mpr limdiff).add val
    simpa using d
  obtain ⟨s,ms,const⟩ := weak_equilibrium ((↑) : K→Plane) continuous_subtype_val br A B C ba bb (by simp only [m];exact tendsto_const_nhds) lim
  obtain ⟨u,hu⟩ := (NormedSpace.sphere_nonempty (E:=Plane) (x:=0)).mpr (zero_le_one : (0:ℝ)≤1)
  exact ⟨s,ms,const,fun t mt ne => strictly_optimal (MeasurableEmbedding.subtype_coe (boundary_compact a b).isClosed.measurableSet) br ⟨u,hu⟩ ms mt ⟨_,const⟩ ne⟩
end PolygonEquilibrium
end

section
namespace PolygonEquilibrium
open FullPolygonSphere Set Metric Finset Filter
open scoped Topology RealInnerProductSpace
variable {J : Type*} [Fintype J] [Nonempty J]
structure Polygon (J : Type*) where
  vertex : J→Plane
  successor : Equiv.Perm J
  distinctVertices : Function.Injective vertex
  distinctEnds : ∀ i,successor i≠i
  longCycles : ∀ i,successor (successor i)≠i
  simple : ∀ {i j : J},i≠j → ∀ {s t : ℝ},s∈Set.Icc 0 1 → t∈Set.Icc 0 1 →
    edge (vertex i) (vertex (successor i)) s=edge (vertex j) (vertex (successor j)) t →
    (s=0 ∨ s=1) ∧ (t=0 ∨ t=1)
  corners : ∀ i,abs ⟪(‖vertex (successor i)-vertex i‖⁻¹ : ℝ) • (vertex (successor i)-vertex i),
      (‖vertex (successor.symm i)-vertex i‖⁻¹ : ℝ) • (vertex (successor.symm i)-vertex i)⟫<1
namespace Polygon
variable (P : Polygon J)
def atEdge (i : J) (t : ℝ) := edge (P.vertex i) (P.vertex (P.successor i)) t
def side (i : J) := atEdge P i '' Icc 0 1
def locus := boundary P.vertex (P.vertex ∘ P.successor)
def length (i : J) := dist (P.vertex i) (P.vertex (P.successor i))
def direction (i : J) := (P.length i)⁻¹ • (P.vertex (P.successor i)-P.vertex i)
def cosCorner (i : J) := ⟪P.direction i,-P.direction (P.successor.symm i)⟫
theorem left_end (i : J) : P.atEdge i 0=P.vertex i := by simp [atEdge,edge]
theorem right_end (i : J) : P.atEdge i 1=P.vertex (P.successor i) := by simp [atEdge,edge]
theorem length_pos (i : J) : 0<P.length i :=
  dist_pos.mpr (fun eq => P.distinctEnds i (P.distinctVertices eq.symm))
theorem length_eq (i : J) : P.length i=‖P.vertex (P.successor i)-P.vertex i‖ := by
  rw [length,dist_comm,dist_eq_norm]
theorem direction_unit (i : J) : ‖P.direction i‖=1 := by
  rw [direction,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (P.length_pos i)),←P.length_eq,inv_mul_cancel₀ (P.length_pos i).ne']
theorem unit_param (i : J) (t : ℝ) : P.atEdge i t=P.vertex i+(t*P.length i) • P.direction i := by
  simp only [atEdge,edge,direction,smul_smul,mul_assoc,mul_inv_cancel₀ (P.length_pos i).ne',mul_one]
theorem angle_bound (i : J) : |P.cosCorner i|<1 := by
  have back : -P.direction (P.successor.symm i)=(‖P.vertex (P.successor.symm i)-P.vertex i‖⁻¹ : ℝ) • (P.vertex (P.successor.symm i)-P.vertex i) := by
    simp [direction,P.length_eq,←smul_neg,norm_sub_rev]
  rw [cosCorner,back,direction,P.length_eq]
  exact P.corners i
theorem side_compact (i : J) : IsCompact (P.side i) := isCompact_Icc.image (edge_cont ..)
theorem vertex_mem_side_iff (v i : J) : P.vertex v∈P.side i ↔ v=i ∨ v=P.successor i := by
  constructor
  · rintro ⟨t,ht,eq⟩
    by_cases same : i=v
    · exact Or.inl same.symm
    have inter := P.simple same ht (left_mem_Icc.mpr zero_le_one) (eq.trans (P.left_end v).symm)
    rcases inter.1 with rfl|rfl
    · exact Or.inl (P.distinctVertices ((P.left_end i).symm.trans eq)).symm
    · exact Or.inr (P.distinctVertices ((P.right_end i).symm.trans eq)).symm
  · rintro (rfl|rfl)
    · exact ⟨0,left_mem_Icc.mpr zero_le_one,P.left_end _⟩
    · exact ⟨1,right_mem_Icc.mpr zero_le_one,P.right_end _⟩
theorem incident_neighborhood (v : J) : ∃ r>0,∀ i (x : Plane),x∈P.side i → dist x (P.vertex v)<r → v=i ∨ v=P.successor i := by
  classical
  let bad : Set Plane := ⋃ i : {i : J // v≠i ∧ v≠P.successor i},P.side i.val
  have compact : IsCompact bad := isCompact_iUnion (fun i => P.side_compact i.val)
  have outside : P.vertex v∉bad := by
    intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact ((P.vertex_mem_side_iff _ _).mp hi).elim i.property.1 i.property.2
  obtain ⟨r,pos,ball⟩ := Metric.mem_nhds_iff.mp (compact.isClosed.isOpen_compl.mem_nhds outside)
  refine ⟨r,pos,fun i x hx hd => ?_⟩
  by_contra! never
  exact ball hd (mem_iUnion.mpr ⟨⟨i,never⟩,hx⟩)
theorem separation_radius : ∃ r>0,
    (∀ v i (x : Plane),x∈P.side i → dist x (P.vertex v)<r → v=i ∨ v=P.successor i) ∧
    (∀ v w : J,v≠w → 2*r≤dist (P.vertex v) (P.vertex w)) := by
  classical
  choose ρ pos near using P.incident_neighborhood
  let δ (ij : J×J) := if ij.1=ij.2 then 1 else dist (P.vertex ij.1) (P.vertex ij.2)/2
  have dpos (ij : J×J) : 0<δ ij := by
    dsimp [δ];split_ifs with h
    · exact zero_lt_one
    · exact div_pos (dist_pos.mpr (fun e => h (P.distinctVertices e))) zero_lt_two
  let r := min (Finset.univ.inf' Finset.univ_nonempty ρ) (Finset.univ.inf' Finset.univ_nonempty δ)
  have rp : 0<r := lt_min ((Finset.lt_inf'_iff _).mpr fun v _ => pos v) ((Finset.lt_inf'_iff _).mpr fun ij _ => dpos ij)
  refine ⟨r,rp,fun v i x hx hd => near v i x hx (hd.trans_le (?_ : r≤ρ v)),?_⟩
  · exact (min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ v))
  · intro v w ne
    have h : r≤δ (v,w) := (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ _))
    dsimp [δ] at h
    rw [if_neg ne] at h
    linarith
end Polygon
end PolygonEquilibrium
end

section
namespace PolygonEquilibrium
open FullPolygonSphere MeasureTheory Set Real
open scoped RealInnerProductSpace Interval
def lineDist (d h t : ℝ) := Real.sqrt ((t-d)^2+h)
def lineSlope (d h t : ℝ) := (t-d)/lineDist d h t
def lineKernel (d h t : ℝ) := h/(lineDist d h t)^3

theorem line_dist_pos (d : ℝ) {h : ℝ} (hp : 0<h) (t : ℝ) : 0<lineDist d h t :=
  Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) hp)
theorem line_dist_sq (d : ℝ) {h : ℝ} (hp : 0≤h) (t : ℝ) : lineDist d h t^2=(t-d)^2+h :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) hp)
theorem line_distance_derivative (d : ℝ) {h : ℝ} (hp : 0<h) (t : ℝ) :
    HasDerivAt (lineDist d h) (lineSlope d h t) t := by
  have dh : HasDerivAt (fun y : ℝ => (y-d)^2+h) (2*(t-d)) t := by
    convert (((hasDerivAt_id t).sub_const d).pow 2).add_const h using 1 <;> simp [Pi.pow_apply]
  apply (dh.sqrt (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) hp))).congr_deriv
  unfold lineSlope lineDist
  ring
theorem line_kernel_derivative (d : ℝ) {h : ℝ} (hp : 0<h) (t : ℝ) :
    HasDerivAt (lineSlope d h) (lineKernel d h t) t := by
  have pos := line_dist_pos d hp t
  have der := ((hasDerivAt_id t).sub_const d).div (line_distance_derivative d hp t) pos.ne'
  apply der.congr_deriv
  simp only [lineKernel,lineSlope,id_eq,one_mul]
  field_simp
  nlinarith only [line_dist_sq d hp.le t]
theorem line_kernel_nonneg (d : ℝ) {h : ℝ} (hp : 0≤h) (t : ℝ) : 0≤lineKernel d h t :=
  div_nonneg hp (pow_nonneg (Real.sqrt_nonneg _) _)
theorem line_kernel_cont (d : ℝ) {h : ℝ} (hp : 0<h) : Continuous (lineKernel d h) := by
  unfold lineKernel lineDist
  apply Continuous.div continuous_const (by fun_prop)
  exact fun t => pow_ne_zero _ (line_dist_pos d hp t).ne'
theorem slope_abs_le_one (d : ℝ) {h : ℝ} (hp : 0<h) (t : ℝ) : |lineSlope d h t|≤1 := by
  rw [lineSlope,abs_div,abs_of_pos (line_dist_pos d hp t),div_le_one (line_dist_pos d hp t)]
  apply (sq_le_sq₀ (abs_nonneg _) (line_dist_pos d hp t).le).mp
  rw [sq_abs,line_dist_sq d hp.le]
  linarith

theorem integrated_kernel (d : ℝ) {h : ℝ} (hp : 0<h) (a b : ℝ) :
    (∫ t in a..b,lineKernel d h t)=lineSlope d h b-lineSlope d h a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => line_kernel_derivative d hp t) ((line_kernel_cont d hp).intervalIntegrable ..)
theorem integrated_kernel_le_two (d : ℝ) {h : ℝ} (hp : 0<h) (a b : ℝ) :
    (∫ t in a..b,lineKernel d h t)≤2 := by
  rw [integrated_kernel d hp]
  linarith only [(abs_le.mp (slope_abs_le_one d hp a)).1,(abs_le.mp (slope_abs_le_one d hp b)).2]

/-- An adjacent source at radius r on a ray making cosine c with the
target ray has column mass at most 1+c, uniformly up to the shared corner. -/
theorem corner_integral (c r L : ℝ) (hc : |c|<1) (hr : 0<r) :
    (∫ t in 0..L,lineKernel (r*c) (r^2*(1-c^2)) t)≤1+c := by
  have h : 0<r^2*(1-c^2) := mul_pos (sq_pos_of_pos hr) (by nlinarith only [(sq_lt_sq₀ (abs_nonneg c) zero_le_one).mpr hc,sq_abs c])
  have initial : lineDist (r*c) (r^2*(1-c^2)) 0=r := by
    apply (sq_eq_sq₀ (line_dist_pos _ h _).le hr.le).mp
    rw [line_dist_sq _ h.le]
    ring
  have slope : lineSlope (r*c) (r^2*(1-c^2)) 0= -c := by
    rw [lineSlope,initial]
    field_simp
    ring
  rw [integrated_kernel _ h,slope]
  linarith only [(abs_le.mp (slope_abs_le_one (r*c) h L)).2]

def axial (a u y : Plane) := ⟪y-a,u⟫
def transverse (a u y : Plane) := ‖y-a‖^2-(axial a u y)^2
theorem transverse_nonneg (a u y : Plane) (unit : ‖u‖=1) : 0≤transverse a u y := by
  have h := abs_real_inner_le_norm (y-a) u
  rw [unit,mul_one] at h
  have sq := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr h
  simpa [transverse,axial,sq_abs] using sub_nonneg.mpr sq

theorem line_eq_geometry (a u y : Plane) (unit : ‖u‖=1) (t : ℝ) :
    dist (a+t • u) y=lineDist (axial a u y) (transverse a u y) t := by
  apply (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp
  change dist (a+t • u) y^2=lineDist (axial a u y) (transverse a u y) t^2
  rw [line_dist_sq _ (transverse_nonneg a u y unit),dist_eq_norm]
  have id : a+t • u-y=t • u-(y-a) := by abel
  rw [id,norm_sub_sq_real,norm_smul,unit,mul_one,real_inner_smul_left,real_inner_comm (y-a) u]
  simp [transverse,axial,Real.norm_eq_abs,sq_abs]
  ring
end PolygonEquilibrium
end

section
namespace PolygonEquilibrium
open FullPolygonSphere Set Finset Real
open scoped RealInnerProductSpace
def ray (a u : Plane) (s : ℝ) := a+s • u
def sample (a u : Plane) (h : ℝ) (k : ℕ) := ray a u ((k:ℝ)*h)
def increment (f : ℕ→ℝ) (k : ℕ) := f (k+1)-f k
def diff2 (f : ℕ→ℝ) (h : ℝ) (k : ℕ) := (increment f (k+1)-increment f k)/(2*h)
def column (a u : Plane) (h : ℝ) (y : Plane) (k : ℕ) := diff2 (fun j => dist (sample a u h j) y) h k
theorem ray_distance (a u : Plane) (unit : ‖u‖=1) (s t : ℝ) : dist (ray a u s) (ray a u t)=abs (s-t) := by
  rw [ray,ray,dist_add_left,dist_eq_norm,←sub_smul,norm_smul,unit,mul_one,Real.norm_eq_abs]
theorem sample_dist (a u : Plane) (unit : ‖u‖=1) {h : ℝ} (hp : 0<h) (j k : ℕ) :
    dist (sample a u h j) (sample a u h k)=abs ((j:ℝ)-k)*h := by
  simp only [sample,ray_distance a u unit,←sub_mul,abs_mul,abs_of_pos hp]
theorem diff2_sum (f : ℕ→ℝ) (h : ℝ) (n : ℕ) :
    (∑ k∈Finset.range n,diff2 f h k)=(increment f n-increment f 0)/(2*h) := by
  rw [←Finset.sum_range_sub (increment f) n,Finset.sum_div]
  rfl

theorem column_nonneg (a u : Plane) {h : ℝ} (hp : 0<h) (y : Plane) (k : ℕ) : 0≤column a u h y k := by
  let v (j : ℕ) := sample a u h j-y
  have hmid : v (k+1)+v (k+1)=v k+v (k+1+1) := by
    dsimp [v,sample,ray]
    push_cast
    module
  have triangle := norm_add_le (v k) (v (k+1+1))
  rw [←hmid,←two_smul ℝ,norm_smul] at triangle
  norm_num at triangle
  change 0≤((‖v (k+1+1)‖-‖v (k+1)‖)-(‖v (k+1)‖-‖v k‖))/(2*h)
  exact div_nonneg (by linarith) (by positivity)

theorem on_grid_column (a u : Plane) (unit : ‖u‖=1) {h : ℝ} (hp : 0<h) (j k : ℕ) :
    column a u h (sample a u h j) k=if j=k+1 then 1 else 0 := by
  unfold column diff2 increment
  simp only [sample_dist a u unit hp]
  push_cast
  rcases lt_trichotomy j (k+1) with lt|eq|gt
  · rw [if_neg lt.ne]
    have le : (j:ℝ)≤k := by exact_mod_cast Nat.le_of_lt_succ lt
    rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]
    ring
  · subst j
    simp
    field_simp
    ring
  · rw [if_neg gt.ne']
    have le : (k:ℝ)+1+1≤j := by exact_mod_cast (Nat.succ_le_of_lt gt)
    rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
    ring

theorem last_increment (a u : Plane) (unit : ‖u‖=1) {h : ℝ} (hp : 0<h) (y : Plane) (n : ℕ) :
    increment (fun k => dist (sample a u h k) y) n≤h := by
  apply (le_abs_self _).trans
  apply (abs_dist_sub_le _ _ _).trans
  simp [sample_dist a u unit hp]
theorem first_increment_on_ray (a u v : Plane) (uv : ‖v‖=1) {h r : ℝ} (hr : 0≤r) :
    -h*⟪u,v⟫ ≤ increment (fun k => dist (sample a u h k) (ray a v r)) 0 := by
  have lower := real_inner_le_norm (r • v-h • u) v
  simp only [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,uv,one_pow,mul_one] at lower
  have d : dist (sample a u h 1) (ray a v r)=‖r • v-h • u‖ := by simp [sample,ray,dist_eq_norm,norm_sub_rev]
  have d0 : dist (sample a u h 0) (ray a v r)=r := by simp [sample,ray,dist_eq_norm,norm_smul,uv,Real.norm_eq_abs,abs_of_nonneg hr]
  change -h*⟪u,v⟫ ≤ dist (sample a u h 1) (ray a v r)-dist (sample a u h 0) (ray a v r)
  rw [d,d0]
  linarith

theorem corner_column_mass (a u v : Plane) (uu : ‖u‖=1) (uv : ‖v‖=1) {h r : ℝ} (hp : 0<h) (hr : 0≤r) (n : ℕ) :
    (∑ k∈Finset.range n,column a u h (ray a v r) k)≤(1+⟪u,v⟫)/2 := by
  rw [show (∑ k∈Finset.range n,column a u h (ray a v r) k)=_ from diff2_sum _ _ _]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [last_increment a u uu hp (ray a v r) n,first_increment_on_ray a u v uv (h:=h) hr]
end PolygonEquilibrium
end

section
namespace PolygonEquilibrium.Polygon
open Set Finset FullPolygonSphere
variable {J : Type*} [Fintype J] [Nonempty J] (P : Polygon J)
abbrev nodes (n : ℕ) := grid P.vertex (P.vertex ∘ P.successor) n
def pieces (n : ℕ) := (2:ℕ)^n
theorem pieces_pos (n : ℕ) : 0<pieces n := by dsimp [pieces];positivity
def step (i : J) (n : ℕ) := P.length i/(pieces n:ℝ)
def node (i : J) (n k : ℕ) := P.atEdge i ((k:ℝ)/(pieces n:ℝ))
theorem node_eq (i : J) (n k : ℕ) :
    P.node i n k=sample (P.vertex i) (P.direction i) (P.step i n) k := by
  rw [node,P.unit_param]
  unfold sample ray step
  congr 2
  ring
theorem step_pos (i : J) (n : ℕ) : 0<P.step i n := by
  exact div_pos (P.length_pos i) (by exact_mod_cast pieces_pos n)
theorem node_mem (i : J) (n k : ℕ) (hk : k≤pieces n) : P.node i n k∈P.nodes n := by
  apply (mem_grid ..).mpr
  exact ⟨i,⟨k,Nat.lt_succ_of_le hk⟩,by simp [node,atEdge,pieces]⟩
theorem node_left (i : J) (n : ℕ) : P.node i n 0=P.vertex i := by simp [node,P.left_end]
theorem node_right (i : J) (n : ℕ) : P.node i n (pieces n)=P.vertex (P.successor i) := by
  have pos : (pieces n:ℝ)≠0 := by exact_mod_cast (pieces_pos n).ne'
  simp [node,pos,P.right_end]
theorem node_on_side (i : J) (n k : ℕ) (h : k≤pieces n) : P.node i n k∈P.side i := by
  exact ⟨_,⟨by positivity,(div_le_one (by exact_mod_cast pieces_pos n)).mpr (by exact_mod_cast h)⟩,rfl⟩
theorem node_index (i : J) (n : ℕ) {j k : ℕ} (e : P.node i n j=P.node i n k) : j=k := by
  have eq : dist (P.node i n j) (P.node i n k)=0 := dist_eq_zero.mpr e
  rw [P.node_eq,P.node_eq,sample_dist _ _ (P.direction_unit i) (P.step_pos i n)] at eq
  exact_mod_cast sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (P.step_pos i n).ne'))
theorem grid_on_side (i : J) (n : ℕ) {x : Plane} (hg : x∈P.nodes n) (hs : x∈P.side i) :
    ∃ k≤pieces n,P.node i n k=x := by
  obtain ⟨j,k,eq⟩ := (mem_grid ..).mp hg
  have h : P.node j n k.val=x := by simpa [node,pieces,atEdge] using eq
  by_cases same : i=j
  · subst j
    exact ⟨k.val,Nat.le_of_lt_succ k.isLt,h⟩
  · obtain ⟨s,hs,es⟩ := hs
    have ht : (k.val:ℝ)/(pieces n:ℝ)∈Set.Icc 0 1 :=
      ⟨by positivity,(div_le_one (by exact_mod_cast pieces_pos n)).mpr (by exact_mod_cast Nat.le_of_lt_succ k.isLt)⟩
    have inter := P.simple same hs ht (es.trans h.symm)
    rcases inter.1 with rfl|rfl
    · exact ⟨0,Nat.zero_le _,(P.node_left i n).trans ((P.left_end i).symm.trans es)⟩
    · exact ⟨pieces n,le_rfl,(P.node_right i n).trans ((P.right_end i).symm.trans es)⟩

def interiorPoint (i : J) (n : ℕ) (k : Fin (pieces n-1)) : P.nodes n :=
  ⟨P.node i n (k.val+1),P.node_mem i n _ (by have := k.isLt;omega)⟩
theorem interior_not_vertex (i : J) (n : ℕ) (k : Fin (pieces n-1)) (v : J) :
    (P.interiorPoint i n k).val≠P.vertex v := by
  intro e
  have sx := P.node_on_side i n (k.val+1) (by have := k.isLt;omega)
  have ev : P.node i n (k.val+1)=P.vertex v := e
  rw [ev] at sx
  rcases (P.vertex_mem_side_iff _ _).mp sx with hl|hr
  · rw [hl] at ev
    have h := P.node_index i n (ev.trans (P.node_left i n).symm)
    omega
  · rw [hr] at ev
    have h := P.node_index i n (ev.trans (P.node_right i n).symm)
    have := k.isLt
    omega
theorem interior_injective (n : ℕ) :
    Function.Injective (fun ij : J×Fin (pieces n-1) => P.interiorPoint ij.1 n ij.2) := by
  rintro ⟨i,k⟩ ⟨j,l⟩ h
  have eq := congrArg Subtype.val h
  change P.node i n (k.val+1)=P.node j n (l.val+1) at eq
  by_cases same : i=j
  · subst j
    have val := P.node_index i n eq
    obtain rfl : k=l := Fin.ext (by omega)
    rfl
  · exfalso
    let x := P.interiorPoint i n k
    have s₁ : x.val∈P.side i := P.node_on_side i n (k.val+1) (by have := k.isLt;omega)
    have s₂ : x.val∈P.side j := by
      change P.node i n (k.val+1)∈P.side j
      rw [eq]
      exact P.node_on_side j n (l.val+1) (by have := l.isLt;omega)
    obtain ⟨t,ht,et⟩ := s₁
    obtain ⟨s,hs,es⟩ := s₂
    rcases (P.simple same ht hs (et.trans es.symm)).1 with rfl|rfl
    · exact P.interior_not_vertex i n k i (et.symm.trans (P.left_end i))
    · exact P.interior_not_vertex i n k _ (et.symm.trans (P.right_end i))

def vertexSite (n : ℕ) (v : J) : P.nodes n := ⟨P.vertex v,grid_zero ..⟩
theorem grid_exhaustion (n : ℕ) (y : P.nodes n) : (∃ v,P.vertexSite n v=y) ∨
    ∃ ij : J×Fin (pieces n-1),P.interiorPoint ij.1 n ij.2=y := by
  obtain ⟨i,k,ey⟩ := (mem_grid ..).mp y.property
  have eq : P.node i n k.val=y.val := by simpa [node,pieces,atEdge] using ey
  by_cases zero : k.val=0
  · exact Or.inl ⟨i,Subtype.ext (by rw [zero,P.node_left] at eq;exact eq)⟩
  by_cases last : k.val=pieces n
  · exact Or.inl ⟨P.successor i,Subtype.ext (by rw [last,P.node_right] at eq;exact eq)⟩
  have kl : k.val≤pieces n := Nat.le_of_lt_succ k.isLt
  refine Or.inr ⟨(i,⟨k.val-1,by omega⟩),Subtype.ext ?_⟩
  change P.node i n (k.val-1+1)=y.val
  simpa only [Nat.sub_add_cancel (by omega : 1≤k.val)] using eq

def nodeBijection (n : ℕ) : J ⊕ (J×Fin (pieces n-1)) ≃ P.nodes n :=
  Equiv.ofBijective (Sum.elim (P.vertexSite n) (fun ik => P.interiorPoint ik.1 n ik.2)) ⟨by
    rintro (i|⟨i,k⟩) (j|⟨j,l⟩) eq
    · exact congrArg Sum.inl (P.distinctVertices (congrArg Subtype.val eq))
    · exact False.elim (P.interior_not_vertex j n l i (congrArg Subtype.val eq.symm))
    · exact False.elim (P.interior_not_vertex i n k j (congrArg Subtype.val eq))
    · exact congrArg Sum.inr (P.interior_injective n eq),by
    intro y
    rcases P.grid_exhaustion n y with ⟨i,eq⟩|⟨ik,eq⟩
    · exact ⟨Sum.inl i,eq⟩
    · exact ⟨Sum.inr ik,eq⟩⟩
theorem sum_nodes (n : ℕ) (g : P.nodes n→ℝ) :
    (∑ y,g y)=(∑ v,g (P.vertexSite n v))+∑ i,∑ k,g (P.interiorPoint i n k) := by
  rw [←(P.nodeBijection n).sum_comp g,Fintype.sum_sum_type,Fintype.sum_prod_type]
  rfl
end PolygonEquilibrium.Polygon
end

section
namespace PolygonEquilibrium
open Set Real FullPolygonSphere
theorem second_difference_bound {f g K : ℝ→ℝ} {h A L : ℝ} (hp : 0<h) (An : 0≤A) (k : ℕ)
    (inside : ((k:ℝ)+1+1)*h≤L)
    (df : ∀ t∈Icc 0 L,HasDerivAt f (g t) t) (dg : ∀ t∈Icc 0 L,HasDerivAt g (K t) t)
    (bound : ∀ t∈Icc 0 L,abs (K t)≤A) :
    abs (diff2 (fun i => f ((i:ℝ)*h)) h k)≤h*A := by
  let a := (k:ℝ)*h
  let b := ((k:ℝ)+1)*h
  let c := ((k:ℝ)+1+1)*h
  have ap : 0≤a := by dsimp [a];positivity
  have ba : b-a=h := by dsimp [a,b];ring
  have cb : c-b=h := by dsimp [b,c];ring
  have ab : a<b := sub_pos.mp (ba ▸ hp)
  have bc : b<c := sub_pos.mp (cb ▸ hp)
  have cont : ContinuousOn f (Icc 0 L) := fun x hx => (df x hx).continuousAt.continuousWithinAt
  have range1 : Icc a b⊆Icc 0 L := Icc_subset_Icc ap (bc.le.trans inside)
  have range2 : Icc b c⊆Icc 0 L := Icc_subset_Icc (ap.trans ab.le) inside
  obtain ⟨u,hu,du⟩ := exists_hasDerivAt_eq_slope f g ab (cont.mono range1) (fun x hx => df x (range1 ⟨hx.1.le,hx.2.le⟩))
  obtain ⟨v,hv,dv⟩ := exists_hasDerivAt_eq_slope f g bc (cont.mono range2) (fun x hx => df x (range2 ⟨hx.1.le,hx.2.le⟩))
  have lip := (convex_Icc (𝕜:=ℝ) 0 L).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (dg x hx).hasDerivWithinAt) (fun x hx => by simpa [Real.norm_eq_abs] using bound x hx)
    (range1 (Ioo_subset_Icc_self hu)) (range2 (Ioo_subset_Icc_self hv))
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hu.2.le.trans hv.1.le |> sub_nonneg.mpr)] at lip
  have size : v-u≤2*h := by linarith only [hu.1,hv.2,ba,cb]
  have upper := lip.trans (mul_le_mul_of_nonneg_left size An)
  rw [ba] at du
  rw [cb] at dv
  have eq : diff2 (fun i => f ((i:ℝ)*h)) h k=(g v-g u)/2 := by
    unfold diff2 increment;push_cast
    change ((f c-f b)-(f b-f a))/(2*h)=_
    rw [du,dv]
    ring
  rw [eq,abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  apply (div_le_iff₀ zero_lt_two).mpr
  linarith

theorem line_differential_at (d h t : ℝ) (hp : 0<lineDist d h t) :
    HasDerivAt (lineDist d h) (lineSlope d h t) t := by
  have dh : HasDerivAt (fun y : ℝ => (y-d)^2+h) (2*(t-d)) t := by
    convert (((hasDerivAt_id t).sub_const d).pow 2).add_const h using 1 <;> simp [Pi.pow_apply]
  apply (dh.sqrt (Real.sqrt_pos.mp hp).ne').congr_deriv
  unfold lineSlope lineDist
  ring
theorem slope_differential_at (d h t : ℝ) (hn : 0≤h) (hp : 0<lineDist d h t) :
    HasDerivAt (lineSlope d h) (lineKernel d h t) t := by
  apply (((hasDerivAt_id t).sub_const d).div (line_differential_at d h t hp) hp.ne').congr_deriv
  simp only [lineKernel,lineSlope,id_eq,one_mul]
  field_simp
  nlinarith only [line_dist_sq d hn t]
end PolygonEquilibrium
end

section
namespace PolygonEquilibrium
open FullPolygonSphere Set Filter Metric
open scoped Topology
abbrev Param := Set.Icc (0:ℝ) 1
def taper (r : ℝ) (v y : Plane) := max 0 (min 1 (2-2*dist y v/r))
theorem taper_cont (r : ℝ) (v : Plane) : Continuous (taper r v) := by unfold taper;fun_prop
theorem taper_bounds (r : ℝ) (v y : Plane) : 0≤taper r v y ∧ taper r v y≤1 :=
  ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩
theorem taper_one {r : ℝ} (hr : 0<r) {v y : Plane} (d : dist y v<r/2) : taper r v y=1 := by
  have le : 2*dist y v/r≤1 := (div_le_one hr).mpr (by linarith)
  simp [taper,min_eq_left (by linarith : 1≤2-2*dist y v/r)]
theorem taper_off {r : ℝ} (hr : 0<r) {v y : Plane} (d : r≤dist y v) : taper r v y=0 := by
  have le : 2≤2*dist y v/r := (le_div_iff₀ hr).mpr (by linarith)
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

namespace Polygon
variable {J : Type*} [Fintype J] [Nonempty J] (P : Polygon J)
def cornerCut (r : ℝ) (i : J) (y : Plane) := max (taper r (P.vertex i) y) (taper r (P.vertex (P.successor i)) y)
theorem cut_bounds (r : ℝ) (i : J) (y : Plane) : 0≤P.cornerCut r i y ∧ P.cornerCut r i y≤1 :=
  ⟨(taper_bounds ..).1.trans (le_max_left ..),max_le (taper_bounds ..).2 (taper_bounds ..).2⟩
theorem cut_cont (r : ℝ) (i : J) : Continuous (P.cornerCut r i) := (taper_cont ..).max (taper_cont ..)
theorem cut_local_one {r : ℝ} (hr : 0<r) {i : J} {y : Plane}
    (d : dist y (P.vertex i)<r/2 ∨ dist y (P.vertex (P.successor i))<r/2) : P.cornerCut r i y=1 := by
  apply le_antisymm (P.cut_bounds ..).2
  rcases d with h|h
  · exact (taper_one hr h).symm.le.trans (le_max_left ..)
  · exact (taper_one hr h).symm.le.trans (le_max_right ..)
theorem source_localizes {r : ℝ} (hr : 0<r) {i : J} {y : Plane} (ne : P.cornerCut r i y≠0) :
    dist y (P.vertex i)<r ∨ dist y (P.vertex (P.successor i))<r := by
  by_contra! h
  exact ne (by simp [cornerCut,taper_off hr h.1,taper_off hr h.2])

theorem interior_eventually_side {i : J} {x : P.locus} (hx : x.val∈P.side i) (h0 : x.val≠P.vertex i)
    (h1 : x.val≠P.vertex (P.successor i)) : ∀ᶠ y in 𝓝 x,y.val∈P.side i := by
  classical
  let bad : Set Plane := ⋃ j : {j : J // j≠i},P.side j.val
  have ck : IsCompact bad := isCompact_iUnion (fun j => P.side_compact j.val)
  have outside : x.val∉bad := by
    intro h
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
    obtain ⟨t,ht,et⟩ := hx
    obtain ⟨s,hs,es⟩ := hj
    have h := P.simple j.property.symm ht hs (et.trans es.symm)
    rcases h.1 with rfl|rfl
    · exact h0 (et.symm.trans (P.left_end i))
    · exact h1 (et.symm.trans (P.right_end i))
  have ev : ∀ᶠ y : P.locus in 𝓝 x,y.val∉bad :=
    (ck.isClosed.isOpen_compl.preimage continuous_subtype_val).mem_nhds outside
  filter_upwards [ev] with y hy
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp y.property
  by_cases same : j=i
  · exact same ▸ hj
  · exact False.elim (hy (mem_iUnion.mpr ⟨⟨j,same⟩,hj⟩))

def regularFamily (r : ℝ) (i : J) (t : Param) (y : P.locus) : ℝ := by
  classical
  exact if y.val∈P.side i then 0 else
    (1-P.cornerCut r i y.val)*transverse (P.vertex i) (P.direction i) y.val / dist (P.atEdge i t.val) y.val^3

theorem regular_continuous {r : ℝ} (hr : 0<r) (i : J) : Continuous (Function.uncurry (P.regularFamily r i)) := by
  classical
  rw [continuous_iff_continuousAt]
  rintro ⟨t,y⟩
  let base (p : Param×P.locus) := p.2.val
  let pt (p : Param×P.locus) := P.atEdge i p.1.val
  have cb : Continuous base := continuous_subtype_val.comp continuous_snd
  have cp : Continuous pt := (edge_cont ..).comp (continuous_subtype_val.comp continuous_fst)
  have hzero (eq0 : (Function.uncurry (P.regularFamily r i)) =ᶠ[𝓝 (t,y)] fun _ => 0) :
      ContinuousAt (Function.uncurry (P.regularFamily r i)) (t,y) := continuousAt_const.congr_of_eventuallyEq eq0
  by_cases inside : y.val∈P.side i
  · by_cases corner : y.val=P.vertex i ∨ y.val=P.vertex (P.successor i)
    · have o {v : Plane} (ev : y.val=v) : ∀ᶠ q : Param×P.locus in 𝓝 (t,y),dist q.2.val v<r/2 :=
        ((isOpen_lt (cb.dist continuous_const) continuous_const).mem_nhds (by simp [base,ev,hr] : dist (base (t,y)) v<r/2))
      apply hzero
      rcases corner with h|h
      · filter_upwards [o h] with q hq
        simp [Function.uncurry,regularFamily,P.cut_local_one hr (Or.inl hq)]
      · filter_upwards [o h] with q hq
        simp [Function.uncurry,regularFamily,P.cut_local_one hr (Or.inr hq)]
    · have outside := not_or.mp corner
      have e := P.interior_eventually_side inside outside.1 outside.2
      apply hzero
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds e] with q hq
      change q.2.val∈P.side i at hq
      simp [Function.uncurry,regularFamily,hq]
  · let f (q : Param×P.locus) := (1-P.cornerCut r i (base q))*transverse (P.vertex i) (P.direction i) (base q) / dist (pt q) (base q)^3
    have tr : Continuous (fun q => transverse (P.vertex i) (P.direction i) (base q)) := by
      unfold transverse axial
      fun_prop
    have same : Function.uncurry (P.regularFamily r i) =ᶠ[𝓝 (t,y)] f := by
      have e : ∀ᶠ q : Param×P.locus in 𝓝 (t,y),q.2.val∉P.side i := ((P.side_compact i).isClosed.isOpen_compl.preimage cb).mem_nhds inside
      filter_upwards [e] with q h
      simp [Function.uncurry,regularFamily,h,f,base,pt]
    have d : pt (t,y)≠base (t,y) := fun eq => inside ⟨t.val,t.property,eq⟩
    have cf : ContinuousAt f (t,y) := ((continuous_const.sub ((P.cut_cont r i).comp cb)).mul tr).continuousAt.div
      ((cp.dist cb).pow 3).continuousAt (pow_ne_zero _ (dist_ne_zero.mpr d))
    exact cf.congr_of_eventuallyEq same
end Polygon
end PolygonEquilibrium
end

section
namespace PolygonEquilibrium
open Set MeasureTheory FullPolygonSphere
open scoped BigOperators
theorem diff2_linear {V : Type*} [Fintype V] (w : V→ℝ) (f : V→ℕ→ℝ) (h : ℝ) (k : ℕ) :
    diff2 (fun j => ∑ v,w v*f v j) h k=∑ v,w v*diff2 (f v) h k := by
  unfold diff2 increment
  simp only [←Finset.sum_sub_distrib,Finset.sum_div]
  exact Finset.sum_congr rfl fun v _ => by ring

namespace Polygon
variable {J : Type*} [Fintype J] [Nonempty J] (P : Polygon J)
def phys (i : J) (s : ℝ) (hs : s∈Set.Icc 0 (P.length i)) : Param :=
  ⟨s/(P.length i),div_nonneg hs.1 (P.length_pos i).le,(div_le_one (P.length_pos i)).mpr hs.2⟩
theorem phys_node (i : J) {s : ℝ} (hs : s∈Set.Icc 0 (P.length i)) :
    P.atEdge i (P.phys i s hs).val=ray (P.vertex i) (P.direction i) s := by
  rw [P.unit_param]
  simp [phys,ray,div_mul_cancel₀ _ (P.length_pos i).ne']
def farFactor (r : ℝ) (i : J) (y : P.locus) : ℝ := by
  classical
  exact if y.val∈P.side i then 0 else 1-P.cornerCut r i y.val
def farDistance (r : ℝ) (i : J) (y : P.locus) (s : ℝ) :=
  P.farFactor r i y * dist (ray (P.vertex i) (P.direction i) s) y.val
def farSlope (r : ℝ) (i : J) (y : P.locus) (s : ℝ) :=
  P.farFactor r i y * lineSlope (axial (P.vertex i) (P.direction i) y.val) (transverse (P.vertex i) (P.direction i) y.val) s

theorem far_derivatives (r : ℝ) (i : J) (y : P.locus) (s : ℝ) (hs : s∈Set.Icc 0 (P.length i)) :
    HasDerivAt (P.farDistance r i y) (P.farSlope r i y s) s ∧
    HasDerivAt (P.farSlope r i y) (P.regularFamily r i (P.phys i s hs) y) s := by
  classical
  by_cases inside : y.val∈P.side i
  · have zeroD : P.farDistance r i y=fun _ => 0 := funext (fun _ => by simp [farDistance,farFactor,inside])
    have zeroS : P.farSlope r i y=fun _ => 0 := funext (fun _ => by simp [farSlope,farFactor,inside])
    simp only [zeroD,zeroS,regularFamily,if_pos inside]
    exact ⟨hasDerivAt_const ..,hasDerivAt_const ..⟩
  let a := P.vertex i
  let u := P.direction i
  let d := axial a u y.val
  let h := transverse a u y.val
  have eq (t : ℝ) : dist (ray a u t) y.val=lineDist d h t := line_eq_geometry a u y.val (P.direction_unit i) t
  have ne : 0<lineDist d h s := by
    rw [←eq]
    apply dist_pos.mpr
    intro same
    exact inside ⟨_,(P.phys i s hs).property,(P.phys_node i hs).trans same⟩
  have first := (line_differential_at d h s ne).const_mul (P.farFactor r i y)
  have second := (slope_differential_at d h s (transverse_nonneg a u y.val (P.direction_unit i)) ne).const_mul (P.farFactor r i y)
  constructor
  · change HasDerivAt (fun t => _*dist (ray a u t) y.val) (_*lineSlope d h s) s
    simp only [eq];exact first
  · apply second.congr_deriv
    simp only [farFactor,regularFamily,if_neg inside,P.phys_node i hs]
    change (1-P.cornerCut r i y.val)*lineKernel d h s=(1-P.cornerCut r i y.val)*h/(dist (ray a u s) y.val)^3
    rw [eq,lineKernel]
    ring

/-- Uniform smallness against the continuous part of the second-derivative
kernel bounds the regular contribution of one discrete second difference. -/
theorem far_column_bound {V : Type*} [Fintype V] (r : ℝ) (i : J) (p : V→P.locus) (w : V→ℝ)
    {A h : ℝ} (hn : 0<h) (An : 0≤A) (k : ℕ) (inside : ((k:ℝ)+1+1)*h≤P.length i)
    (small : ∀ t : Param,abs (∑ v,w v*P.regularFamily r i t (p v))≤A) :
    abs (∑ v,(w v*P.farFactor r i (p v))*column (P.vertex i) (P.direction i) h (p v).val k)≤h*A := by
  let f (s : ℝ) := ∑ v,w v*P.farDistance r i (p v) s
  let g (s : ℝ) := ∑ v,w v*P.farSlope r i (p v) s
  let K (s : ℝ) := if hs : s∈Icc 0 (P.length i) then ∑ v,w v*P.regularFamily r i (P.phys i s hs) (p v) else 0
  have df (t : ℝ) (ht : t∈Icc 0 (P.length i)) : HasDerivAt f (g t) t :=
    HasDerivAt.fun_sum (fun v _ => ((P.far_derivatives r i (p v) t ht).1.const_mul (w v)))
  have dg (t : ℝ) (ht : t∈Icc 0 (P.length i)) : HasDerivAt g (K t) t := by
    rw [show K t=∑ v,w v*P.regularFamily r i (P.phys i t ht) (p v) from dif_pos ht]
    exact HasDerivAt.fun_sum (fun v _ => ((P.far_derivatives r i (p v) t ht).2.const_mul (w v)))
  have upper := second_difference_bound hn An k inside df dg (fun t ht => by simpa only [K,dif_pos ht] using small (P.phys i t ht))
  have eq (j : ℕ) : f ((j:ℝ)*h)=∑ v,(w v*P.farFactor r i (p v))*dist (sample (P.vertex i) (P.direction i) h j) (p v).val := by simp only [f,farDistance,sample,mul_assoc]
  simpa only [eq,diff2_linear,column] using upper
end Polygon
end PolygonEquilibrium
end

section
namespace PolygonEquilibrium.Polygon
open FullPolygonSphere Set Finset
open scoped RealInnerProductSpace
variable {J : Type*} [Fintype J] [Nonempty J] (P : Polygon J)
def columnMass (i : J) (n : ℕ) (y : Plane) := ∑ k∈Finset.range (pieces n-1),
  column (P.vertex i) (P.direction i) (P.step i n) y k
def nearFactor (r : ℝ) (i : J) (y : Plane) : ℝ := by classical exact if y∈P.side i then 0 else P.cornerCut r i y
def cornerRate := Finset.univ.sup' Finset.univ_nonempty (fun i => (1+P.cosCorner i)/2)
theorem rate_lt : P.cornerRate<1 := by
  apply (Finset.sup'_lt_iff _).mpr
  intro i _
  linarith only [(abs_lt.mp (P.angle_bound i)).2]
theorem rate_nonneg : 0≤P.cornerRate := by
  let i := Classical.arbitrary J
  apply le_trans _ (Finset.le_sup' (fun j => (1+P.cosCorner j)/2) (Finset.mem_univ i))
  linarith only [(abs_lt.mp (P.angle_bound i)).1]
theorem near_bounds (r : ℝ) (i : J) (y : Plane) : 0≤P.nearFactor r i y ∧ P.nearFactor r i y≤1 := by
  classical
  unfold nearFactor
  split_ifs
  · exact ⟨le_rfl,zero_le_one⟩
  · exact P.cut_bounds .. 
theorem near_source {r : ℝ} (hr : 0<r) {i : J} {y : Plane} (non : P.nearFactor r i y≠0) :
    y∉P.side i ∧ ∃ v : J,(v=i ∨ v=P.successor i) ∧ dist y (P.vertex v)<r := by
  classical
  by_cases inside : y∈P.side i
  · exact False.elim (non (by simp [nearFactor,inside]))
  have ne : P.cornerCut r i y≠0 := by simpa [nearFactor,inside] using non
  refine ⟨inside,?_⟩
  rcases P.source_localizes hr ne with hl|hr
  · exact ⟨i,Or.inl rfl,hl⟩
  · exact ⟨_,Or.inr rfl,hr⟩
theorem near_unique {r : ℝ} {y : Plane} {v w : J} (sep : ∀ u z : J,u≠z → 2*r≤dist (P.vertex u) (P.vertex z))
    (hv : dist y (P.vertex v)<r) (hw : dist y (P.vertex w)<r) : v=w := by
  by_contra ne
  have t := dist_triangle (P.vertex v) y (P.vertex w)
  rw [dist_comm (P.vertex v) y] at t
  linarith only [t,hv,hw,sep v w ne]

theorem reverse_ray (i : J) (t : ℝ) :
    P.atEdge i t=ray (P.vertex (P.successor i)) (-P.direction i) ((1-t)*P.length i) := by
  rw [P.unit_param i t]
  have last := P.unit_param i 1
  rw [P.right_end,one_mul] at last
  unfold ray
  rw [last]
  module

theorem reverse_node (i : J) (n j : ℕ) (hj : j≤pieces n) :
    sample (P.vertex (P.successor i)) (-P.direction i) (P.step i n) j=P.node i n (pieces n-j) := by
  rw [node,P.reverse_ray]
  unfold sample step
  apply congrArg (ray (P.vertex (P.successor i)) (-P.direction i))
  rw [Nat.cast_sub hj]
  have pos : (pieces n:ℝ)≠0 := by exact_mod_cast (pieces_pos n).ne'
  field_simp
  ring
theorem reverse_mass (i : J) (n : ℕ) (y : Plane) :
    P.columnMass i n y=∑ k∈Finset.range (pieces n-1),column (P.vertex (P.successor i)) (-P.direction i) (P.step i n) y k := by
  unfold columnMass column
  rw [diff2_sum,diff2_sum]
  unfold increment
  simp only [←P.node_eq]
  have hn := pieces_pos n
  rw [P.reverse_node i n _ (by omega),P.reverse_node i n _ (by omega),P.reverse_node i n _ (by omega),P.reverse_node i n _ (by omega)]
  have e1 : pieces n-1+1=pieces n := by omega
  have e2 : pieces n-(pieces n-1)=1 := by omega
  simp only [e1,e2,Nat.sub_self,Nat.sub_zero,zero_add]
  ring

theorem angular_bound {r : ℝ} (hr : 0<r)
    (localized : ∀ v i (x : Plane),x∈P.side i → dist x (P.vertex v)<r → v=i ∨ v=P.successor i)
    {i j : J} {n : ℕ} {y : Plane} (hs : y∈P.side j) (ne : P.nearFactor r i y≠0) :
    P.columnMass i n y≤P.cornerRate := by
  obtain ⟨out,v,incident,close⟩ := P.near_source hr ne
  have diff : i≠j := fun e => out (e ▸ hs)
  obtain ⟨t,ht,et⟩ := hs
  have src := localized v j y ⟨t,ht,et⟩ close
  have le (k : J) : (1+P.cosCorner k)/2≤P.cornerRate := Finset.le_sup' (fun j => (1+P.cosCorner j)/2) (Finset.mem_univ k)
  rcases incident with start|last
  · subst v
    have e : P.successor j=i := (src.resolve_left diff).symm
    have jEq : P.successor.symm i=j := by rw [←e];simp
    have yr : y=ray (P.vertex i) (-P.direction j) ((1-t)*P.length j) := by rw [←et,P.reverse_ray,e]
    rw [yr]
    apply (corner_column_mass _ _ _ (P.direction_unit i) (by simp [P.direction_unit]) (P.step_pos i n)
      (mul_nonneg (sub_nonneg.mpr ht.2) (P.length_pos j).le) (pieces n-1)).trans
    simpa only [cosCorner,jEq] using le i
  · subst v
    have e : P.successor i=j := src.resolve_right (fun es => diff (P.successor.injective es))
    have yr : y=ray (P.vertex (P.successor i)) (P.direction j) (t*P.length j) := by rw [←et,P.unit_param,e];rfl
    rw [P.reverse_mass,yr]
    apply (corner_column_mass _ _ _ (by simp [P.direction_unit]) (P.direction_unit j) (P.step_pos i n)
      (mul_nonneg ht.1 (P.length_pos j).le) (pieces n-1)).trans
    simpa only [cosCorner,←e,Equiv.symm_apply_apply,real_inner_comm (P.direction (P.successor i))] using le (P.successor i)

theorem unique_target {r : ℝ} (hr : 0<r)
    (localized : ∀ v i (x : Plane),x∈P.side i → dist x (P.vertex v)<r → v=i ∨ v=P.successor i)
    (separation : ∀ v w : J,v≠w → 2*r≤dist (P.vertex v) (P.vertex w))
    {j i k : J} {y : Plane} (hs : y∈P.side j) (hi : P.nearFactor r i y≠0) (hk : P.nearFactor r k y≠0) : i=k := by
  obtain ⟨oi,v,vi,hv⟩ := P.near_source hr hi
  obtain ⟨ok,w,wk,hw⟩ := P.near_source hr hk
  obtain rfl : v=w := P.near_unique separation hv hw
  have ij : i≠j := fun e => oi (e ▸ hs)
  have kj : k≠j := fun e => ok (e ▸ hs)
  have vj := localized v j y hs hv
  rcases vi with v₁|v₁ <;> rcases wk with v₂|v₂ <;> rcases vj with v₃|v₃
  all_goals first | exact v₁.symm.trans v₂ | exact P.successor.injective (v₁.symm.trans v₂) |
      exact False.elim (ij (v₁.symm.trans v₃)) | exact False.elim (kj (v₂.symm.trans v₃)) |
      exact False.elim (ij (P.successor.injective (v₁.symm.trans v₃))) | exact False.elim (kj (P.successor.injective (v₂.symm.trans v₃)))

theorem weighted_angular_bound {r : ℝ} (hr : 0<r)
    (localized : ∀ v i (x : Plane),x∈P.side i → dist x (P.vertex v)<r → v=i ∨ v=P.successor i)
    (sep : ∀ v w : J,v≠w → 2*r≤dist (P.vertex v) (P.vertex w))
    (y : P.locus) (n : ℕ) : (∑ i,P.nearFactor r i y.val*P.columnMass i n y.val)≤P.cornerRate := by
  classical
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp y.property
  by_cases any : ∃ i,P.nearFactor r i y.val≠0
  · obtain ⟨i,hi⟩ := any
    rw [Finset.sum_eq_single i]
    · have hn : 0≤P.columnMass i n y.val := Finset.sum_nonneg fun k _ => column_nonneg _ _ (P.step_pos i n) _ _
      exact (mul_le_of_le_one_left hn (P.near_bounds ..).2).trans (P.angular_bound hr localized hj hi (n:=n))
    · intro k _ hki
      have h : P.nearFactor r k y.val=0 := by by_contra ne;exact hki (P.unique_target hr localized sep hj ne hi)
      rw [h,zero_mul]
    · simp
  · push_neg at any
    simpa only [any,zero_mul,Finset.sum_const_zero] using P.rate_nonneg
theorem near_vertex_zero {r : ℝ} (hr : 0<r)
    (sep : ∀ v w : J,v≠w → 2*r≤dist (P.vertex v) (P.vertex w)) (i v : J) :
    P.nearFactor r i (P.vertex v)=0 := by
  by_contra non
  obtain ⟨out,w,inc,close⟩ := P.near_source hr non
  have e : v=w := P.near_unique sep (by simpa using hr) close
  exact out ((P.vertex_mem_side_iff _ _).mpr (e ▸ inc))
end PolygonEquilibrium.Polygon
end

section
namespace PolygonEquilibrium.Polygon
open FullPolygonSphere Set Finset
variable {J : Type*} [Fintype J] [Nonempty J] (P : Polygon J)

def included (n : ℕ) (y : P.nodes n) : P.locus := siteIn P.vertex (P.vertex ∘ P.successor) n y
def coeff (i : J) (n : ℕ) (k : Fin (pieces n-1)) (y : P.nodes n) :=
  column (P.vertex i) (P.direction i) (P.step i n) y.val k.val
def interiorVariation (n : ℕ) (w : P.nodes n→ℝ) := ∑ i,∑ k,abs (w (P.interiorPoint i n k))
def Stationary (n : ℕ) (w : P.nodes n→ℝ) := ∃ c,∀ x : P.nodes n,(∑ y,w y*dist x.val y.val)=c
theorem weight_stationary (n : ℕ) : P.Stationary n (siteWeight (P.nodes n)) := by
  let i := Classical.arbitrary J
  have h : ∃ j,P.vertex j≠(P.vertex ∘ P.successor) j := ⟨i,fun eq => (P.distinctEnds i) (P.distinctVertices eq.symm)⟩
  exact ⟨_,(basic_weights _ (nondegenerate_grid _ _ h n)).2⟩
theorem coeff_nonneg (i : J) (n : ℕ) (k : Fin (pieces n-1)) (y : P.nodes n) : 0≤P.coeff i n k y :=
  column_nonneg _ _ (P.step_pos i n) _ _
theorem coeff_sum (i : J) (n : ℕ) (y : P.nodes n) : (∑ k,P.coeff i n k y)=P.columnMass i n y.val :=
  Fin.sum_univ_eq_sum_range (fun k => column (P.vertex i) (P.direction i) (P.step i n) y.val k) (pieces n-1)
theorem stencil (n : ℕ) (w : P.nodes n→ℝ) (sta : P.Stationary n w) (i : J) (k : Fin (pieces n-1)) :
    (∑ y,w y*P.coeff i n k y)=0 := by
  obtain ⟨c,constant⟩ := sta
  have ev (l : ℕ) (hl : l≤pieces n) : (∑ y : P.nodes n,w y * dist (P.node i n l) y.val)=c :=
    constant ⟨P.node i n l,P.node_mem i n l hl⟩
  unfold coeff column
  rw [←diff2_linear]
  unfold diff2 increment
  simp only [←P.node_eq]
  have kl := k.isLt
  rw [ev _ (by omega),ev _ (by omega),ev _ (by omega)]
  simp

theorem split_coeff (r : ℝ) (i : J) (n : ℕ) (k : Fin (pieces n-1)) (y : P.nodes n) :
    P.coeff i n k y=(if y=P.interiorPoint i n k then 1 else 0)+
      P.nearFactor r i y.val*P.coeff i n k y+P.farFactor r i (P.included n y)*P.coeff i n k y := by
  classical
  by_cases h : y.val∈P.side i
  · obtain ⟨j,_,eq⟩ := P.grid_on_side i n y.property h
    have iff : y=P.interiorPoint i n k ↔ j=k.val+1 := by
      constructor
      · intro same
        exact P.node_index i n (eq.trans (congrArg Subtype.val same))
      · intro same
        apply Subtype.ext
        change y.val=P.node i n (k.val+1)
        simpa only [same] using eq.symm
    have at_site := on_grid_column (P.vertex i) _ (P.direction_unit i) (P.step_pos i n) j k.val
    rw [←P.node_eq,eq] at at_site
    have far : P.farFactor r i (P.included n y)=0 := by unfold farFactor;exact if_pos h
    simpa only [coeff,nearFactor,far,if_pos h,zero_mul,add_zero,iff] using at_site
  · have neq : y≠P.interiorPoint i n k := by
      intro eq
      exact h (eq ▸ P.node_on_side _ _ _ (by have := k.isLt;omega))
    have far : P.farFactor r i (P.included n y)=1-P.cornerCut r i y.val := by unfold farFactor;exact if_neg h
    simp only [nearFactor,far,if_neg h,if_neg neq,zero_add]
    ring

theorem row_bound (r : ℝ) (i : J) (n : ℕ) (k : Fin (pieces n-1)) (w : P.nodes n→ℝ) (sta : P.Stationary n w)
    {ε : ℝ} (ep : 0≤ε) (small : ∀ t : Param,abs (∑ y,w y*P.regularFamily r i t (P.included n y))≤ε) :
    abs (w (P.interiorPoint i n k))≤(∑ y,abs (w y)*(P.nearFactor r i y.val*P.coeff i n k y))+P.step i n*ε := by
  classical
  let N := ∑ y,w y*(P.nearFactor r i y.val*P.coeff i n k y)
  let F := ∑ y,(w y*P.farFactor r i (P.included n y))*P.coeff i n k y
  have canceled : w (P.interiorPoint i n k)+N+F=0 := by
    rw [←P.stencil n w sta i k]
    conv_rhs => enter [2,y,2];rw [P.split_coeff r i n k y]
    simp only [mul_add,Finset.sum_add_distrib]
    simp [N,F,mul_ite,mul_assoc]
  have nbound : abs N≤∑ y,abs (w y)*(P.nearFactor r i y.val*P.coeff i n k y) := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    exact Finset.sum_le_sum (fun y _ => by rw [abs_mul,abs_of_nonneg (mul_nonneg (P.near_bounds ..).1 (P.coeff_nonneg ..))])
  have kp : (k.val:ℝ)+1+1≤(pieces n:ℝ) := by exact_mod_cast (show k.val+1+1≤pieces n by have := k.isLt;omega)
  have step : ((k.val:ℝ)+1+1)*P.step i n≤P.length i := by
    rw [step,←mul_div_assoc,div_le_iff₀ (by exact_mod_cast pieces_pos n)]
    nlinarith only [mul_le_mul_of_nonneg_right kp (P.length_pos i).le]
  have fb : abs F≤P.step i n*ε := P.far_column_bound r i (P.included n) w (P.step_pos i n) ep k.val step small
  have eq : w (P.interiorPoint i n k)= -(N+F) := by linarith only [canceled]
  rw [eq,abs_neg]
  exact (abs_add_le ..).trans (add_le_add nbound fb)

theorem interior_bound {r : ℝ} (hr : 0<r)
    (localized : ∀ v i (x : Plane),x∈P.side i → dist x (P.vertex v)<r → v=i ∨ v=P.successor i)
    (sep : ∀ v w : J,v≠w → 2*r≤dist (P.vertex v) (P.vertex w))
    (n : ℕ) (w : P.nodes n→ℝ) (sta : P.Stationary n w) {ε : ℝ} (ep : 0≤ε)
    (small : ∀ i (t : Param),abs (∑ y,w y*P.regularFamily r i t (P.included n y))≤ε) :
    P.interiorVariation n w≤P.cornerRate*P.interiorVariation n w+(∑ i,P.length i)*ε := by
  classical
  have hb := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => Finset.sum_le_sum (s:=Finset.univ) (fun k _ => P.row_bound r i n k w sta ep (small i)))
  let H (i : J) (y : P.nodes n) := P.nearFactor r i y.val*P.columnMass i n y.val
  let D (y : P.nodes n) := abs (w y)*(∑ i,H i y)
  have columns : (∑ i,∑ k : Fin (pieces n-1),∑ y,abs (w y)*(P.nearFactor r i y.val*P.coeff i n k y))=∑ y,D y := by
    trans ∑ i,∑ y,abs (w y)*H i y
    · apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => by dsimp only [H];rw [←P.coeff_sum,Finset.mul_sum,Finset.mul_sum]
    · rw [Finset.sum_comm]
      simp only [D,Finset.mul_sum]
  have ub (y : P.nodes n) : D y≤P.cornerRate*abs (w y) := by
    rw [mul_comm P.cornerRate]
    exact mul_le_mul_of_nonneg_left (P.weighted_angular_bound hr localized sep (P.included n y) n) (abs_nonneg _)
  have vz (v : J) : D (P.vertexSite n v)=0 := by simp only [D,H,vertexSite,P.near_vertex_zero hr sep,zero_mul,Finset.sum_const_zero,mul_zero]
  have ds : (∑ y,D y)≤P.cornerRate*P.interiorVariation n w := by
    rw [P.sum_nodes n D,interiorVariation,Finset.mul_sum]
    simp only [vz,Finset.sum_const_zero,zero_add]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun k _ => ub _)
  have steps (i : J) : (∑ _k : Fin (pieces n-1),P.step i n*ε)≤P.length i*ε := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ ep
    rw [step,←mul_div_assoc,div_le_iff₀ (by exact_mod_cast pieces_pos n)]
    have h : ((pieces n-1:ℕ):ℝ)≤(pieces n:ℝ) := by exact_mod_cast Nat.sub_le (pieces n) 1
    nlinarith only [mul_le_mul_of_nonneg_right h (P.length_pos i).le]
  simp only [Finset.sum_add_distrib] at hb
  rw [columns] at hb
  apply hb.trans
  rw [Finset.sum_mul]
  exact add_le_add ds (Finset.sum_le_sum fun i _ => steps i)
end PolygonEquilibrium.Polygon
end

section
namespace PolygonEquilibrium
open FullPolygonSphere Set Finset Filter MeasureTheory
open scoped Topology
theorem large_subsequence (T : ℕ→ℝ) (unbounded : ¬∃ C:ℝ,∀ n,T n≤C) :
    ∃ m : ℕ→ℕ,(∀ k,k≤m k) ∧ (∀ k:ℕ,(k:ℝ)+1<T (m k)) := by
  have chooseK (k : ℕ) : ∃ j,k≤j ∧ (k:ℝ)+1<T j := by
    by_contra! h
    let A := (Finset.range (k+1)).sup' (by simp) T
    apply unbounded
    refine ⟨max A ((k:ℝ)+1),fun j => ?_⟩
    by_cases kj : k≤j
    · exact (h j kj).trans (le_max_right ..)
    · exact (Finset.le_sup' T (Finset.mem_range.mpr (by omega : j<k+1))).trans (le_max_left ..)
  choose m hm hT using chooseK
  exact ⟨m,hm,hT⟩

namespace Polygon
variable {J : Type*} [Fintype J] [Nonempty J] (P : Polygon J)
def potential (n : ℕ) (w : P.nodes n→ℝ) (x : Plane) := ∑ y,w y*dist x y.val
theorem pot_lip (n : ℕ) (w : P.nodes n→ℝ) (x z : Plane) :
    abs (P.potential n w x-P.potential n w z)≤(∑ y,abs (w y))*dist x z := by
  simp only [potential,←Finset.sum_sub_distrib,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  exact Finset.sum_le_sum (fun y _ => by rw [←mul_sub,abs_mul];exact mul_le_mul_of_nonneg_left (abs_dist_sub_le ..) (abs_nonneg _))

theorem osc_small (n : ℕ) (w : P.nodes n→ℝ) (tv : (∑ y,abs (w y))≤1) (sta : P.Stationary n w)
    (x z : P.locus) :
    abs (P.potential n w x.val-P.potential n w z.val)≤2*longest P.vertex (P.vertex ∘ P.successor)/(2:ℝ)^n := by
  let L := longest P.vertex (P.vertex ∘ P.successor)
  have mesh (x : P.locus) := dyadic_mesh P.vertex (P.vertex ∘ P.successor) L (fun i => Finset.le_sup' (fun j => P.length j) (Finset.mem_univ i)) n x.property
  obtain ⟨a,ha,da⟩ := mesh x;obtain ⟨b,hb,db⟩ := mesh z
  obtain ⟨c,constant⟩ := sta
  have ea : P.potential n w a=c := constant ⟨a,ha⟩
  have eb : P.potential n w b=c := constant ⟨b,hb⟩
  have ya := (P.pot_lip n w x.val a).trans (mul_le_mul tv da dist_nonneg zero_le_one)
  have yb := (P.pot_lip n w z.val b).trans (mul_le_mul tv db dist_nonneg zero_le_one)
  rw [ea,one_mul] at ya
  rw [eb,one_mul] at yb
  rw [abs_le] at ya yb ⊢
  change - (2*L/(2:ℝ)^n)≤_ ∧ _≤(2*L/(2:ℝ)^n)
  rw [show 2*L/(2:ℝ)^n=2*(L/(2:ℝ)^n) by ring]
  constructor <;> linarith only [ya.1,ya.2,yb.1,yb.2]

theorem normalized_sequence (unbounded : ¬∃ C:ℝ,∀ n,weightVariation (P.nodes n)≤C) :
    ∃ m : ℕ→ℕ,∃ w : (k : ℕ)→P.nodes (m k)→ℝ,
      (∀ k,∑ y,abs (w k y)=1) ∧ (∀ k,P.Stationary (m k) (w k)) ∧
      ∀ g : P.locus→ℝ,Continuous g → Tendsto (fun k => ∑ y,w k y*g (P.included (m k) y)) atTop (𝓝 0) := by
  classical
  haveI : CompactSpace P.locus := isCompact_iff_compactSpace.mp (boundary_compact P.vertex (P.vertex ∘ P.successor))
  obtain ⟨m,hm,hT⟩ := large_subsequence _ unbounded
  let T (k : ℕ) := weightVariation (P.nodes (m k))
  let α (k : ℕ) := (T k)⁻¹
  let w (k : ℕ) (y : P.nodes (m k)) := α k * siteWeight (P.nodes (m k)) y
  have pos (k : ℕ) : 0<T k := (show 0<(k:ℝ)+1 by positivity).trans (hT k)
  have apos (k : ℕ) : 0<α k := inv_pos.mpr (pos k)
  have tv (k : ℕ) : (∑ y,abs (w k y))=1 := by
    simp only [w,abs_mul,abs_of_pos (apos _),←Finset.mul_sum]
    exact inv_mul_cancel₀ (pos k).ne'
  have sta (k : ℕ) : P.Stationary (m k) (w k) := by
    obtain ⟨c,hc⟩ := P.weight_stationary (m k)
    exact ⟨α k*c,fun y => by simp only [w,mul_assoc,←Finset.mul_sum,hc]⟩
  refine ⟨m,w,tv,sta,?_⟩
  obtain ⟨R,br⟩ := boundary_norm_bound P.vertex (P.vertex ∘ P.successor)
  let i := Classical.arbitrary J
  let z : P.locus := P.included 0 (P.vertexSite 0 i)
  apply atomic_weak_null (X:=P.locus) (f:=fun y : P.locus => y.val) continuous_subtype_val (MeasurableEmbedding.subtype_coe (boundary_compact P.vertex (P.vertex ∘ P.successor)).isClosed.measurableSet)
    br z (fun k => P.included (m k)) w (fun k => (tv k).le)
  · have m1 (k : ℕ) : (∑ y,w k y)=α k := by
      have ex : ∃ j,P.vertex j≠(P.vertex ∘ P.successor) j := ⟨i,fun e => P.distinctEnds i (P.distinctVertices e.symm)⟩
      have me := (basic_weights _ (nondegenerate_grid P.vertex (P.vertex ∘ P.successor) ex (m k))).1
      change (∑ y,siteWeight (P.nodes (m k)) y)=1 at me
      simp only [w,←Finset.mul_sum,me,mul_one]
    simp only [m1]
    apply squeeze_zero (fun k => (apos k).le) (fun k => (inv_le_inv₀ (pos k) (by positivity : 0<(k:ℝ)+1)).mpr (hT k).le)
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  · intro x
    let L := longest P.vertex (P.vertex ∘ P.successor)
    have mi : Tendsto m atTop atTop := tendsto_atTop_mono hm tendsto_id
    have zero : Tendsto (fun k => 2*L/(2:ℝ)^(m k)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv,←inv_pow,mul_zero,Function.comp_apply] using
        (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤2⁻¹) (by norm_num : (2:ℝ)⁻¹<1)).comp mi).const_mul (2*L))
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    exact squeeze_zero (fun _ => abs_nonneg _) (fun k => P.osc_small (m k) (w k) (tv k).le (sta k) x z) zero
end Polygon
end PolygonEquilibrium
end

section
namespace PolygonEquilibrium.Polygon
open FullPolygonSphere Set Finset Filter MeasureTheory FullPolygonStrictEnergy
open scoped Topology NNReal
variable {J : Type*} [Fintype J] [Nonempty J] (P : Polygon J)
theorem interior_vanish {r : ℝ} (hr : 0<r)
    (localized : ∀ v i (x : Plane),x∈P.side i → dist x (P.vertex v)<r → v=i ∨ v=P.successor i)
    (separation : ∀ v w : J,v≠w → 2*r≤dist (P.vertex v) (P.vertex w))
    (m : ℕ→ℕ) (w : (k : ℕ)→P.nodes (m k)→ℝ)
    (tv : ∀ k,∑ y,abs (w k y)=1) (sta : ∀ k,P.Stationary (m k) (w k))
    (weak : ∀ g : P.locus→ℝ,Continuous g → Tendsto (fun k => ∑ y,w k y*g (P.included (m k) y)) atTop (𝓝 0)) :
    Tendsto (fun k => P.interiorVariation (m k) (w k)) atTop (𝓝 0) := by
  classical
  haveI : CompactSpace P.locus := isCompact_iff_compactSpace.mp (boundary_compact P.vertex (P.vertex ∘ P.successor))
  let L := ∑ i,P.length i
  have Ln : 0≤L := Finset.sum_nonneg fun i _ => (P.length_pos i).le
  have gap := sub_pos.mpr P.rate_lt
  apply Metric.tendsto_nhds.mpr
  intro δ dp
  let ε := δ*(1-P.cornerRate)/(L+1)
  have ep : 0<ε := div_pos (mul_pos dp gap) (by linarith)
  have scale : (L+1)*ε=δ*(1-P.cornerRate) := by dsimp [ε];field_simp
  have e (i : J) : ∀ᶠ k in atTop,∀ t : Param,abs (∑ y,w k y*P.regularFamily r i t (P.included (m k) y))≤ε :=
    uniform_tests (fun k => P.included (m k)) w (fun k => (tv k).le) weak (P.regularFamily r i) (P.regular_continuous hr i) ep
  filter_upwards [Filter.eventually_all.mpr e] with k hk
  have h := P.interior_bound hr localized separation (m k) (w k) (sta k) ep.le hk
  change P.interiorVariation (m k) (w k)≤P.cornerRate*P.interiorVariation (m k) (w k)+L*ε at h
  have un : 0≤P.interiorVariation (m k) (w k) := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [Real.dist_eq,sub_zero,abs_of_nonneg un]
  apply lt_of_mul_lt_mul_left (a:=1-P.cornerRate) _ gap.le
  nlinarith only [h,scale,ep]

theorem vertex_vanish {r : ℝ} (hr : 0<r) (sep : ∀ v w : J,v≠w → 2*r≤dist (P.vertex v) (P.vertex w))
    (m : ℕ→ℕ) (w : (k : ℕ)→P.nodes (m k)→ℝ) (inside : Tendsto (fun k => P.interiorVariation (m k) (w k)) atTop (𝓝 0))
    (weak : ∀ g : P.locus→ℝ,Continuous g → Tendsto (fun k => ∑ y,w k y*g (P.included (m k) y)) atTop (𝓝 0)) (v : J) :
    Tendsto (fun k => w k (P.vertexSite (m k) v)) atTop (𝓝 0) := by
  classical
  let g (y : P.locus) := taper r (P.vertex v) y.val
  have cg : Continuous g := (taper_cont ..).comp continuous_subtype_val
  let sum (k : ℕ) := ∑ y,w k y*g (P.included (m k) y)
  have test (k : ℕ) (z : J) : g (P.included (m k) (P.vertexSite (m k) z))=if z=v then 1 else 0 := by
    change taper r (P.vertex v) (P.vertex z)=_
    split_ifs with h
    · subst z;exact taper_one hr (by simp [hr])
    · exact taper_off hr (by linarith only [sep z v h,hr])
  have err (k : ℕ) : abs (sum k-w k (P.vertexSite (m k) v))≤P.interiorVariation (m k) (w k) := by
    rw [show sum k=_ from P.sum_nodes (m k) (fun y => w k y*g (P.included (m k) y))]
    simp only [test,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,add_sub_cancel_left]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply Finset.sum_le_sum
    intro i _
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply Finset.sum_le_sum
    intro j _
    rw [abs_mul,abs_of_nonneg (taper_bounds ..).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (taper_bounds ..).2
  have dz := squeeze_zero (fun k => abs_nonneg (sum k-w k (P.vertexSite (m k) v))) err inside
  have dd := (tendsto_zero_iff_abs_tendsto_zero _).mpr dz
  have t := (weak g cg).sub dd
  simpa [sum] using t

theorem uniform_variation : ∃ C : ℝ≥0,∀ n,weightVariation (P.nodes n)≤(C:ℝ) := by
  classical
  suffices h : ∃ C:ℝ,∀ n,weightVariation (P.nodes n)≤C by
    obtain ⟨C,bc⟩ := h
    exact ⟨⟨max C 0,le_max_right ..⟩,fun n => (bc n).trans (le_max_left ..)⟩
  by_contra unbounded
  obtain ⟨m,w,tv,sta,weak⟩ := P.normalized_sequence unbounded
  obtain ⟨r,hr,localized,sep⟩ := P.separation_radius
  have int := P.interior_vanish hr localized sep m w tv sta weak
  have vertices (v : J) := (P.vertex_vanish hr sep m w int weak v).abs
  have total := (tendsto_finsetSum (s:=Finset.univ) (fun v _ => vertices v)).add int
  have eq (k : ℕ) : (∑ v,abs (w k (P.vertexSite (m k) v)))+P.interiorVariation (m k) (w k)=1 :=
    (P.sum_nodes (m k) (fun y => abs (w k y))).symm.trans (tv k)
  have limit : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 0) := by simpa only [eq,abs_zero,Finset.sum_const_zero,add_zero] using total
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds limit)

/-- Existence and uniqueness of a strict signed equilibrium on a polygon
boundary, constructed as a weak limit of actual dyadic distance weights. -/
theorem attained :
    ∃ s : SignedMeasure P.locus,s univ=1 ∧
      (∀ x,signedPotential ((↑) : P.locus→Plane) s x=supremum P.vertex (P.vertex ∘ P.successor)) ∧
      (∀ t : SignedMeasure P.locus,t univ=1 → t≠s →
        signedEnergy ((↑) : P.locus→Plane) t<signedEnergy ((↑) : P.locus→Plane) s) := by
  obtain ⟨C,h⟩ := P.uniform_variation
  let j := Classical.arbitrary J
  exact variation_attainment P.vertex (P.vertex ∘ P.successor) ⟨j,fun e => P.distinctEnds j (P.distinctVertices e.symm)⟩ C h
end PolygonEquilibrium.Polygon
end

section
namespace PolygonEquilibrium.Polygon
open FullPolygonSphere MeasureTheory FullPolygonStrictEnergy Set Filter
open scoped Topology RealInnerProductSpace
variable {J : Type*} [Fintype J] [Nonempty J] (P : Polygon J)
def along (i : J) (y : P.locus) := axial (P.vertex i) (P.direction i) y.val
def height (i : J) (y : P.locus) := transverse (P.vertex i) (P.direction i) y.val
def onSide (i : J) : Set P.locus := Subtype.val ⁻¹' P.side i
theorem onSide_measurable (i : J) : MeasurableSet (P.onSide i) := measurable_subtype_coe (P.side_compact i).isClosed.measurableSet
theorem along_cont (i : J) : Continuous (P.along i) := by unfold along axial;fun_prop
theorem height_cont (i : J) : Continuous (P.height i) := by unfold height transverse axial;fun_prop
theorem on_ray {i : J} {y : P.locus} (hy : y∈P.onSide i) :
    y.val=ray (P.vertex i) (P.direction i) (P.along i y) ∧ P.along i y∈Icc 0 (P.length i) := by
  obtain ⟨u,hu,eq⟩ := hy
  have es : y.val=ray (P.vertex i) (P.direction i) (u*P.length i) := eq.symm.trans (P.unit_param i u)
  have d : P.along i y=u*P.length i := by
    unfold along axial
    rw [es,ray,add_sub_cancel_left,real_inner_smul_left,real_inner_self_eq_norm_sq,P.direction_unit,one_pow,mul_one]
  rw [d]
  exact ⟨es,mul_nonneg hu.1 (P.length_pos i).le,mul_le_of_le_one_left (P.length_pos i).le hu.2⟩
def quotient (i : J) (t h : ℝ) (y : P.locus) :=
  (dist (ray (P.vertex i) (P.direction i) (t+h)) y.val-dist (ray (P.vertex i) (P.direction i) t) y.val)/h
def offSlope (i : J) (t : ℝ) (y : P.locus) : ℝ := by
  classical
  exact if y∈P.onSide i then 0 else lineSlope (P.along i y) (P.height i y) t
def rightSlope (i : J) (t : ℝ) (y : P.locus) : ℝ := by
  classical
  exact if y∈P.onSide i then (if P.along i y≤t then 1 else -1) else P.offSlope i t y
def offKernel (i : J) (t : ℝ) (y : P.locus) : ℝ := by
  classical
  exact if y∈P.onSide i then 0 else lineKernel (P.along i y) (P.height i y) t
def incrementStep (n : ℕ) : ℝ := 1/((n:ℝ)+1)
theorem incrementStep_pos (n : ℕ) : 0 < incrementStep n := by unfold incrementStep;positivity
theorem incrementStep_lim : Tendsto incrementStep atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
theorem quotient_limit (i : J) (t : ℝ) (ht : t∈Icc 0 (P.length i)) (y : P.locus) :
    Tendsto (fun n => P.quotient i t (incrementStep n) y) atTop (𝓝 (P.rightSlope i t y)) := by
  classical
  by_cases on : y∈P.onSide i
  · have id (s : ℝ) : dist (ray (P.vertex i) (P.direction i) s) y.val=abs (s-P.along i y) :=
      (congrArg (dist (ray (P.vertex i) (P.direction i) s)) (P.on_ray on).1).trans (ray_distance _ _ (P.direction_unit i) ..)
    simp only [quotient,id,rightSlope,if_pos on]
    by_cases le : P.along i y≤t
    · rw [if_pos le]
      apply tendsto_const_nhds.congr'
      filter_upwards with n
      have hp := incrementStep_pos n
      rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]
      field_simp
      ring
    · rw [if_neg le]
      have e := incrementStep_lim.eventually_lt_const (sub_pos.mpr (lt_of_not_ge le))
      apply tendsto_const_nhds.congr'
      filter_upwards [e] with n hn
      have hp := incrementStep_pos n
      rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
      field_simp
      ring
  · let a := P.vertex i
    let u := P.direction i
    let d := P.along i y
    let h := P.height i y
    have eq (t : ℝ) : dist (ray a u t) y.val=lineDist d h t := line_eq_geometry a u y.val (P.direction_unit i) t
    have pos : 0<lineDist d h t := by
      rw [←eq]
      apply dist_pos.mpr
      exact fun same => on ⟨_,(P.phys i t ht).property,(P.phys_node i ht).trans same⟩
    have lim : Tendsto incrementStep atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨incrementStep_lim,.of_forall incrementStep_pos⟩
    have der := (line_differential_at d h t pos).tendsto_slope_zero_right.comp lim
    simp only [rightSlope,offSlope,if_neg on]
    change Tendsto (fun n => (dist (ray a u (t+incrementStep n)) y.val-dist (ray a u t) y.val)/incrementStep n) atTop (𝓝 _)
    change Tendsto (fun n => (incrementStep n)⁻¹ * (lineDist d h (t+incrementStep n)-lineDist d h t)) atTop (𝓝 (lineSlope d h t)) at der
    simpa only [eq,div_eq_mul_inv,mul_comm] using der

theorem integrate_rightSlope (i : J) (t : ℝ) (ht : t∈Icc 0 (P.length i)) (μ : Measure P.locus) [IsFiniteMeasure μ] :
    Tendsto (fun n => ∫ y,P.quotient i t (incrementStep n) y ∂μ) atTop (𝓝 (∫ y,P.rightSlope i t y ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
  · intro n
    unfold quotient
    fun_prop
  · exact integrable_const _
  · intro n
    apply Eventually.of_forall
    intro y
    rw [quotient,Real.norm_eq_abs,abs_div,abs_of_pos (incrementStep_pos n),div_le_one (incrementStep_pos n)]
    apply (abs_dist_sub_le _ _ _).trans
    rw [ray_distance _ _ (P.direction_unit i),add_sub_cancel_left,abs_of_pos (incrementStep_pos n)]
  · exact .of_forall (P.quotient_limit i t ht)

theorem zero_derivative (i : J) (s : SignedMeasure P.locus) (eq : ∃ c,∀ x,signedPotential ((↑) : P.locus→Plane) s x=c)
    (t : ℝ) (ht : t∈Ioo 0 (P.length i)) :
    (∫ y,P.rightSlope i t y ∂plus s)=(∫ y,P.rightSlope i t y ∂minus s) := by
  obtain ⟨c,hc⟩ := eq
  have hc' (u : ℝ) (hu : u∈Icc 0 (P.length i)) :
      (∫ y : P.locus,dist (ray (P.vertex i) (P.direction i) u) y.val ∂plus s)-
      (∫ y : P.locus,dist (ray (P.vertex i) (P.direction i) u) y.val ∂minus s)=c := by
    let x : P.locus := ⟨_,Set.mem_iUnion.mpr ⟨i,(P.phys i u hu).val,(P.phys i u hu).property,rfl⟩⟩
    have h := hc x
    change (∫ y : P.locus,dist (P.atEdge i (P.phys i u hu).val) y.val ∂plus s)-
      (∫ y : P.locus,dist (P.atEdge i (P.phys i u hu).val) y.val ∂minus s)=c at h
    rwa [P.phys_node] at h
  have cont (a : Plane) : Continuous (fun y : P.locus => dist a y.val) := continuous_const.dist continuous_subtype_val
  haveI : CompactSpace P.locus := isCompact_iff_compactSpace.mp (boundary_compact P.vertex (P.vertex ∘ P.successor))
  have fi (a : Plane) (μ : Measure P.locus) [IsFiniteMeasure μ] := (cont a).integrable_of_hasCompactSupport (μ:=μ) (HasCompactSupport.of_compactSpace _)
  have lim := (P.integrate_rightSlope i t (Ioo_subset_Icc_self ht) (plus s)).sub (P.integrate_rightSlope i t (Ioo_subset_Icc_self ht) (minus s))
  have ev := incrementStep_lim.eventually_lt_const (sub_pos.mpr ht.2)
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique lim
  apply tendsto_const_nhds.congr'
  filter_upwards [ev] with n hn
  have pos := incrementStep_pos n
  have val := hc' (t+incrementStep n) ⟨by linarith [ht.1],by linarith⟩
  have init := hc' t (Ioo_subset_Icc_self ht)
  unfold quotient
  rw [integral_div,integral_div,integral_sub (fi _ _) (fi _ _),integral_sub (fi _ _) (fi _ _)]
  field_simp
  linarith only [val,init]
end PolygonEquilibrium.Polygon
end

section
namespace PolygonEquilibrium.Polygon
open FullPolygonSphere MeasureTheory FullPolygonStrictEnergy Set Filter
open scoped Topology ENNReal Interval
variable {J : Type*} [Fintype J] [Nonempty J] (P : Polygon J)
theorem offKernel_meas (i : J) : Measurable (Function.uncurry (P.offKernel i)) := by
  classical
  unfold offKernel Function.uncurry
  apply Measurable.ite ((P.onSide_measurable i).preimage measurable_snd) measurable_const
  unfold lineKernel lineDist
  have ma : Measurable (fun q : ℝ×P.locus => P.along i q.2) := (P.along_cont i).measurable.comp measurable_snd
  have mh : Measurable (fun q : ℝ×P.locus => P.height i q.2) := (P.height_cont i).measurable.comp measurable_snd
  fun_prop

theorem offKernel_nonneg (i : J) (t : ℝ) (y : P.locus) : 0≤P.offKernel i t y := by
  classical
  unfold offKernel
  split_ifs
  · exact le_rfl
  · exact line_kernel_nonneg _ (transverse_nonneg _ _ _ (P.direction_unit i)) _
theorem offSlope_meas (i : J) (t : ℝ) : Measurable (P.offSlope i t) := by
  classical
  unfold offSlope
  apply Measurable.ite (P.onSide_measurable i) measurable_const
  unfold lineSlope lineDist
  have ma := (P.along_cont i).measurable
  have mh := (P.height_cont i).measurable
  fun_prop
theorem offSlope_bound (i : J) (t : ℝ) (y : P.locus) : abs (P.offSlope i t y)≤1 := by
  classical
  unfold offSlope
  split_ifs
  · simp
  let d := P.along i y
  let h := P.height i y
  have hn : 0≤h := transverse_nonneg _ _ _ (P.direction_unit i)
  change abs (lineSlope d h t)≤_
  by_cases zero : lineDist d h t=0
  · simp [lineSlope,zero]
  have pos : 0<lineDist d h t := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm zero)
  rw [lineSlope,abs_div,abs_of_pos pos,div_le_one pos]
  apply (sq_le_sq₀ (abs_nonneg _) pos.le).mp
  rw [sq_abs,line_dist_sq d hn];linarith

theorem single_column (i : J) (y : P.locus) {a b : ℝ} (ha : 0≤a) (hab : a≤b) (hb : b≤P.length i) :
    IntegrableOn (fun t => P.offKernel i t y) (Ioc a b) ∧
    (∫ t in Ioc a b,P.offKernel i t y)=P.offSlope i b y-P.offSlope i a y := by
  classical
  by_cases on : y∈P.onSide i
  · simp [offKernel,offSlope,on]
  let d := P.along i y
  let h := P.height i y
  have hn : 0≤h := transverse_nonneg _ _ _ (P.direction_unit i)
  have range (t : ℝ) (ht : t∈Icc a b) : t∈Icc 0 (P.length i) := ⟨ha.trans ht.1,ht.2.trans hb⟩
  have pos (t : ℝ) (ht : t∈Icc a b) : 0<lineDist d h t := by
    rw [←show dist (ray (P.vertex i) (P.direction i) t) y.val=lineDist d h t from line_eq_geometry _ _ _ (P.direction_unit i) t]
    apply dist_pos.mpr
    exact fun same => on ⟨_,(P.phys i t (range t ht)).property,(P.phys_node i (range t ht)).trans same⟩
  have ct : ContinuousOn (lineKernel d h) (Icc a b) := by
    unfold lineKernel
    apply continuousOn_const.div _ (fun t ht => pow_ne_zero _ (pos t ht).ne')
    unfold lineDist
    fun_prop
  have inte : IntegrableOn (lineKernel d h) (Icc a b) volume := ct.integrableOn_Icc
  have diff := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=b) (f:=lineSlope d h)
    (fun t ht => slope_differential_at d h t hn (pos t (by rwa [uIcc_of_le hab] at ht)))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (inte.mono_set Ioc_subset_Icc_self))
  simp only [offKernel,offSlope,if_neg on]
  exact ⟨inte.mono_set Ioc_subset_Icc_self,(intervalIntegral.integral_of_le hab).symm.trans diff⟩

def kernelMeasure (i : J) (μ : Measure P.locus) :=
  (volume.restrict (Ioc 0 (P.length i))).withDensity (fun t => ∫⁻ y,ENNReal.ofReal (P.offKernel i t y) ∂μ)
theorem kernel_ac (i : J) (μ : Measure P.locus) : P.kernelMeasure i μ≪volume :=
  (withDensity_absolutelyContinuous ..).trans Measure.restrict_le_self.absolutelyContinuous

theorem density_interval (i : J) (μ : Measure P.locus) [IsFiniteMeasure μ] {a b : ℝ}
    (ha : 0≤a) (hab : a≤b) (hb : b≤P.length i) :
    P.kernelMeasure i μ (Ioc a b)=ENNReal.ofReal (∫ y,P.offSlope i b y-P.offSlope i a y ∂μ) := by
  have sub : Ioc a b⊆Ioc 0 (P.length i) := Ioc_subset_Ioc ha hb
  rw [kernelMeasure,withDensity_apply _ measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr sub]
  have int (t : ℝ) : Integrable (P.offSlope i t) μ := bounded_integral (P.offSlope_meas i t) (fun y => by simpa [Real.norm_eq_abs] using P.offSlope_bound i t y)
  have nn (y : P.locus) : 0≤P.offSlope i b y-P.offSlope i a y := by
    rw [←(P.single_column i y ha hab hb).2];exact integral_nonneg (fun t => P.offKernel_nonneg ..)
  rw [ofReal_integral_eq_lintegral_ofReal (f:=fun y => P.offSlope i b y-P.offSlope i a y) ((int b).sub (int a)) (.of_forall nn),
    lintegral_lintegral_swap (P.offKernel_meas i).ennreal_ofReal.aemeasurable]
  apply lintegral_congr
  intro y
  rw [←ofReal_integral_eq_lintegral_ofReal (P.single_column i y ha hab hb).1 (.of_forall (fun t => P.offKernel_nonneg ..)),(P.single_column i y ha hab hb).2]

instance kernel_finite (i : J) (μ : Measure P.locus) [IsFiniteMeasure μ] : IsFiniteMeasure (P.kernelMeasure i μ) := by
  constructor
  have m : P.kernelMeasure i μ univ=P.kernelMeasure i μ (Ioc 0 (P.length i)) := by
    unfold kernelMeasure
    rw [withDensity_apply _ MeasurableSet.univ,withDensity_apply _ measurableSet_Ioc,Measure.restrict_univ,Measure.restrict_restrict measurableSet_Ioc,inter_self]
  rw [m,P.density_interval i μ le_rfl (P.length_pos i).le le_rfl]
  exact ENNReal.ofReal_lt_top
theorem density_real_interval (i : J) (μ : Measure P.locus) [IsFiniteMeasure μ] {a b : ℝ}
    (ha : 0≤a) (hab : a≤b) (hb : b≤P.length i) :
    (P.kernelMeasure i μ).real (Ioc a b)=(∫ y,P.offSlope i b y ∂μ)-(∫ y,P.offSlope i a y ∂μ) := by
  have int (t : ℝ) : Integrable (P.offSlope i t) μ := bounded_integral (P.offSlope_meas i t) (fun y => by simpa [Real.norm_eq_abs] using P.offSlope_bound i t y)
  have nn (y : P.locus) : 0≤P.offSlope i b y-P.offSlope i a y := by
    rw [←(P.single_column i y ha hab hb).2]
    exact integral_nonneg (fun t => P.offKernel_nonneg ..)
  rw [Measure.real,P.density_interval i μ ha hab hb,ENNReal.toReal_ofReal (integral_nonneg nn),integral_sub (int b) (int a)]
end PolygonEquilibrium.Polygon
end

section
namespace PolygonEquilibrium
open MeasureTheory Set Filter
open scoped ENNReal
theorem interval_localization (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {L : ℝ}
    (localEq : ∀ a b:ℝ,0<a → a<b → b<L → μ (Ioc a b)=ν (Ioc a b)) :
    μ.restrict (Ioo 0 L)=ν.restrict (Ioo 0 L) := by
  let V := {p : ℚ×ℚ // 0<(p.1:ℝ) ∧ (p.2:ℝ)<L}
  let S (v : V) : Set ℝ := Ioc (v.val.1:ℝ) (v.val.2:ℝ)
  have union : Ioo 0 L=⋃ v,S v := by
    ext x
    constructor
    · intro h
      obtain ⟨a,ha,ax⟩ := exists_rat_btwn h.1
      obtain ⟨b,xb,hb⟩ := exists_rat_btwn h.2
      exact mem_iUnion.mpr ⟨⟨(a,b),ha,hb⟩,ax,xb.le⟩
    · intro h
      obtain ⟨v,hv⟩ := mem_iUnion.mp h
      exact ⟨v.property.1.trans hv.1,hv.2.trans_lt v.property.2⟩
  rw [union,Measure.restrict_iUnion_congr]
  intro v
  apply Measure.ext_of_Ioc
  intro a b ab
  rw [Measure.restrict_apply measurableSet_Ioc,Measure.restrict_apply measurableSet_Ioc]
  change μ (Ioc a b∩Ioc (v.val.1:ℝ) (v.val.2:ℝ))=ν (Ioc a b∩Ioc (v.val.1:ℝ) (v.val.2:ℝ))
  rw [Ioc_inter_Ioc]
  by_cases h : max a (v.val.1:ℝ)<min b (v.val.2:ℝ)
  · exact localEq _ _ (v.property.1.trans_le (le_max_right ..)) h ((min_le_right ..).trans_lt v.property.2)
  · simp [Ioc_eq_empty_of_le (le_of_not_gt h)]

namespace Polygon
open FullPolygonSphere FullPolygonStrictEnergy
variable {J : Type*} [Fintype J] [Nonempty J] (P : Polygon J)
def projectionPart (i : J) (μ : Measure P.locus) := (μ.restrict (P.onSide i)).map (P.along i)
instance project_finite (i : J) (μ : Measure P.locus) [IsFiniteMeasure μ] : IsFiniteMeasure (P.projectionPart i μ) :=
  inferInstanceAs (IsFiniteMeasure ((μ.restrict (P.onSide i)).map (P.along i)))
theorem projected_mass (i : J) (μ : Measure P.locus) {B : Set ℝ} (mb : MeasurableSet B) :
    (P.projectionPart i μ).real B=μ.real ((P.along i ⁻¹' B)∩P.onSide i) := by
  simp only [Measure.real,projectionPart,Measure.map_apply (P.along_cont i).measurable mb,
    Measure.restrict_apply ((P.along_cont i).measurable mb)]

theorem rightSlope_int (i : J) (t : ℝ) (μ : Measure P.locus) [IsFiniteMeasure μ] : Integrable (P.rightSlope i t) μ := by
  classical
  apply bounded_integral (k:=1)
  · unfold rightSlope
    exact Measurable.ite (P.onSide_measurable i) (Measurable.ite (measurableSet_le (P.along_cont i).measurable measurable_const) measurable_const measurable_const) (P.offSlope_meas i t)
  · intro y
    unfold rightSlope
    split_ifs <;> try norm_num
    exact P.offSlope_bound i t y

theorem slope_increment (i : J) (μ : Measure P.locus) [IsFiniteMeasure μ] {a b : ℝ}
    (ha : 0≤a) (hab : a≤b) (hb : b≤P.length i) :
    (∫ y,P.rightSlope i b y ∂μ)-(∫ y,P.rightSlope i a y ∂μ)=
    2*(P.projectionPart i μ).real (Ioc a b)+(P.kernelMeasure i μ).real (Ioc a b) := by
  classical
  let B := (P.along i ⁻¹' Ioc a b)∩P.onSide i
  have mb : MeasurableSet B := ((P.along_cont i).measurable measurableSet_Ioc).inter (P.onSide_measurable i)
  have eq (y : P.locus) : P.rightSlope i b y-P.rightSlope i a y=B.indicator (fun _ => (2:ℝ)) y+(P.offSlope i b y-P.offSlope i a y) := by
    by_cases on : y∈P.onSide i
    · by_cases lo : P.along i y≤a
      · simp [B,rightSlope,offSlope,on,lo,lo.trans hab,not_lt.mpr lo]
      · by_cases hi : P.along i y≤b
        · norm_num [B,rightSlope,offSlope,on,lo,hi,lt_of_not_ge lo]
        · norm_num [B,rightSlope,offSlope,on,lo,hi]
    · simp [B,rightSlope,on]
  have fi (t : ℝ) : Integrable (P.offSlope i t) μ := bounded_integral (P.offSlope_meas i t) (fun y => by simpa [Real.norm_eq_abs] using P.offSlope_bound i t y)
  rw [←integral_sub (P.rightSlope_int i b μ) (P.rightSlope_int i a μ)]
  simp_rw [eq]
  have diff : Integrable (fun y => P.offSlope i b y-P.offSlope i a y) μ := (fi b).sub (fi a)
  rw [integral_add ((integrable_const (2:ℝ)).indicator mb) diff,integral_indicator mb,setIntegral_const,smul_eq_mul,
    integral_sub (fi b) (fi a),P.density_real_interval i μ ha hab hb,P.projected_mass i μ measurableSet_Ioc]
  dsimp only [B]
  ring

def augmented (i : J) (μ : Measure P.locus) := P.projectionPart i μ+P.projectionPart i μ+P.kernelMeasure i μ
instance aug_finite (i : J) (μ : Measure P.locus) [IsFiniteMeasure μ] : IsFiniteMeasure (P.augmented i μ) := by unfold augmented;infer_instance
theorem aug_real (i : J) (μ : Measure P.locus) [IsFiniteMeasure μ] (B : Set ℝ) :
    (P.augmented i μ).real B=2*(P.projectionPart i μ).real B+(P.kernelMeasure i μ).real B := by
  unfold augmented
  rw [measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _),measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _)]
  ring

theorem augmented_equality (i : J) (s : SignedMeasure P.locus) (eq : ∃ c,∀ x,signedPotential ((↑) : P.locus→Plane) s x=c) :
    (P.augmented i (plus s)).restrict (Ioo 0 (P.length i))=(P.augmented i (minus s)).restrict (Ioo 0 (P.length i)) := by
  apply interval_localization
  intro a b ha hab hb
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (P.augmented i (plus s)).real _=(P.augmented i (minus s)).real _
  rw [P.aug_real,P.aug_real,←P.slope_increment i (plus s) ha.le hab.le hb.le,←P.slope_increment i (minus s) ha.le hab.le hb.le,
    P.zero_derivative i s eq b ⟨ha.trans hab,hb⟩,P.zero_derivative i s eq a ⟨ha,hab.trans hb⟩]

def edgeDensity (i : J) (s : SignedMeasure P.locus) (t : ℝ) :=
    (((P.kernelMeasure i (minus s)).rnDeriv volume t).toReal-((P.kernelMeasure i (plus s)).rnDeriv volume t).toReal)/2
theorem density_integrable (i : J) (s : SignedMeasure P.locus) : Integrable (P.edgeDensity i s) volume :=
  (Measure.integrable_toReal_rnDeriv.sub Measure.integrable_toReal_rnDeriv).div_const 2

theorem edge_representation (i : J) (s : SignedMeasure P.locus) (eq : ∃ c,∀ x,signedPotential ((↑) : P.locus→Plane) s x=c)
    {B : Set ℝ} (mb : MeasurableSet B) (inside : B⊆Ioo 0 (P.length i)) :
    s ((P.along i ⁻¹' B)∩P.onSide i)=∫ t in B,P.edgeDensity i s t := by
  have aug := congrArg (fun μ : Measure ℝ => μ.real B) (P.augmented_equality i s eq)
  simp only [Measure.real,Measure.restrict_apply mb,inter_eq_left.mpr inside] at aug
  change (P.augmented i (plus s)).real B=(P.augmented i (minus s)).real B at aug
  rw [P.aug_real,P.aug_real,P.projected_mass i (plus s) mb,P.projected_mass i (minus s) mb] at aug
  rw [s.apply_eq_posPart_real_sub_negPart_real (((P.along_cont i).measurable mb).inter (P.onSide_measurable i))]
  unfold edgeDensity
  rw [integral_div,integral_sub Measure.integrable_toReal_rnDeriv.integrableOn Measure.integrable_toReal_rnDeriv.integrableOn,
    Measure.setIntegral_toReal_rnDeriv (P.kernel_ac ..),Measure.setIntegral_toReal_rnDeriv (P.kernel_ac ..)]
  linarith
end Polygon
end PolygonEquilibrium
end

section
namespace PolygonEquilibrium.Polygon
open scoped Classical
open FullPolygonSphere MeasureTheory FullPolygonStrictEnergy Set
open scoped BigOperators
variable {J : Type*} [Fintype J] [Nonempty J] (P : Polygon J)
def cornerPoint (v : J) : P.locus := ⟨P.vertex v,Set.mem_iUnion.mpr ⟨v,0,left_mem_Icc.mpr zero_le_one,P.left_end v⟩⟩
def openSide (i : J) : Set P.locus := P.onSide i∩(P.along i ⁻¹' Ioo 0 (P.length i))
def edgeTimes (i : J) (S : Set P.locus) := Ioo 0 (P.length i)∩(ray (P.vertex i) (P.direction i) ⁻¹' (Subtype.val '' S))
def piece : J ⊕ J→Set P.locus := Sum.elim (fun i => {P.cornerPoint i}) (P.openSide)
theorem openSide_meas (i : J) : MeasurableSet (P.openSide i) := (P.onSide_measurable i).inter ((P.along_cont i).measurable measurableSet_Ioo)
theorem times_meas (i : J) {S : Set P.locus} (ms : MeasurableSet S) : MeasurableSet (P.edgeTimes i S) := by
  have me := MeasurableEmbedding.subtype_coe (boundary_compact P.vertex (P.vertex ∘ P.successor)).isClosed.measurableSet
  apply measurableSet_Ioo.inter
  exact (me.measurableSet_image.mpr ms).preimage (by unfold ray;fun_prop)
theorem times_correspond (i : J) (S : Set P.locus) :
    (P.along i ⁻¹' P.edgeTimes i S)∩P.onSide i=S∩P.openSide i := by
  ext y
  constructor
  · rintro ⟨⟨range,⟨z,hz,ez⟩⟩,on⟩
    have eq : z=y := Subtype.ext (ez.trans (P.on_ray on).1.symm)
    exact ⟨eq ▸ hz,on,range⟩
  · rintro ⟨hy,on,range⟩
    exact ⟨⟨range,⟨y,hy,(P.on_ray on).1⟩⟩,on⟩

theorem vertex_out (v i : J) : P.cornerPoint v∉P.openSide i := by
  intro h
  have es := (P.vertex_mem_side_iff v i).mp h.1
  have coord := h.2
  change P.along i (P.cornerPoint v)∈Ioo 0 (P.length i) at coord
  rcases es with eq|eq
  · rw [eq] at coord
    simp [along,cornerPoint,axial] at coord
  · rw [eq] at coord
    have val : P.along i (P.cornerPoint (P.successor i))=P.length i := by
      unfold along axial cornerPoint
      change inner ℝ (P.vertex (P.successor i)-P.vertex i) (P.direction i)=P.length i
      rw [direction,real_inner_smul_right,real_inner_self_eq_norm_sq,←P.length_eq]
      field_simp
    exact coord.2.ne val

theorem pieces_disjoint : Pairwise (fun i j : J⊕J => Disjoint (P.piece i) (P.piece j)) := by
  rintro (i|i) (j|j) ne
  · apply Set.disjoint_singleton.mpr
    exact fun eq => ne (congrArg Sum.inl (P.distinctVertices (congrArg Subtype.val eq)))
  · exact Set.disjoint_singleton_left.mpr (P.vertex_out i j)
  · exact Set.disjoint_singleton_right.mpr (P.vertex_out j i)
  · apply Set.disjoint_left.mpr
    intro y hi hj
    obtain ⟨a,ha,ea⟩ := hi.1
    obtain ⟨b,hb,eb⟩ := hj.1
    have inter := P.simple (fun h => ne (congrArg Sum.inr h)) ha hb (ea.trans eb.symm)
    rcases inter.1 with rfl|rfl
    · have eq : y=P.cornerPoint i := Subtype.ext (ea.symm.trans (P.left_end i))
      exact P.vertex_out i i (eq ▸ hi)
    · have eq : y=P.cornerPoint (P.successor i) := Subtype.ext (ea.symm.trans (P.right_end i))
      exact P.vertex_out _ i (eq ▸ hi)

theorem pieces_cover : (⋃ j,P.piece j)=univ := by
  apply Set.eq_univ_of_forall
  intro y
  obtain ⟨i,hy⟩ := Set.mem_iUnion.mp y.property
  have on : y∈P.onSide i := hy
  obtain ⟨rayEq,ha⟩ := P.on_ray on
  apply Set.mem_iUnion.mpr
  rcases ha.1.eq_or_lt with at0|lo
  · refine ⟨Sum.inl i,Subtype.ext ?_⟩
    change y.val=P.vertex i
    simpa [ray,←at0] using rayEq
  rcases ha.2.eq_or_lt with atL|hi
  · refine ⟨Sum.inl (P.successor i),Subtype.ext ?_⟩
    have endEq := P.unit_param i 1
    rw [P.right_end,one_mul] at endEq
    exact (rayEq.trans (congrArg (ray (P.vertex i) (P.direction i)) atL)).trans endEq.symm
  · exact ⟨Sum.inr i,on,lo,hi⟩

theorem density_and_atoms (s : SignedMeasure P.locus) (eq : ∃ c,∀ x,signedPotential ((↑) : P.locus→Plane) s x=c) :
    ∃ f : J→ℝ→ℝ,(∀ i,Integrable (f i) volume) ∧
      ∀ S : Set P.locus,MeasurableSet S →
        s S=(∑ i,∫ t in P.edgeTimes i S,f i t)+(∑ i,if P.cornerPoint i∈S then s {P.cornerPoint i} else 0) := by
  classical
  refine ⟨fun i => P.edgeDensity i s,fun i => P.density_integrable i s,?_⟩
  intro S ms
  let F (k : J⊕J) := S∩P.piece k
  have mf (k : J⊕J) : MeasurableSet (F k) := by cases k with
    | inl i => exact ms.inter (measurableSet_singleton _)
    | inr i => exact ms.inter (P.openSide_meas i)
  have dis : Pairwise (fun i j => Disjoint (F i) (F j)) := fun _ _ hij => (P.pieces_disjoint hij).mono inter_subset_right inter_subset_right
  have cover : (⋃ j,F j)=S := by simp only [F,←Set.inter_iUnion,P.pieces_cover,inter_univ]
  have sum := s.of_disjoint_iUnion mf dis
  rw [cover,tsum_fintype,Fintype.sum_sum_type] at sum
  have atoms (i : J) : s (F (Sum.inl i))=if P.cornerPoint i∈S then s {P.cornerPoint i} else 0 := by
    by_cases h : P.cornerPoint i∈S <;> simp [F,piece,h]
  have edges (i : J) : s (F (Sum.inr i))=∫ t in P.edgeTimes i S,P.edgeDensity i s t := by
    rw [←P.edge_representation i s eq (P.times_meas i ms) inter_subset_left,P.times_correspond]
    rfl
  simpa only [atoms,edges,add_comm] using sum
end PolygonEquilibrium.Polygon
end

section
namespace PolygonEquilibrium.Polygon
open scoped Classical
open FullPolygonSphere MeasureTheory FullPolygonStrictEnergy Set
variable {J : Type*} [Fintype J] [Nonempty J] (P : Polygon J)

/-- On every polygon boundary a unique signed mass-one Borel measure
strictly maximizes chordal distance energy. Its entire measure equals a
finite sum of vertex atoms and arclength densities on the open sides. -/
theorem boundary_maximizer :
    ∃ s : SignedMeasure P.locus,s univ=1 ∧
      signedEnergy ((↑) : P.locus→Plane) s=supremum P.vertex (P.vertex ∘ P.successor) ∧
      (∀ t : SignedMeasure P.locus,t univ=1 → t≠s → signedEnergy ((↑) : P.locus→Plane) t<signedEnergy ((↑) : P.locus→Plane) s) ∧
      (∃ f : J→ℝ→ℝ,(∀ i,Integrable (f i) volume) ∧ ∀ S : Set P.locus,MeasurableSet S →
        s S=(∑ i,∫ t in P.edgeTimes i S,f i t)+(∑ i,if P.cornerPoint i∈S then s {P.cornerPoint i} else 0)) ∧
      ∀ n,0≤supremum P.vertex (P.vertex ∘ P.successor)-gridValue (P.nodes n) ∧
        supremum P.vertex (P.vertex ∘ P.successor)-gridValue (P.nodes n)≤2*longest P.vertex (P.vertex ∘ P.successor)*(s.totalVariation.real univ)^2/(2:ℝ)^n := by
  obtain ⟨s,ms,c,maximal⟩ := P.attained
  let a := P.vertex
  let b := P.vertex ∘ P.successor
  have mem : signedEnergy ((↑) : P.locus→Plane) s∈boundaryValues a b := ⟨s,ms,rfl⟩
  have em : signedEnergy ((↑) : P.locus→Plane) s=supremum a b := by
    apply le_antisymm (le_csSup (boundaryValues_bdd a b) mem)
    apply csSup_le (s:=boundaryValues a b) ⟨_,mem⟩
    rintro _ ⟨t,mt,rfl⟩
    by_cases ne : t=s
    · exact ne ▸ le_rfl
    · exact (maximal t mt ne).le
  let v := Classical.arbitrary J
  have nondegenerate : ∃ i,a i≠b i := ⟨v,fun eq => P.distinctEnds v (P.distinctVertices eq.symm)⟩
  exact ⟨s,ms,em,maximal,P.density_and_atoms s ⟨_,c⟩,fun n => geometric_tail a b nondegenerate s ms em n⟩
end PolygonEquilibrium.Polygon
end

section
namespace PolygonEquilibrium
open FullPolygonSphere Set
open scoped RealInnerProductSpace
def squareNext : Equiv.Perm (Fin 4) where
  toFun := ![1,2,3,0]
  invFun := ![3,0,1,2]
  left_inv := by decide
  right_inv := by decide
def squareVertex (i : Fin 4) : Plane := WithLp.toLp 2 ![(![0,1,1,0] : Fin 4→ℝ) i,(![0,0,1,1] : Fin 4→ℝ) i]
theorem squareX (i : Fin 4) (t : ℝ) : edge (squareVertex i) (squareVertex (squareNext i)) t 0=![t,1,1-t,0] i := by
  fin_cases i <;> simp [edge,squareVertex,squareNext] <;> ring
theorem squareY (i : Fin 4) (t : ℝ) : edge (squareVertex i) (squareVertex (squareNext i)) t 1=![0,t,1,1-t] i := by
  fin_cases i <;> simp [edge,squareVertex,squareNext] <;> ring
def square : Polygon (Fin 4) where
  vertex := squareVertex
  successor := squareNext
  distinctVertices := by
    intro i j h
    have x := congrArg (fun p : Plane => p 0) h
    have y := congrArg (fun p : Plane => p 1) h
    fin_cases i <;> fin_cases j <;> first | rfl | solve | norm_num [squareVertex] at x | norm_num [squareVertex] at y
  distinctEnds := by decide
  longCycles := by decide
  simple := by
    intro i j ne s t hs ht eq
    have x := congrArg (fun p : Plane => p 0) eq
    have y := congrArg (fun p : Plane => p 1) eq
    dsimp only at x y
    rw [squareX,squareX] at x
    rw [squareY,squareY] at y
    fin_cases i <;> fin_cases j <;> simp at ne x y <;> constructor <;>
      first | left;linarith | right;linarith
  corners := by
    intro i
    rw [real_inner_smul_left,real_inner_smul_right]
    have orth : ⟪squareVertex (squareNext i)-squareVertex i,squareVertex (squareNext.symm i)-squareVertex i⟫=0 := by
      rw [PiLp.inner_apply,Fin.sum_univ_two]
      fin_cases i <;> norm_num [squareVertex,squareNext,Real.inner_apply]
    simp [orth]
def unitSquareBoundary : Set Plane := {p | p 0∈Icc 0 1 ∧ p 1∈Icc 0 1 ∧ (p 0=0 ∨ p 0=1 ∨ p 1=0 ∨ p 1=1)}
theorem square_boundary : square.locus=unitSquareBoundary := by
  ext p
  constructor
  · intro hp
    obtain ⟨i,t,ht,rfl⟩ := Set.mem_iUnion.mp hp
    change _∈Icc 0 1 ∧ _∈Icc 0 1 ∧ (_=0 ∨ _=1 ∨ _=0 ∨ _=1)
    change edge (squareVertex i) (squareVertex (squareNext i)) t 0∈Icc 0 1 ∧ edge (squareVertex i) (squareVertex (squareNext i)) t 1∈Icc 0 1 ∧ _
    simp only [squareX,squareY]
    fin_cases i <;> simp_all [Set.mem_Icc,square,Function.comp_apply,squareX,squareY] <;> try constructor <;> linarith [ht.1,ht.2]
  · rintro ⟨hx,hy,border⟩
    have point (i : Fin 4) (t : ℝ) (ht : t∈Icc 0 1)
        (x : (![t,1,1-t,0] : Fin 4→ℝ) i=p 0) (y : (![0,t,1,1-t] : Fin 4→ℝ) i=p 1) : p∈square.locus := by
      apply Set.mem_iUnion.mpr
      refine ⟨i,t,ht,?_⟩
      ext k
      fin_cases k
      · exact (squareX i t).trans x
      · exact (squareY i t).trans y
    rcases border with west|east|south|north
    · exact point 3 (1-p 1) ⟨by linarith [hy.2],by linarith [hy.1]⟩ (by simpa using west.symm) (by simp)
    · exact point 1 (p 1) hy (by simpa using east.symm) rfl
    · exact point 0 (p 0) hx rfl (by simpa using south.symm)
    · exact point 2 (1-p 0) ⟨by linarith [hx.2],by linarith [hx.1]⟩ (by simp) (by simpa using north.symm)
end PolygonEquilibrium
end
