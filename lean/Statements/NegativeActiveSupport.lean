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
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section
noncomputable section

section
namespace FinchSphere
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

end FinchSphere
end

section
namespace FinchSphere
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

end FinchSphere
end

section
namespace FinchCutLine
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

end FinchCutLine
end

section
namespace FinchStrictEnergy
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
end FinchStrictEnergy
end

section
namespace FinchStrictEnergy
open MeasureTheory Set FinchSphere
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
end FinchStrictEnergy
end

section
namespace FinchStrictEnergy
open FinchSphere MeasureTheory Set Filter Function
open scoped RealInnerProductSpace Topology
variable {ι X : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace X]
abbrev slices (ι : Type*) [Fintype ι] := Sphere ι × ℝ
abbrev sliceMeasure (ι : Type*) [Fintype ι] (R : ℝ) : Measure (slices ι) :=
  (area ι).prod (FinchCutLine.interval (-R) R)
def halfspace (p : X→Space ι) (z : slices ι) (x : X) := FinchCutLine.cut ⟪p x,z.1.val⟫ z.2

theorem measurable_halfspace {p : X→Space ι} (hp : Measurable p) :
    Measurable (uncurry (halfspace p)) := by
  unfold halfspace FinchCutLine.cut uncurry
  apply Measurable.ite _ measurable_const measurable_const
  exact measurableSet_lt (continuous_inner.measurable.comp ((hp.comp measurable_snd).prodMk (measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)))) (measurable_snd.comp measurable_fst)

theorem halfspace_bit (p : X→Space ι) (z : slices ι) (x : X) : halfspace p z x=0 ∨ halfspace p z x=1 := by
  unfold halfspace FinchCutLine.cut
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
    unfold halfspace FinchCutLine.cut
    apply Measurable.ite _ measurable_const measurable_const
    exact measurableSet_lt (continuous_inner.measurable.comp (measurable_const.prodMk (measurable_subtype_coe.comp measurable_fst))) measurable_snd
  have f := bounded_integral (ν:=sliceMeasure ι R) (((m x).sub (m y)).pow_const 2) (fun z => bounded_sep (halfspace_bit p) z x y)
  change Integrable (fun z : slices ι => sep (halfspace p) z x y) ((area ι).prod (FinchCutLine.interval (-R) R)) at f
  rw [integral_prod _ f]
  have line (u : Sphere ι) : (∫ s,sep (halfspace p) (u,s) x y ∂FinchCutLine.interval (-R) R)=|⟪u.val,p x-p y⟫| := by
    rw [inner_sub_right,real_inner_comm (p x) u.val,real_inner_comm (p y) u.val]
    exact FinchCutLine.separation (projected_bounded hr u x) (projected_bounded hr u y)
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
end FinchStrictEnergy
end

section
namespace FinchStrictEnergy
open MeasureTheory Set FinchSphere Function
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
end FinchStrictEnergy
end

section
namespace FinchStrictEnergy
open FinchSphere MeasureTheory Set
variable {ι X : Type*} [Fintype ι] [Nonempty ι]
theorem compact_equilibrium {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {p : X→Space ι} (hp : Topology.IsEmbedding p)
    {s : SignedMeasure X} (hs : s univ=1) (const : ∃ c,∀ x,signedPotential p s x=c) :
    (∀ t : SignedMeasure X,t univ=1 → t≠s → signedEnergy p t<signedEnergy p s) ∧
    (∀ t : SignedMeasure X,t univ=1 → (∃ c,∀ x,signedPotential p t x=c) → s=t) := by
  have ck : IsCompact (Set.range p) := isCompact_range hp.continuous
  obtain ⟨R,hR⟩ := (ck.image continuous_norm).bddAbove
  have bound (x : X) : ‖p x‖≤R := hR ⟨p x,⟨x,rfl⟩,rfl⟩
  have me := hp.measurableEmbedding ck.isClosed.measurableSet
  obtain ⟨u,hu⟩ := (NormedSpace.sphere_nonempty (E:=Space ι) (x:=0)).mpr (zero_le_one : (0:ℝ)≤1)
  exact ⟨fun _ ht ne => strictly_optimal me bound ⟨u,hu⟩ hs ht const ne,
    fun _ ht c => equilibrium_unique me bound ⟨u,hu⟩ hs ht const c⟩

def roundMeasure (ι : Type*) [Fintype ι] [Nonempty ι] := (uniformArea ι).toSignedMeasure

theorem round_equilibrium :
    (roundMeasure ι) univ=1 ∧
    (∃ c,∀ x : Sphere ι,signedPotential Subtype.val (roundMeasure ι) x=c) ∧
    (∀ t : SignedMeasure (Sphere ι),t univ=1 → t≠roundMeasure ι →
      signedEnergy Subtype.val t<signedEnergy Subtype.val (roundMeasure ι)) ∧
    (∀ t : SignedMeasure (Sphere ι),t univ=1 → (∃ c,∀ x,signedPotential Subtype.val t x=c) → t=roundMeasure ι) := by
  let μ := uniformArea ι
  let j : JordanDecomposition (Sphere ι) := ⟨μ,0,Measure.MutuallySingular.zero_right⟩
  have eq : (roundMeasure ι).toJordanDecomposition=j := SignedMeasure.toJordanDecomposition_eq (by simp [roundMeasure,j,JordanDecomposition.toSignedMeasure,μ])
  have h : roundMeasure ι univ=1 := by simp [roundMeasure,Measure.toSignedMeasure_apply_measurable MeasurableSet.univ]
  have c : ∃ c,∀ x : Sphere ι,signedPotential Subtype.val (roundMeasure ι) x=c := by
    obtain ⟨z,hz⟩ := (NormedSpace.sphere_nonempty (E:=Space ι) (x:=0)).mpr (zero_le_one : (0:ℝ)≤1)
    refine ⟨FinchSphere.potential μ ⟨z,hz⟩,fun x => ?_⟩
    simpa [signedPotential,plus,minus,eq,j,distancePotential,FinchSphere.potential,μ] using sphere_equilibrium x ⟨z,hz⟩
  have r := compact_equilibrium (p:=((↑) : Sphere ι→Space ι)) Topology.IsEmbedding.subtypeVal h c
  exact ⟨h,c,r.1,fun t ht ct => (r.2 t ht ct).symm⟩
end FinchStrictEnergy
end

section
namespace FinchDistance
open Matrix Finset
variable {J : Type*} [Fintype J] [DecidableEq J]
def realMat (A : Matrix J J ℚ) : Matrix J J ℝ := fun i j => (A i j : ℝ)

theorem row_bound (A : Matrix J J ℝ) {B : ℝ} (hb : ∀ i,∑ j,|A i j|≤B) (v : J→ℝ) :
    ‖A *ᵥ v‖≤B*‖v‖ := by
  by_cases empty : IsEmpty J
  · haveI := empty
    simp [Subsingleton.elim v 0]
  haveI : Nonempty J := not_isEmpty_iff.mp empty
  have bn : 0≤B := (Finset.sum_nonneg fun j _ => abs_nonneg _).trans (hb (Classical.arbitrary J))
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg bn (norm_nonneg _))).mpr
  intro i
  change |∑ j,A i j*v j|≤_
  calc
    _ ≤ ∑ j,|A i j*v j| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ j,|A i j| *‖v‖ := Finset.sum_le_sum fun j _ => by
      rw [abs_mul];exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (abs_nonneg _)
    _ ≤ B*‖v‖ := by rw [←Finset.sum_mul];exact mul_le_mul_of_nonneg_right (hb i) (norm_nonneg v)

theorem nearby_solution (hc : Fintype.card J≤7) (A : Matrix J J ℝ) (A₀ R : Matrix J J ℚ)
    (last : J) (pert : ∀ i j,|A i j-(A₀ i j:ℝ)|≤1/5000000)
    (rows : ∀ i,∑ j,|R i j|≤1)
    (res : ∀ i j,|(if i=j then 1 else 0)-∑ k,R i k*A₀ k j|≤1/10000000) :
    ∃ p : J→ℝ, A *ᵥ p=Pi.single last 1 ∧ ∀ i, |p i-(R i last : ℝ)|≤1/100000 := by
  classical
  let H := realMat R
  let S := realMat A₀
  let D := (1 : Matrix J J ℝ)-H*A
  have rr (i : J) : ∑ j, |H i j| ≤ 1 := by dsimp [H,realMat];exact_mod_cast rows i
  have res' (i j : J) : |(if i=j then (1:ℝ) else 0)-∑ k,H i k*S k j|≤1/10000000 := by
    dsimp [H,S,realMat]
    have h := res i j
    by_cases eq : i=j
    · simp only [eq,ite_true] at h ⊢
      have c := (Rat.cast_le (K:=ℝ)).mpr h
      push_cast at c
      exact c
    · simp only [eq,ite_false] at h ⊢
      have c := (Rat.cast_le (K:=ℝ)).mpr h
      push_cast at c
      exact c
  have entry (i j : J) : |D i j|≤3/10000000 := by
    have eq : D i j=((if i=j then 1 else 0)-∑ k,H i k*S k j)-(∑ k,H i k*(A k j-S k j)) := by
      simp only [D,Matrix.sub_apply,Matrix.one_apply,Matrix.mul_apply,mul_sub,Finset.sum_sub_distrib]
      ring
    rw [eq]
    have second : |∑ k,H i k*(A k j-S k j)|≤1/5000000 := by
      calc
        _ ≤ ∑ k,|H i k*(A k j-S k j)| := Finset.abs_sum_le_sum_abs ..
        _ ≤ ∑ k,|H i k| *(1/5000000) := Finset.sum_le_sum (fun k _ => by rw [abs_mul];gcongr;exact pert k j)
        _ ≤ _ := by rw [←Finset.sum_mul];nlinarith only [rr i]
    apply (abs_sub _ _).trans
    linarith only [res' i j,second]
  have bound (v : J→ℝ) : ‖D *ᵥ v‖≤(1/1000000*3)*‖v‖ := by
    apply row_bound
    intro i
    calc
      _ ≤ ∑ _ : J,(3/10000000:ℝ) := Finset.sum_le_sum fun j _ => entry i j
      _ ≤ _ := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        have bound : (Fintype.card J : ℝ)≤7 := by exact_mod_cast hc
        linarith
  have formula (v : J→ℝ) : D *ᵥ v=v-H *ᵥ (A *ᵥ v) := by simp [D,Matrix.sub_mulVec,Matrix.mulVec_mulVec]
  have inj : Function.Injective A.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    change A *ᵥ v=0 at hv
    have b := bound v
    rw [formula,hv,Matrix.mulVec_zero,sub_zero] at b
    exact norm_eq_zero.mp (by linarith [norm_nonneg v])
  obtain ⟨p,hp⟩ := LinearMap.injective_iff_surjective.mp inj (Pi.single last 1)
  change A *ᵥ p=Pi.single last 1 at hp
  let r (i : J) := H i last
  have eq : H *ᵥ Pi.single last 1=r := by ext i;simp [Matrix.mulVec,dotProduct,r,Pi.single_apply]
  have rn : ‖r‖≤1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    exact (Finset.single_le_sum (fun k _ => abs_nonneg (H i k)) (Finset.mem_univ last)).trans (rr i)
  have diff := bound p
  rw [formula,hp,eq] at diff
  have pn : ‖p‖≤‖p-r‖+‖r‖ := by simpa using norm_add_le (p-r) r
  refine ⟨p,hp,fun i => ?_⟩
  have a : |p i-(R i last : ℝ)|≤‖p-r‖ := norm_le_pi_norm (p-r) i
  linarith only [a,diff,pn,rn]
end FinchDistance
end

section
namespace FinchDistance
open Matrix Finset
abbrev Seven := Fin 7
abbrev Six := Fin 6
def coords : Seven→Fin 3→ℤ := ![![2, 2, 3],
   ![3, 9, 0],
   ![6, 7, 0],
   ![7, 7, 5],
   ![7, 8, 1],
   ![8, 5, 8],
   ![8, 6, 2]]
def squared (i j : Seven) : ℤ := ∑ k,(coords i k-coords j k)^2
def grid : Seven→Seven→ℚ := fun i j =>
  ((![![0, 76811457478, 70710678118, 73484692283, 80622577482, 83666002653, 72801098892],
   ![76811457478, 0, 36055512754, 67082039324, 42426406871, 102469507659, 61644140029],
   ![70710678118, 36055512754, 0, 50990195135, 17320508075, 84852813742, 30000000000],
   ![73484692283, 67082039324, 50990195135, 0, 41231056256, 37416573867, 33166247903],
   ![80622577482, 42426406871, 17320508075, 41231056256, 0, 76811457478, 24494897427],
   ![83666002653, 102469507659, 84852813742, 37416573867, 76811457478, 0, 60827625302],
   ![72801098892, 61644140029, 30000000000, 33166247903, 24494897427, 60827625302, 0]] : Seven→Seven→ℤ) i j : ℚ)/10000000000
def fullR : Matrix Seven Seven ℚ := fun i j =>
  ((![![-995075995, 346201388, 369903783, 88187068, -335410732, 316033269, 2607168963],
   ![346201388, -1645680252, 950073004, 283202935, 550033631, -88451420, 3025500598],
   ![369903783, 950073004, -4046214176, -261218196, 2209076387, -142469895, -89077663],
   ![88187068, 283202935, -261218196, -2789348655, 645624410, 1182101283, -1124805964],
   ![-335410732, 550033631, 2209076387, 645624410, -4300160817, -60592804, 1184440337],
   ![316033269, -88451420, -142469895, 1182101283, -60592804, -1475758845, 3876429568],
   ![210161219, -395379287, 920849092, 851451154, 1291429925, 269138412, 520344161]] : Seven→Seven→ℤ) i j : ℚ)/10000000000
def activeR : Matrix Six Six ℚ := fun i j =>
  ((![![-992287904, 355155032, 361645200, -314998897, 353406168, 2571607492],
   ![355155032, -1616926621, 923551486, 615583962, 31567479, 2911298901],
   ![361645200, 923551486, -4021751495, 2148614658, -253171855, 16258679],
   ![-314998897, 615583962, 2148614658, -4150724182, 213017109, 924092034],
   ![353406168, 31567479, -253171855, 213017109, -974794780, 3399746752],
   ![237080400, -308931339, 841112006, 1488507350, 629975878, 176996142]] : Six→Six→ℤ) i j : ℚ)/10000000000
def active : Six→Seven := ![0,1,2,4,5,6]

def eqMat {J R : Type*} [DecidableEq J] [Sub R] [One R] (D : Matrix J J R) (l : J) :
    Matrix J J R := fun i j => if i=l then 1 else D i j-D l j

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem grid_checked :
    ∀ i j,0≤grid i j ∧ grid i j≤20 ∧ (grid i j)^2≤(squared i j:ℚ) ∧
      (squared i j:ℚ)≤(grid i j+1/10000000000)^2 := by decide +kernel

def rowsCertified {J : Type*} [Fintype J] [DecidableEq J] (D R : Matrix J J ℚ) (l : J) :=
  (∀ i,∑ j,|R i j|≤1) ∧
  (∀ i j,abs ((if i=j then 1 else 0)-∑ k,R i k*eqMat D l k j)≤1/10000000)
instance {J : Type*} [Fintype J] [DecidableEq J] (D R : Matrix J J ℚ) (l : J) :
    Decidable (rowsCertified D R l) := by unfold rowsCertified;infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem full_checked : rowsCertified grid fullR 6 := by unfold rowsCertified; decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem active_checked : rowsCertified (fun i j => grid (active i) (active j)) activeR 5 := by unfold rowsCertified; decide +kernel

set_option maxRecDepth 20000 in
theorem weights_checked :
    -(9/1000:ℚ)<fullR 2 6-1/100000 ∧ fullR 2 6+1/100000< -(8/1000:ℚ) ∧
    16/10000<activeR 2 5-1/100000 ∧ activeR 2 5+1/100000<17/10000 ∧
    (∀ i,1/100000<activeR i 5 ∧ activeR i 5<1/2) ∧
    (∑ j,(grid 3 (active j)-grid 6 (active j))*activeR j 5)< -(2/5:ℚ) := by decide +kernel

def center (i : Seven) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun k => (coords i k:ℝ))

theorem center_inj : Function.Injective center := by
  have chk : Function.Injective coords := by decide +kernel
  intro i j h
  apply chk
  funext k
  have he := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z k) h
  change (coords i k:ℝ)=(coords j k:ℝ) at he
  exact_mod_cast he

theorem center_dist (i j : Seven) : dist (center i) (center j)=Real.sqrt (squared i j:ℝ) := by
  have sq : ‖center i-center j‖^2=(squared i j:ℝ) := by
    rw [←real_inner_self_eq_norm_sq]
    rw [PiLp.inner_apply]
    simp [squared,center,Real.inner_apply,pow_two]
  rw [dist_eq_norm,←sq,Real.sqrt_sq (norm_nonneg _)]

theorem grid_error (i j : Seven) : |dist (center i) (center j)-(grid i j:ℝ)|≤1/10000000000 := by
  obtain ⟨nonneg,_,lower,upper⟩ := grid_checked i j
  have nn : 0≤(grid i j:ℝ) := by exact_mod_cast nonneg
  have a : (grid i j:ℝ)^2≤(squared i j:ℝ) := by exact_mod_cast lower
  have b : (squared i j:ℝ)≤((grid i j:ℝ)+1/10000000000)^2 := by
    have h := (Rat.cast_le (K:=ℝ)).mpr upper
    push_cast at h
    exact h
  have sq : (dist (center i) (center j))^2=(squared i j:ℝ) := by
    rw [center_dist,Real.sq_sqrt ((sq_nonneg (grid i j:ℝ)).trans a)]
  apply abs_le.mpr
  constructor <;> nlinarith [dist_nonneg (x:=center i) (y:=center j)]
end FinchDistance
end

section
namespace FinchDistance
open Matrix Finset
abbrev kerRow {J : Type*} [Fintype J] (D : Matrix J J ℝ) (p : J→ℝ) (i : J) := ∑ j,D i j*p j

theorem recover_weights {J : Type*} [Fintype J] [DecidableEq J] (card : Fintype.card J≤7)
    (idx : J→Seven) (l : J) (R : Matrix J J ℚ) (cert : rowsCertified (fun i j => grid (idx i) (idx j)) R l)
    (D : Matrix Seven Seven ℝ) (near : ∀ i j,|D i j-(grid i j:ℝ)|≤1/10000000) :
    ∃ p : J→ℝ, (∑ i,p i)=1 ∧ (∀ i, (∑ j,D (idx i) (idx j)*p j)=∑ j,D (idx l) (idx j)*p j) ∧
      ∀ i,|p i-(R i l:ℝ)|≤1/100000 := by
  let F : Matrix J J ℝ := fun i j => D (idx i) (idx j)
  let Q : Matrix J J ℚ := fun i j => grid (idx i) (idx j)
  have pert (i j : J) : |eqMat F l i j-((eqMat Q l i j : ℚ):ℝ)|≤1/5000000 := by
    by_cases h : i=l
    · simp [eqMat,h]
    · simp only [eqMat,h,ite_false,Rat.cast_sub,F,Q]
      have e : D (idx i) (idx j)-D (idx l) (idx j)-
          ((grid (idx i) (idx j):ℝ)-grid (idx l) (idx j))=
          (D (idx i) (idx j)-grid (idx i) (idx j))-(D (idx l) (idx j)-grid (idx l) (idx j)) := by ring
      rw [e]
      have a := near (idx i) (idx j);have b := near (idx l) (idx j)
      rw [abs_le] at a b ⊢
      constructor <;> linarith [a.1,a.2,b.1,b.2]
  obtain ⟨p,eq,tr⟩ := nearby_solution card (eqMat F l) (eqMat Q l) R l pert cert.1 cert.2
  have rows (i : J) := congrFun eq i
  refine ⟨p,?_,?_,tr⟩
  · simpa [Matrix.mulVec,dotProduct,eqMat,Pi.single_apply] using rows l
  · intro i
    by_cases h : i=l
    · rw [h]
    · have hi := rows i
      simpa [Matrix.mulVec,dotProduct,eqMat,h,Ne.symm h,Pi.single_apply,F,sub_mul,Finset.sum_sub_distrib,sub_eq_zero] using hi

def extendWeights (p : Six→ℝ) : Seven→ℝ := ![p 0,p 1,p 2,0,p 3,p 4,p 5]

theorem extended_sum (p : Six→ℝ) (f : Seven→ℝ) :
    (∑ j,f j*extendWeights p j)=∑ j,f (active j)*p j := by
  simp [Fin.sum_univ_succ,extendWeights,active]
theorem extended_active (p : Six→ℝ) (i : Six) : extendWeights p (active i)=p i := by
  fin_cases i <;> rfl
theorem active_range : ∀ i : Seven,i≠3 → ∃ j : Six,active j=i := by decide +kernel

structure Weights (D : Matrix Seven Seven ℝ) where
  signed : Seven→ℝ
  positive : Seven→ℝ
  signedMass : (∑ i,signed i)=1
  positiveMass : (∑ i,positive i)=1
  signedConst : ∀ i,kerRow D signed i=kerRow D signed 6
  positiveConst : ∀ i,i≠3 → kerRow D positive i=kerRow D positive 6
  inactiveGap : kerRow D positive 3 < kerRow D positive 6
  absent : positive 3=0
  supported : ∀ i,i≠3 → 0<positive i
  signedThird : -(9/1000:ℝ)<signed 2 ∧ signed 2< -(8/1000:ℝ)
  positiveThird : 16/10000<positive 2 ∧ positive 2<17/10000

theorem inactive_bound (D : Matrix Seven Seven ℝ) (near : ∀ i j,|D i j-(grid i j:ℝ)|≤1/10000000)
    (p : Six→ℝ) (tr : ∀ j,|p j-(activeR j 5:ℝ)|≤1/100000) :
    (∑ j,(D 3 (active j)-D 6 (active j))*p j)<0 := by
  let d (j : Six) := D 3 (active j)-D 6 (active j)
  let q (j : Six) := (grid 3 (active j):ℝ)-grid 6 (active j)
  let r (j : Six) := (activeR j 5:ℝ)
  have k := weights_checked
  have neg : (∑ j,q j*r j)< -(2/5:ℝ) := by dsimp [q,r];have lifted := (Rat.cast_lt (K:=ℝ)).mpr k.2.2.2.2.2; push_cast at lifted; exact lifted
  have row (j : Six) : d j*p j≤q j*r j+1/1000 := by
    have l := abs_le.mp (near 3 (active j)); have s := abs_le.mp (near 6 (active j))
    have close : |d j-q j|≤1/5000000 := by dsimp [d,q];rw [abs_le];constructor <;> linarith [l.1,l.2,s.1,s.2]
    have qr : |q j|≤20 := by
      have one : 0≤(grid 3 (active j):ℝ) ∧ (grid 3 (active j):ℝ)≤20 :=
        ⟨by exact_mod_cast (grid_checked 3 _).1,by exact_mod_cast (grid_checked 3 _).2.1⟩
      have two : 0≤(grid 6 (active j):ℝ) ∧ (grid 6 (active j):ℝ)≤20 :=
        ⟨by exact_mod_cast (grid_checked 6 _).1,by exact_mod_cast (grid_checked 6 _).2.1⟩
      dsimp [q];rw [abs_le];constructor <;> linarith [one.1,one.2,two.1,two.2]
    have rat := k.2.2.2.2.1 j
    have low : 1/100000<r j := by dsimp [r];have lifted := (Rat.cast_lt (K:=ℝ)).mpr rat.1; push_cast at lifted; exact lifted
    have top : r j<1/2 := by dsimp [r];have lifted := (Rat.cast_lt (K:=ℝ)).mpr rat.2; push_cast at lifted; exact lifted
    have er := tr j
    have pb : |p j|≤1 := by rw [abs_le] at er ⊢;change -_≤p j-r j ∧ _ at er;constructor <;> linarith [er.1,er.2]
    have one := mul_le_mul close pb (abs_nonneg _) (by norm_num)
    have two := mul_le_mul qr (tr j) (abs_nonneg _) (by norm_num)
    have oe := le_abs_self ((d j-q j)*p j)
    have te := le_abs_self (q j*(p j-r j))
    rw [abs_mul] at oe te
    change |q j| * |p j-r j|≤_ at two
    nlinarith only [one,two,oe,te]
  have bound := Finset.sum_le_sum (s:=univ) (fun j _ => row j)
  rw [Finset.sum_add_distrib] at bound
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at bound
  change (∑ j,d j*p j)<0
  linarith

/-- The exact finite certificate is stable under all entrywise perturbations
of size 10⁻⁷ from the checked rational distance grid. -/
theorem weights_exist (D : Matrix Seven Seven ℝ) (near : ∀ i j,|D i j-(grid i j:ℝ)|≤1/10000000) :
    Nonempty (Weights D) := by
  obtain ⟨p,mp,fp,tp⟩ := recover_weights (J:=Seven) (by norm_num) id 6 fullR full_checked D near
  obtain ⟨q,mq,fq,tq⟩ := recover_weights (J:=Six) (by norm_num) active 5 activeR active_checked D near
  let Q := extendWeights q
  have pos (j : Six) : 0<q j := by
    have a : 1/100000<(activeR j 5:ℝ) := by have lifted := (Rat.cast_lt (K:=ℝ)).mpr (weights_checked.2.2.2.2.1 j).1; push_cast at lifted; exact lifted
    linarith [(abs_le.mp (tq j)).1]
  have mass : (∑ i,Q i)=1 := by simpa [Q] using (extended_sum q (fun _ => (1:ℝ))).trans (by simpa using mq)
  refine ⟨⟨p,Q,mp,mass,fp,?_,?_,rfl,?_,?_,?_⟩⟩
  · intro i hi
    obtain ⟨j,rfl⟩ := active_range i hi
    unfold kerRow
    rw [extended_sum,extended_sum]
    exact fq j
  · unfold kerRow
    rw [extended_sum,extended_sum]
    have gap := inactive_bound D near q tq
    simpa [sub_mul,Finset.sum_sub_distrib,sub_neg] using gap
  · intro i hi
    obtain ⟨j,rfl⟩ := active_range i hi
    rw [show Q (active j)=q j from extended_active q j]
    exact pos j
  · have s := abs_le.mp (tp 2)
    have a : -(9/1000:ℝ)<(fullR 2 6:ℝ)-1/100000 := by have lifted := (Rat.cast_lt (K:=ℝ)).mpr weights_checked.1; push_cast at lifted; exact lifted
    have b : (fullR 2 6:ℝ)+1/100000< -(8/1000:ℝ) := by have lifted := (Rat.cast_lt (K:=ℝ)).mpr weights_checked.2.1; push_cast at lifted; exact lifted
    constructor <;> linarith [s.1,s.2]
  · change 16/10000<q 2 ∧ q 2<17/10000
    have s := abs_le.mp (tq 2)
    have a : (16/10000:ℝ)<(activeR 2 5:ℝ)-1/100000 := by have lifted := (Rat.cast_lt (K:=ℝ)).mpr weights_checked.2.2.1; push_cast at lifted; exact lifted
    have b : (activeR 2 5:ℝ)+1/100000<17/10000 := by have lifted := (Rat.cast_lt (K:=ℝ)).mpr weights_checked.2.2.2.1; push_cast at lifted; exact lifted
    constructor <;> linarith [s.1,s.2]
end FinchDistance
end

section
namespace FinchDistance
open MeasureTheory Set Finset FinchStrictEnergy FinchSphere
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
  FinchStrictEnergy.bounded_integral (measurable_const.dist hp) (fun y => by rw [Real.norm_eq_abs,abs_of_nonneg dist_nonneg];exact (dist_le_norm_add_norm _ _).trans (add_le_add (hr x) (hr y)))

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
end FinchDistance
end

section
namespace FinchDistance
open MeasureTheory Set Finset FinchStrictEnergy FinchSphere Filter
open scoped ENNReal
variable {X ι : Type*} [MeasurableSpace X] [Fintype ι] [Nonempty ι]

structure Optimizers (tag : X→Seven) (p : X→Space ι) (fiber : Seven→Measure X) where
  signed : SignedMeasure X
  probability : Measure X
  isProb : IsProbabilityMeasure probability
  signedMass : signed univ=1
  constantPotential : ∃ c,∀ x,signedPotential p signed x=c
  signedMax : ∀ t : SignedMeasure X,t univ=1 → t≠signed → signedEnergy p t<signedEnergy p signed
  positiveMax : ∀ t : Measure X,IsProbabilityMeasure t → t≠probability → distEnergy p t t<distEnergy p probability probability
  signedDensity : ℝ
  positiveDensity : ℝ
  negative : -(9/1000:ℝ)<signedDensity ∧ signedDensity< -(8/1000:ℝ)
  positive : 16/10000<positiveDensity ∧ positiveDensity<17/10000
  thirdFiber : ∀ S : Set X,MeasurableSet S → (∀ x∈S,tag x=2) →
    signed S=signedDensity*(fiber 2).real S ∧ probability.real S=positiveDensity*(fiber 2).real S

theorem optimizer_criterion (tag : X→Seven) (fiber : Seven→Measure X) [∀ i,IsProbabilityMeasure (fiber i)]
    (localized : ∀ i,∀ᵐ x ∂fiber i,tag x=i) {p : X→Space ι} (hp : MeasurableEmbedding p)
    {R : ℝ} (hr : ∀ x,‖p x‖≤R) (e : Sphere ι)
    (D : Matrix Seven Seven ℝ) (distances : ∀ x j,distancePotential p (fiber j) x=D (tag x) j)
    (weights : Weights D) : Nonempty (Optimizers tag p fiber) := by
  let P := mix weights.positive fiber
  let s := mixedSigned weights.signed fiber
  have pos (i : Seven) : 0≤weights.positive i := by
    by_cases h : i=3
    · rw [h,weights.absent]
    · exact (weights.supported _ h).le
  have pmass : P.real univ=1 := by
    rw [mix_real_apply _ _ _ MeasurableSet.univ]
    simpa only [probReal_univ,mul_one,max_eq_left (pos _)] using weights.positiveMass
  haveI : IsProbabilityMeasure P := isProbabilityMeasure_iff_real.mpr pmass
  have smass : s univ=1 := by
    rw [signed_mix_apply _ _ _ MeasurableSet.univ]
    simpa only [probReal_univ,mul_one] using weights.signedMass
  have signedConstant (x : X) : signedPotential p s x=kerRow D weights.signed 6 := by
    rw [signed_mix_potential _ _ hp.measurable hr]
    simp_rw [distances]
    simpa [kerRow,mul_comm] using weights.signedConst (tag x)
  have pValue (x : X) : distancePotential p P x=kerRow D weights.positive (tag x) := by
    unfold distancePotential
    rw [mix_integral _ _ (fun j => dist_integrable hp.measurable hr _ x)]
    change ∑ j,max (weights.positive j) 0*distancePotential p (fiber j) x=_
    simp only [distances,max_eq_left (pos _),kerRow,mul_comm]
  let c := kerRow D weights.positive 6
  have pBound (x : X) : distancePotential p P x≤c := by
    rw [pValue]
    by_cases h : tag x=3
    · rw [h]; exact weights.inactiveGap.le
    · exact (weights.positiveConst _ h).le
  have self : distEnergy p P P=c := by
    rw [←(potential_fubini hp.measurable hr P P).1]
    rw [mix_integral _ _ (fun i => (potential_fubini hp.measurable hr (fiber i) P).2.1)]
    have val (i : Seven) : (∫ x,distancePotential p P x ∂fiber i)=kerRow D weights.positive i := by
      have eq : distancePotential p P=ᵐ[ fiber i ] fun _ => kerRow D weights.positive i := by
        filter_upwards [localized i] with x hx
        rw [pValue,hx]
      simp [integral_congr_ae eq]
    calc
      _ = ∑ i,weights.positive i*c := by
        apply Finset.sum_congr rfl
        intro i _
        rw [max_eq_left (pos i),val]
        by_cases z : i=3
        · simp [z,weights.absent]
        · exact congrArg (weights.positive i*·) (weights.positiveConst i z)
      _ = _ := by rw [←Finset.sum_mul,weights.positiveMass,one_mul]
  refine ⟨⟨s,P,inferInstance,smass,⟨_,signedConstant⟩,
    fun _ ht ne => strictly_optimal hp hr e smass ht ⟨_,signedConstant⟩ ne,
    fun t prob ne => probability_optimal hp hr e P t self pBound ne,_,_,weights.signedThird,weights.positiveThird,?_⟩⟩
  intro U hU hu
  have off (j : Seven) (hj : j≠2) : (fiber j).real U=0 := by
    have z : Uᶜ∈ae (fiber j) := (localized j).mono (fun x hx h => hj (hx ▸ hu x h))
    have emp : fiber j U=0 := by simpa only [not_not,Set.setOf_mem_eq] using ae_iff.mp z
    simp [Measure.real,emp]
  have select (a : Seven→ℝ) : (∑ j,a j*(fiber j).real U)=a 2*(fiber 2).real U := by
    rw [Finset.sum_eq_single 2] <;> simp +contextual [off]
  constructor
  · rw [signed_mix_apply _ _ _ hU,select]
  · rw [mix_real_apply _ _ _ hU,select,max_eq_left (pos 2)]
end FinchDistance
end

section
namespace FinchDistance
open FinchSphere MeasureTheory Finset Set
open scoped RealInnerProductSpace
abbrev AmbientIndex (J : Type*) := Fin 3 ⊕ J×Fin 2
abbrev E17 (J : Type*) [Fintype J] := Space (AmbientIndex J)
abbrev RingParam := Sphere (Fin 2)
variable {J : Type*} [Fintype J] [DecidableEq J]

def horizontal (x : Space (Fin 3)) : E17 J := WithLp.toLp 2 (Sum.elim x.ofLp (fun _ => 0))
def vertical (i : J) (x : Space (Fin 2)) : E17 J :=
  WithLp.toLp 2 (Sum.elim (fun _ => 0) (fun j => if j.1=i then x j.2 else 0))

theorem h_inner (x z : Space (Fin 3)) : ⟪horizontal (J:=J) x,horizontal z⟫=⟪x,z⟫ := by
  simp [horizontal,PiLp.inner_apply,Fintype.sum_sum_type]
theorem v_inner (i j : J) (x z : Space (Fin 2)) :
    ⟪vertical i x,vertical j z⟫=if i=j then ⟪x,z⟫ else 0 := by
  classical
  by_cases h : i=j
  · subst j
    simp [vertical,PiLp.inner_apply,Fintype.sum_sum_type,Fintype.sum_prod_type,ite_mul,mul_ite]
  · simp [vertical,PiLp.inner_apply,Fintype.sum_sum_type,Fintype.sum_prod_type,ite_mul,mul_ite,h,Ne.symm h]

theorem hv_inner (x : Space (Fin 3)) (i : J) (y : Space (Fin 2)) : ⟪horizontal x,vertical i y⟫=0 := by
  simp [horizontal,vertical,PiLp.inner_apply,Fintype.sum_sum_type]

def hLinear : Space (Fin 3) →ₗᵢ[ℝ] E17 J where
  toFun := horizontal
  map_add' x y := by ext (i|j) <;> simp [horizontal]
  map_smul' r x := by ext (i|j) <;> simp [horizontal]
  norm_map' x := by
    change ‖horizontal (J:=J) x‖=‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simpa only [real_inner_self_eq_norm_sq] using h_inner (J:=J) x x

def plane (i : J) : Space (Fin 2) →ₗᵢ[ℝ] E17 J where
  toFun := vertical i
  map_add' x y := by ext (k|j) <;> simp [vertical];split_ifs <;> simp
  map_smul' r x := by ext (k|j) <;> simp [vertical] <;> split_ifs <;> simp
  norm_map' x := by
    change ‖vertical i x‖=‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simpa only [real_inner_self_eq_norm_sq,ite_true] using v_inner i i x x

def ringEmbed (r : ℝ) (c : J→Space (Fin 3)) (x : J×RingParam) : E17 J :=
  hLinear (c x.1)+r • plane x.1 x.2.val

theorem ring_norm (u : RingParam) : ‖u.val‖=1 := by simpa [Metric.mem_sphere] using u.property
theorem ring_near (r : ℝ) (hr : 0≤r) (c : J→Space (Fin 3)) (i : J) (u : RingParam) :
    dist (ringEmbed r c (i,u)) (hLinear (c i))=r := by
  simp [ringEmbed,dist_eq_norm,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,ring_norm]

theorem ring_same (r : ℝ) (hr : 0≤r) (c : J→Space (Fin 3)) (i : J) (u z : RingParam) :
    dist (ringEmbed r c (i,u)) (ringEmbed r c (i,z))=r*dist u.val z.val := by
  simp [ringEmbed,dist_eq_norm,←smul_sub,←map_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]

theorem ring_cross (r : ℝ) (c : J→Space (Fin 3)) {i j : J} (ne : i≠j) (u z : RingParam) :
    (dist (ringEmbed r c (i,u)) (ringEmbed r c (j,z)))^2=(dist (c i) (c j))^2+2*r^2 := by
  let a : E17 J := hLinear (c i-c j)
  let b : E17 J := plane i u.val-plane j z.val
  have orth : ⟪a,b⟫=0 := by change ⟪horizontal (c i-c j),vertical i u.val-vertical j z.val⟫=_;rw [inner_sub_right,hv_inner,hv_inner,sub_zero]
  have nb : ‖b‖^2=2 := by
    rw [show b=plane i u.val-plane j z.val from rfl,norm_sub_sq_real]
    simp only [LinearIsometry.norm_map,ring_norm]
    rw [show ⟪plane i u.val,plane j z.val⟫=0 from (v_inner i j _ _).trans (if_neg ne)]
    norm_num
  have eq : ringEmbed r c (i,u)-ringEmbed r c (j,z)=a+r • b := by
    dsimp [ringEmbed,a,b]
    rw [map_sub,smul_sub]
    abel
  rw [dist_eq_norm,eq,norm_add_sq_real,real_inner_smul_right,orth,norm_smul,mul_pow,nb,dist_eq_norm]
  rw [show ‖a‖=‖c i-c j‖ from (hLinear (J:=J)).norm_map _]
  simp [Real.norm_eq_abs,abs_sq,mul_comm]

theorem ring_injective (r : ℝ) (hr : 0<r) (c : J→Space (Fin 3)) (hc : Function.Injective c) :
    Function.Injective (ringEmbed r c) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  have same : i=j := by
    apply hc
    ext k
    simpa [ringEmbed,hLinear,plane,horizontal,vertical] using congrArg (fun x : E17 J => x (Sum.inl k)) h
  subst j
  have d := ring_same r hr.le c i u v
  rw [h,dist_self] at d
  exact Prod.ext rfl (Subtype.ext (dist_eq_zero.mp ((mul_eq_zero.mp d.symm).resolve_left hr.ne')))

theorem ring_cont (r : ℝ) (c : J→Space (Fin 3)) [TopologicalSpace J] [DiscreteTopology J] :
    Continuous (ringEmbed r c) := by
  apply continuous_prod_of_discrete_left.mpr
  intro i
  change Continuous (fun z : RingParam => hLinear (c i)+r • plane i z.val)
  exact continuous_const.add (((plane i).continuous.comp continuous_subtype_val).const_smul r)

theorem ring_bound (r : ℝ) (hr : 0≤r) (c : J→Space (Fin 3)) (i j : J) (u z : RingParam) :
    |dist (ringEmbed r c (i,u)) (ringEmbed r c (j,z))-dist (c i) (c j)|≤2*r := by
  have h := dist_dist_dist_le (ringEmbed r c (i,u)) (ringEmbed r c (j,z)) (hLinear (c i)) (hLinear (c j))
  simpa [Real.dist_eq,LinearIsometry.dist_map,ring_near r hr,two_mul] using h

end FinchDistance
end

section
namespace FinchDistance
open FinchSphere MeasureTheory FinchStrictEnergy Set Metric
open scoped ENNReal Topology
abbrev Rings := Seven×RingParam
def rad : ℝ := 1/10000000000
theorem rad_pos : 0<rad := by norm_num [rad]
def embedding : Rings→E17 Seven := ringEmbed rad center
def ringFiber (i : Seven) := (uniformArea (Fin 2)).map (fun z => (i,z))
def north : RingParam := ⟨EuclideanSpace.single 0 1,by simp [Metric.mem_sphere,PiLp.norm_single]⟩
def distanceTable (i j : Seven) := distancePotential embedding (ringFiber j) (i,north)

theorem embedding_closed : Topology.IsClosedEmbedding embedding :=
  (ring_cont rad center).isClosedEmbedding (ring_injective rad rad_pos center center_inj)

instance fiber_prob (i : Seven) : IsProbabilityMeasure (ringFiber i) := by
  unfold ringFiber
  infer_instance

theorem fiber_local (i : Seven) : ∀ᵐ x ∂ringFiber i,x.1=i := by
  unfold ringFiber
  apply (ae_map_iff (f:=fun z : RingParam => (i,z)) (p:=fun x : Rings => x.1=i)
    (by fun_prop) (measurable_fst (measurableSet_singleton i))).mpr
  exact Filter.Eventually.of_forall (fun _ => rfl)

theorem fiber_integral (x : Rings) (j : Seven) :
    distancePotential embedding (ringFiber j) x = ∫ z,dist (embedding x) (embedding (j,z)) ∂uniformArea (Fin 2) := by
  unfold distancePotential ringFiber
  rw [integral_map (by fun_prop) ((continuous_const.dist embedding_closed.continuous).aestronglyMeasurable)]

theorem rings_table (x : Rings) (j : Seven) :
    distancePotential embedding (ringFiber j) x=distanceTable x.1 j := by
  rcases x with ⟨i,u⟩
  unfold distanceTable
  rw [fiber_integral,fiber_integral]
  by_cases eq : i=j
  · subst j
    change (∫ z,dist (ringEmbed rad center (i,u)) (ringEmbed rad center (i,z)) ∂uniformArea (Fin 2))=_
    simp_rw [embedding,ring_same rad rad_pos.le,integral_const_mul]
    exact congrArg (rad*·) (sphere_equilibrium u north)
  · apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro z
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    exact (ring_cross rad center eq u z).trans (ring_cross rad center eq north z).symm

theorem rings_near (i j : Seven) : |distanceTable i j-(grid i j:ℝ)|≤1/10000000 := by
  let c := dist (center i) (center j)
  let f (z : RingParam) := dist (embedding (i,north)) (embedding (j,z))
  let μ := uniformArea (Fin 2)
  have ci : Continuous f := continuous_const.dist (embedding_closed.continuous.comp (continuous_const.prodMk continuous_id))
  have fi : Integrable f μ := ci.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have b (z : RingParam) : |f z-c|≤2*rad := ring_bound rad rad_pos.le center i j north z
  have lo := integral_mono (integrable_const (μ:=μ) (c-2*rad)) fi (fun z => by linarith [(abs_le.mp (b z)).1])
  have hi := integral_mono fi (integrable_const (μ:=μ) (c+2*rad)) (fun z => by linarith [(abs_le.mp (b z)).2])
  simp only [integral_const,probReal_univ,one_smul] at lo hi
  rw [distanceTable,fiber_integral]
  change |(∫ z,f z ∂μ)-(grid i j:ℝ)|≤_
  have small : |c-(grid i j:ℝ)|≤1/10000000000 := grid_error i j
  rw [abs_le] at small ⊢
  dsimp only [rad] at lo hi
  constructor <;> linarith [small.1,small.2]

theorem ring_fiber_positive {U : Set Rings} (op : IsOpen U) (u : RingParam) (hu : (2,u)∈U) :
    0<(ringFiber 2).real (U∩{x | x.1=2}) := by
  have h : MeasurableSet (U∩{x : Rings | x.1=2}) := op.measurableSet.inter (measurable_fst (measurableSet_singleton _))
  let S : Set RingParam := (fun z : RingParam => ((2:Seven),z)) ⁻¹' U
  have o : IsOpen S := op.preimage (continuous_const.prodMk continuous_id)
  have ne : S.Nonempty := ⟨u,hu⟩
  have e : (fun z : RingParam => ((2:Seven),z)) ⁻¹' (U∩{x | x.1=2})=S := by ext; simp [S]
  haveI : (uniformArea (Fin 2)).IsOpenPosMeasure := (area (Fin 2)).isOpenPosMeasure_smul (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
  rw [Measure.real,ringFiber,Measure.map_apply (by fun_prop) h,e]
  exact ENNReal.toReal_pos (o.measure_pos (uniformArea _) ne).ne' (measure_ne_top _ _)
end FinchDistance
end

section
namespace FinchDistance
open FinchSphere MeasureTheory Set Real
open scoped RealInnerProductSpace ContDiff
abbrev basis2 (i : Fin 2) : Space (Fin 2) := EuclideanSpace.single i 1
def phase (t : ℝ) := cos t • basis2 0+sin t • basis2 1
theorem phase_coord (t : ℝ) : phase t 0=cos t ∧ phase t 1=sin t := by
  simp [phase,basis2,PiLp.single_apply]
theorem phase_norm (t : ℝ) : ‖phase t‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [←real_inner_self_eq_norm_sq,PiLp.inner_apply,Fin.sum_univ_two]
  simp only [Real.inner_apply,(phase_coord t).1,(phase_coord t).2,one_pow]
  nlinarith only [sin_sq_add_cos_sq t]
theorem phase_onto (u : RingParam) : ∃ t,phase t=u.val := by
  let z : ℂ := ⟨u.val 0,u.val 1⟩
  have n : ‖z‖=1 := by
    have v := ring_norm u
    have eq : ‖u.val‖^2=‖z‖^2 := by
      rw [←real_inner_self_eq_norm_sq,PiLp.inner_apply,Fin.sum_univ_two,Complex.sq_norm,Complex.normSq_apply]
      rfl
    rw [v,one_pow] at eq
    nlinarith [norm_nonneg z]
  refine ⟨z.arg,?_⟩
  ext i
  fin_cases i
  · change phase z.arg 0=u.val 0
    rw [(phase_coord _).1]
    simpa only [n,one_mul] using Complex.norm_mul_cos_arg z
  · change phase z.arg 1=u.val 1
    rw [(phase_coord _).2]
    simpa only [n,one_mul] using Complex.norm_mul_sin_arg z

def curve (i : Seven) (t : ℝ) := hLinear (center i)+rad • plane i (phase t)
def velocity (i : Seven) (t : ℝ) := rad • plane i (phase (t+π/2))

theorem curve_smooth (i : Seven) : ContDiff ℝ ∞ (curve i) := by
  unfold curve phase
  fun_prop

theorem curve_regular (i : Seven) (t : ℝ) : HasDerivAt (curve i) (velocity i t) t ∧ ‖velocity i t‖=rad := by
  have p : HasDerivAt phase (phase (t+π/2)) t := by
    have d := ((hasDerivAt_cos t).smul_const (basis2 0)).add ((hasDerivAt_sin t).smul_const (basis2 1))
    have id : phase (t+π/2)=(-sin t) • basis2 0+cos t • basis2 1 := by simp [phase,cos_add,sin_add]
    rw [id]
    exact d
  constructor
  · have d := (plane i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t p
    exact ((d.const_smul rad).const_add (hLinear (center i)))
  · simp [velocity,norm_smul,Real.norm_eq_abs,abs_of_pos rad_pos,phase_norm]

theorem represent_component (i : Seven) :
    Set.range (curve i)=embedding '' {x : Rings | x.1=i} := by
  ext y
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨(i,⟨phase t,by simp [Metric.mem_sphere,phase_norm]⟩),rfl,rfl⟩
  · rintro ⟨⟨j,u⟩,rfl,rfl⟩
    obtain ⟨t,eq⟩ := phase_onto u
    exact ⟨t,by simp [curve,embedding,ringEmbed,eq]⟩
end FinchDistance
end

section
namespace FinchDistance
open MeasureTheory Set FinchStrictEnergy FinchSphere Filter
open scoped RealInnerProductSpace ContDiff

theorem compact_criterion {X ι : Type*} [Fintype ι] [Nonempty ι]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (tag : X→Seven) (m : Seven→Measure X) [∀ i,IsProbabilityMeasure (m i)]
    (localized : ∀ i,∀ᵐ x ∂m i,tag x=i) (p : X→Space ι) (hp : Topology.IsClosedEmbedding p)
    (D : Matrix Seven Seven ℝ) (distances : ∀ x j,distancePotential p (m j) x=D (tag x) j)
    (near : ∀ i j,|D i j-(grid i j:ℝ)|≤1/10000000) :
    Nonempty (Optimizers tag p m) := by
  have ck := isCompact_range hp.continuous
  obtain ⟨R,b⟩ := (ck.image continuous_norm).bddAbove
  have hr (x : X) : ‖p x‖≤R := b ⟨p x,⟨x,rfl⟩,rfl⟩
  obtain ⟨e,h⟩ := (NormedSpace.sphere_nonempty (E:=Space ι) (x:=0)).mpr (zero_le_one : (0:ℝ)≤1)
  obtain ⟨weights⟩ := weights_exist D near
  exact optimizer_criterion tag m localized hp.measurableEmbedding hr ⟨e,h⟩ D distances weights

/-- Seven explicit integer-coordinate Euclidean points already disprove
the exclusion of negative signed equilibrium mass from positive support. -/
theorem seven_point_counterexample :
    ∃ o : Optimizers id center (fun i => Measure.dirac i),
      -(9/1000:ℝ)<o.signed {2} ∧ o.signed {2}< -(8/1000:ℝ) ∧
      16/10000<o.probability.real {2} ∧ o.probability.real {2}<17/10000 := by
  let p : Matrix Seven Seven ℝ := fun i j => dist (center i) (center j)
  have near (i j : Seven) : |p i j-(grid i j:ℝ)|≤1/10000000 := (grid_error i j).trans (by norm_num)
  have df (i j : Seven) : distancePotential center (Measure.dirac j) i=p i j := by simp [distancePotential,p]
  have loc (i : Seven) : ∀ᵐ x ∂Measure.dirac i,id x=i := by simp
  obtain ⟨o⟩ := compact_criterion id (fun i => Measure.dirac i) loc center ((continuous_of_discreteTopology).isClosedEmbedding center_inj) p df near
  obtain ⟨s,pr⟩ := o.thirdFiber {2} (measurableSet_singleton _) (fun x hx => hx)
  simp [Measure.real] at s pr
  have pp : o.probability.real {2}=o.positiveDensity := pr
  exact ⟨o,s ▸ o.negative.1,s ▸ o.negative.2,pp ▸ o.positive.1,pp ▸ o.positive.2⟩

/-- The seven pairwise disjoint round circles in R¹⁷ have smooth regular
parametrizations, and sit together as a compact embedded union. -/
theorem smooth_geometry :
    Topology.IsClosedEmbedding embedding ∧ IsCompact (Set.range embedding) ∧
    ∀ i : Seven,Set.range (curve i)=embedding '' {x : Rings | x.1=i} ∧
      ContDiff ℝ ∞ (curve i) ∧ (∀ t,HasDerivAt (curve i) (velocity i t) t ∧ ‖velocity i t‖=rad) ∧
      0<rad := ⟨embedding_closed,isCompact_range embedding_closed.continuous,
        fun i => ⟨represent_component i,curve_smooth i,curve_regular i,rad_pos⟩⟩

/-- Finite signed Borel measures and probability measures on the compact
union of seven Euclidean circles have different strict energy maximizers.
On the entire third circle the two densities have the opposite signs. -/
theorem smooth_counterexample :
    ∃ o : Optimizers Prod.fst embedding ringFiber,∀ U : Set Rings,IsOpen U →
      (∃ z : RingParam,((2:Seven),z)∈U) →
      o.signed (U∩{x : Rings | x.1=2})<0 ∧ 0<o.probability.real (U∩{x : Rings | x.1=2}) := by
  obtain ⟨o⟩ := compact_criterion Prod.fst ringFiber fiber_local embedding embedding_closed distanceTable rings_table rings_near
  refine ⟨o,?_⟩
  rintro U op ⟨z,hz⟩
  have hS : MeasurableSet (U∩{x : Rings | x.1=2}) := op.measurableSet.inter (measurable_fst (measurableSet_singleton _))
  obtain ⟨eq,eq'⟩ := o.thirdFiber _ hS (fun _ h => h.2)
  have pos := ring_fiber_positive op z hz
  rw [eq,eq']
  exact ⟨mul_neg_of_neg_of_pos (o.negative.2.trans (by norm_num)) pos,
    mul_pos ((by norm_num : (0:ℝ)<16/10000).trans o.positive.1) pos⟩
end FinchDistance
end
