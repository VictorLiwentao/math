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

@[expose] public section
noncomputable section

section
namespace ChordalEquilibrium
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

end ChordalEquilibrium
end

section
namespace ChordalEquilibrium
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

end ChordalEquilibrium
end

section
namespace SignedCutLine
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

end SignedCutLine
end

section
namespace SignedChordal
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
end SignedChordal
end

section
namespace SignedChordal
open MeasureTheory Set ChordalEquilibrium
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
end SignedChordal
end

section
namespace SignedChordal
open ChordalEquilibrium MeasureTheory Set Filter Function
open scoped RealInnerProductSpace Topology
variable {ι X : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace X]
abbrev slices (ι : Type*) [Fintype ι] := Sphere ι × ℝ
abbrev sliceMeasure (ι : Type*) [Fintype ι] (R : ℝ) : Measure (slices ι) :=
  (area ι).prod (SignedCutLine.interval (-R) R)
def halfspace (p : X→Space ι) (z : slices ι) (x : X) := SignedCutLine.cut ⟪p x,z.1.val⟫ z.2

theorem measurable_halfspace {p : X→Space ι} (hp : Measurable p) :
    Measurable (uncurry (halfspace p)) := by
  unfold halfspace SignedCutLine.cut uncurry
  apply Measurable.ite _ measurable_const measurable_const
  exact measurableSet_lt (continuous_inner.measurable.comp ((hp.comp measurable_snd).prodMk (measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)))) (measurable_snd.comp measurable_fst)

theorem halfspace_bit (p : X→Space ι) (z : slices ι) (x : X) : halfspace p z x=0 ∨ halfspace p z x=1 := by
  unfold halfspace SignedCutLine.cut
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
    unfold halfspace SignedCutLine.cut
    apply Measurable.ite _ measurable_const measurable_const
    exact measurableSet_lt (continuous_inner.measurable.comp (measurable_const.prodMk (measurable_subtype_coe.comp measurable_fst))) measurable_snd
  have f := bounded_integral (ν:=sliceMeasure ι R) (((m x).sub (m y)).pow_const 2) (fun z => bounded_sep (halfspace_bit p) z x y)
  change Integrable (fun z : slices ι => sep (halfspace p) z x y) ((area ι).prod (SignedCutLine.interval (-R) R)) at f
  rw [integral_prod _ f]
  have line (u : Sphere ι) : (∫ s,sep (halfspace p) (u,s) x y ∂SignedCutLine.interval (-R) R)=|⟪u.val,p x-p y⟫| := by
    rw [inner_sub_right,real_inner_comm (p x) u.val,real_inner_comm (p y) u.val]
    exact SignedCutLine.separation (projected_bounded hr u x) (projected_bounded hr u y)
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
end SignedChordal
end

section
namespace SignedChordal
open MeasureTheory Set ChordalEquilibrium Function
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
end SignedChordal
end

section
namespace SignedChordal
open ChordalEquilibrium MeasureTheory Set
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
    refine ⟨ChordalEquilibrium.potential μ ⟨z,hz⟩,fun x => ?_⟩
    simpa [signedPotential,plus,minus,eq,j,distancePotential,ChordalEquilibrium.potential,μ] using sphere_equilibrium x ⟨z,hz⟩
  have r := compact_equilibrium (p:=((↑) : Sphere ι→Space ι)) Topology.IsEmbedding.subtypeVal h c
  exact ⟨h,c,r.1,fun t ht ct => (r.2 t ht ct).symm⟩
end SignedChordal
end
