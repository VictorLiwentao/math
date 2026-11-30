module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

@[expose] public section
noncomputable section

namespace AtomicSimplicial
open MeasureTheory Set Filter
open scoped Topology ENNReal

variable {Ω Ξ : Type} [Countable Ω] [Countable Ξ] [MeasurableSpace Ω] [MeasurableSpace Ξ]
  [MeasurableSingletonClass Ω] [MeasurableSingletonClass Ξ]

def covers {E : Type*} (μ : Measure Ω) (C : Ω → Set E) (x : E) : ℝ :=
  μ.real {i | x ∈ C i}

def begins (A : Ω → Set ℝ) (t : ℝ) := {i | IsLeast (A i) t}
def before (A : Ω → Set ℝ) (t : ℝ) := {i | t ∈ A i ∧ ∃ s < t, s ∈ A i}

theorem interval_left {A : Set ℝ} (ha : IsClosed A) (hc : Convex ℝ A) (t : ℝ) :
    ∀ᶠ s in 𝓝[<] t, (s ∈ A ↔ t ∈ A ∧ ∃ u < t, u ∈ A) := by
  by_cases ht : t ∈ A
  · by_cases h : ∃ u < t, u ∈ A
    · obtain ⟨u, hu, hmem⟩ := h
      filter_upwards [Ioo_mem_nhdsLT hu] with s hs
      exact iff_of_true (hc.ordConnected.out hmem ht ⟨hs.1.le, hs.2.le⟩) ⟨ht,u,hu,hmem⟩
    · filter_upwards [self_mem_nhdsWithin (s := Iio t)] with s hs
      exact iff_of_false (fun hm => h ⟨s,hs,hm⟩) (fun hh => h hh.2)
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (ha.isOpen_compl.mem_nhds ht)] with s hs
    exact iff_of_false hs (fun h => ht h.1)

theorem left_mass (μ : Measure Ω) [IsFiniteMeasure μ] (A : Ω → Set ℝ)
    (ha : ∀ i, IsCompact (A i)) (hc : ∀ i, Convex ℝ (A i)) (t : ℝ) :
    Tendsto (covers μ A) (𝓝[<] t) (𝓝 (μ.real (before A t))) := by
  classical
  let F (s : ℝ) := ({i | s ∈ A i} : Set Ω).indicator (fun _ => (1:ℝ))
  let f := (before A t).indicator (fun _ => (1:ℝ))
  have lim : Tendsto (fun s => ∫ i, F s i ∂μ) (𝓝[<] t) (𝓝 (∫ i, f i ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
    · exact .of_forall fun _ => (measurable_of_countable _).aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      intro s
      filter_upwards with i
      by_cases h : s ∈ A i <;> simp [F,h]
    · exact integrable_const _
    · filter_upwards with i
      apply tendsto_const_nhds.congr'
      filter_upwards [interval_left (ha i).isClosed (hc i) t] with s hs
      simp only [F,f,indicator_apply,mem_ofPred_eq,before,hs]
  have mass (S : Set Ω) : (∫ i, S.indicator (fun _ => (1:ℝ)) i ∂μ) = μ.real S := by
    rw [integral_indicator_const _ (Set.to_countable S).measurableSet,smul_eq_mul,mul_one]
  unfold covers
  simpa only [F,f,mass] using lim

theorem slice_start_mass (μ : Measure Ω) (ν : Measure Ξ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (A : Ω → Set ℝ) (B : Ξ → Set ℝ) (ha : ∀ i, IsCompact (A i)) (hb : ∀ j, IsCompact (B j))
    (ca : ∀ i, Convex ℝ (A i)) (cb : ∀ j, Convex ℝ (B j))
    (same : covers μ A = covers ν B) (t : ℝ) :
    μ.real (begins A t) = ν.real (begins B t) := by
  have l := left_mass μ A ha ca t
  rw [same] at l
  have eq := tendsto_nhds_unique l (left_mass ν B hb cb t)
  have split {W : Type} [Countable W] [MeasurableSpace W] [MeasurableSingletonClass W]
      (p : Measure W) [IsFiniteMeasure p] (F : W → Set ℝ) :
      covers p F t = p.real (begins F t) + p.real (before F t) := by
    have e : {i | t ∈ F i} = begins F t ∪ before F t := by
      ext i; change _ ↔ IsLeast (F i) t ∨ _
      by_cases h : ∃ s < t, s ∈ F i
      · exact ⟨fun hx => Or.inr ⟨hx,h⟩, fun hx => hx.elim (·.1) (·.1)⟩
      · exact ⟨fun hx => Or.inl ⟨hx,fun y hy => le_of_not_gt (fun lt => h ⟨y,lt,hy⟩)⟩,
          fun hx => hx.elim (·.1) (·.1)⟩
    have dis : Disjoint (begins F t) (before F t) := by
      apply Set.disjoint_left.mpr
      rintro i hi ⟨_,s,lt,hs⟩
      exact lt.not_ge (hi.2 hs)
    rw [covers,e,measureReal_union dis (Set.to_countable _).measurableSet]
  have h := congrFun same t
  rw [split μ A,split ν B,eq] at h
  exact add_right_cancel h

theorem hit_line (μ : Measure Ω) (ν : Measure Ξ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (A : Ω → Set ℝ) (B : Ξ → Set ℝ) (ha : ∀ i, IsCompact (A i)) (hb : ∀ j, IsCompact (B j))
    (ca : ∀ i, Convex ℝ (A i)) (cb : ∀ j, Convex ℝ (B j)) (same : covers μ A = covers ν B) :
    μ {i | (A i).Nonempty} = ν {j | (B j).Nonempty} := by
  let T := range (fun i => sInf (A i)) ∪ range (fun j => sInf (B j))
  have : Countable T := ((Set.countable_range _).union (Set.countable_range _)).to_subtype
  have mass {W : Type} [Countable W] [MeasurableSpace W] [MeasurableSingletonClass W]
      (p : Measure W) (F : W → Set ℝ) (hF : ∀ i, IsCompact (F i))
      (hm : ∀ i, sInf (F i) ∈ T) : p {i | (F i).Nonempty} = ∑' a : T, p (begins F a) := by
    have e : {i | (F i).Nonempty} = ⋃ a : T, begins F a := by
      ext i; simp only [mem_ofPred_eq, mem_iUnion]
      exact ⟨fun h => ⟨⟨_,hm i⟩,(hF i).isLeast_sInf h⟩,fun ⟨a,h⟩ => ⟨_,h.1⟩⟩
    rw [e,measure_iUnion]
    · intro i j ne
      exact Set.disjoint_left.mpr fun _ hi hj => ne (Subtype.ext (IsLeast.unique hi hj))
    · exact fun _ => (Set.to_countable _).measurableSet
  rw [mass μ A ha (fun i => Or.inl ⟨i,rfl⟩),mass ν B hb (fun j => Or.inr ⟨j,rfl⟩)]
  apply tsum_congr
  intro a
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  exact slice_start_mass μ ν A B ha hb ca cb same a


abbrev Plane (d : ℕ) := Fin d → ℝ

def tailMap (d : ℕ) : Plane (d+1) →ₗ[ℝ] Plane d :=
  LinearMap.pi fun i => LinearMap.proj i.succ

theorem tail_cont (d : ℕ) : Continuous (tailMap d) :=
  continuous_pi fun i => continuous_apply i.succ

def sectionAt {d : ℕ} (S : Set (Plane (d+1))) (z : Plane d) : Set ℝ :=
  (LinearMap.proj 0 : Plane (d+1) →ₗ[ℝ] ℝ) '' (S ∩ tailMap d ⁻¹' {z})

theorem in_section {d : ℕ} (S : Set (Plane (d+1))) (z : Plane d) (t : ℝ) :
    t ∈ sectionAt S z ↔ Fin.cons t z ∈ S := by
  constructor
  · rintro ⟨w,⟨hw,he⟩,rfl⟩
    change Fin.tail w = z at he
    subst z
    simpa only [LinearMap.proj_apply,Fin.cons_self_tail] using hw
  · intro h
    exact ⟨Fin.cons t z,⟨h,by ext i; simp [tailMap]⟩,by simp⟩

theorem section_nonempty {d : ℕ} (S : Set (Plane (d+1))) (z : Plane d) :
    (sectionAt S z).Nonempty ↔ z ∈ tailMap d '' S := by
  constructor
  · rintro ⟨_,w,⟨hw,he⟩,_⟩
    exact ⟨w,hw,he⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨_,w,⟨hw,rfl⟩,rfl⟩

theorem section_compact {d : ℕ} {S : Set (Plane (d+1))} (hs : IsCompact S) (z : Plane d) :
    IsCompact (sectionAt S z) :=
  (hs.inter_right (isClosed_singleton.preimage (tail_cont d))).image (continuous_apply 0)

theorem section_convex {d : ℕ} {S : Set (Plane (d+1))} (hs : Convex ℝ S) (z : Plane d) :
    Convex ℝ (sectionAt S z) :=
  (hs.inter ((convex_singleton z).linear_preimage (tailMap d))).linear_image (LinearMap.proj 0)

/-- The point coverage of any countably supported random compact convex set determines its
probability of being nonempty. The sets may be empty or lower-dimensional. -/
theorem convex_hit (μ : Measure Ω) (ν : Measure Ξ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {d : ℕ} (A : Ω → Set (Plane d)) (B : Ξ → Set (Plane d))
    (ha : ∀ i, IsCompact (A i)) (hb : ∀ j, IsCompact (B j))
    (ca : ∀ i, Convex ℝ (A i)) (cb : ∀ j, Convex ℝ (B j)) (same : covers μ A = covers ν B) :
    μ {i | (A i).Nonempty} = ν {j | (B j).Nonempty} := by
  induction d with
  | zero =>
    have single {S : Set (Plane 0)} : S.Nonempty ↔ 0 ∈ S :=
      ⟨fun ⟨x,hx⟩ => Subsingleton.elim x 0 ▸ hx,fun h => ⟨0,h⟩⟩
    simp only [single]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (congrFun same 0)
  | succ d ih =>
    let A' := fun i => tailMap d '' A i
    let B' := fun j => tailMap d '' B j
    have he : covers μ A' = covers ν B' := by
      funext z
      have eq : covers μ (fun i => sectionAt (A i) z) = covers ν (fun j => sectionAt (B j) z) := by
        funext t
        simpa only [covers,in_section] using congrFun same (Fin.cons t z)
      have hh := hit_line μ ν _ _ (fun i => section_compact (ha i) z) (fun j => section_compact (hb j) z)
        (fun i => section_convex (ca i) z) (fun j => section_convex (cb j) z) eq
      simpa only [covers,A',B',measureReal_def,section_nonempty] using congrArg ENNReal.toReal hh
    have h := ih A' B' (fun i => (ha i).image (tail_cont d)) (fun j => (hb j).image (tail_cont d))
      (fun i => (ca i).linear_image _) (fun j => (cb j).linear_image _) he
    simpa only [A',B',image_nonempty] using h


/-- Closed hull of the sampled points; repetitions and degenerate simplices are retained. -/
def hull {d k : ℕ} (X : Ω → Plane d) (s : Fin k → Ω) :=
  convexHull ℝ (range (X ∘ s))

def sampleDepth {d : ℕ} (k : ℕ) (μ : Measure Ω) (X : Ω → Plane d) :=
  covers (Measure.pi (fun _ : Fin k => μ)) (hull X)

theorem hull_misses {d k : ℕ} (X : Ω → Plane d) (s : Fin k → Ω)
    (L : StrongDual ℝ (Plane d)) (t : ℝ) :
    ¬(hull X s ∩ {x | L x ≤ t}).Nonempty ↔ ∀ i, t < L (X (s i)) := by
  constructor
  · intro h i
    apply lt_of_not_ge
    intro le
    exact h ⟨_,subset_convexHull ℝ _ ⟨i,rfl⟩,le⟩
  · rintro h ⟨x,hx,ht⟩
    have sub : range (X ∘ s) ⊆ {x | t < L x} := by rintro _ ⟨i,rfl⟩; exact h i
    have gt : t < L x := convexHull_min sub (convex_halfSpace_gt L.toLinearMap.isLinear t) hx
    exact gt.not_ge ht

theorem miss_mass {d k : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → Plane d)
    (L : StrongDual ℝ (Plane d)) (t : ℝ) :
    (Measure.pi fun _ : Fin k => μ) {s | ¬ (hull X s ∩ {x | L x ≤ t}).Nonempty} =
      (μ {i | t < L (X i)}) ^ k := by
  have e : {s : Fin k → Ω | ¬ (hull X s ∩ {x | L x ≤ t}).Nonempty} =
      univ.pi (fun _ => {i | t < L (X i)}) := by
    ext s
    simp only [mem_ofPred_eq,mem_univ_pi,hull_misses]
  rw [e,Measure.pi_pi]
  simp

/-- Equality of iid hull coverages identifies the Borel distribution for arbitrary countable
presentations of two probability laws. -/
theorem identify_indexed {d k : ℕ} (hk : 0 < k) (μ : Measure Ω) (ν : Measure Ξ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (X : Ω → Plane d) (Y : Ξ → Plane d)
    (h : sampleDepth k μ X = sampleDepth k ν Y) : μ.map X = ν.map Y := by
  have mx := measurable_of_countable X
  have my := measurable_of_countable Y
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_eq_charFun_map_one,charFunDual_eq_charFun_map_one]
  suffices eq : (μ.map X).map L = (ν.map Y).map L by rw [eq]
  apply Measure.ext_of_Iic
  intro t
  let H := {x : Plane d | L x ≤ t}
  have HC : IsClosed H := isClosed_le L.continuous continuous_const
  have HV : Convex ℝ H := convex_halfSpace_le L.toLinearMap.isLinear t
  let p := Measure.pi (fun _ : Fin k => μ)
  let q := Measure.pi (fun _ : Fin k => ν)
  let A := fun s : Fin k → Ω => hull X s ∩ H
  let B := fun s : Fin k → Ξ => hull Y s ∩ H
  have cov : covers p A = covers q B := by
    funext x
    by_cases hx : x ∈ H
    · simpa only [sampleDepth,covers,p,q,A,B,mem_inter_iff,hx,and_true] using congrFun h x
    · simp [covers,A,B,hx]
  have hits := convex_hit p q A B
    (fun s => ((finite_range (X ∘ s)).isCompact_convexHull ℝ).inter_right HC)
    (fun s => ((finite_range (Y ∘ s)).isCompact_convexHull ℝ).inter_right HC)
    (fun _ => (convex_convexHull ℝ _).inter HV) (fun _ => (convex_convexHull ℝ _).inter HV) cov
  have compEq {V W : Type} [MeasurableSpace V] [MeasurableSpace W] (m : Measure V) (n : Measure W)
      [IsProbabilityMeasure m] [IsProbabilityMeasure n] {S : Set V} {T : Set W}
      (hs : MeasurableSet S) (ht : MeasurableSet T) (he : m S = n T) : m Sᶜ = n Tᶜ := by
    rw [measure_compl hs (measure_ne_top _ _),measure_compl ht (measure_ne_top _ _),he,
      measure_univ,measure_univ]
  have miss := compEq p q (Set.to_countable _).measurableSet (Set.to_countable _).measurableSet hits
  change p {s | ¬ (hull X s ∩ H).Nonempty} = q {s | ¬ (hull Y s ∩ H).Nonempty} at miss
  rw [miss_mass μ X L t,miss_mass ν Y L t] at miss
  have tail_eq : μ {i | t < L (X i)} = ν {j | t < L (Y j)} := by
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    apply (pow_left_inj₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg hk.ne').mp
    simpa only [ENNReal.toReal_pow] using congrArg ENNReal.toReal miss
  have low := compEq μ ν (Set.to_countable _).measurableSet (Set.to_countable _).measurableSet tail_eq
  rw [Measure.map_apply L.measurable measurableSet_Iic,Measure.map_apply L.measurable measurableSet_Iic,
    Measure.map_apply mx (L.measurable measurableSet_Iic),Measure.map_apply my (L.measurable measurableSet_Iic)]
  change μ {i | L (X i) ≤ t} = ν {j | L (Y j) ≤ t}
  simpa only [compl_ofPred,not_lt] using low


/-- Probability that the closed hull of k independent draws contains x. -/
def depth {d : ℕ} (k : ℕ) (μ : Measure (Plane d)) : Plane d → ℝ :=
  sampleDepth k μ id

theorem on_support {d : ℕ} (k : ℕ) (μ : Measure (Plane d)) [IsProbabilityMeasure μ]
    {S : Set (Plane d)} (hS : S.Countable) (full : ∀ᵐ x ∂μ, x ∈ S) :
    let p := μ.comap ((↑) : S → Plane d)
    p.map ((↑) : S → Plane d) = μ ∧ IsProbabilityMeasure p ∧
      depth k μ = sampleDepth k p ((↑) : S → Plane d) := by
  let p := μ.comap ((↑) : S → Plane d)
  have : Countable S := hS.to_subtype
  have eq : p.map ((↑) : S → Plane d) = μ := by
    rw [show p = _ from rfl,map_comap_subtype_coe hS.measurableSet,
      Measure.restrict_eq_self_of_ae_mem full]
  have hp : IsProbabilityMeasure p := by
    constructor
    have h := congrArg (fun m : Measure (Plane d) => m univ) eq
    simpa only [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,preimage_univ,measure_univ] using h
  refine ⟨eq,hp,?_⟩
  let inc (s : Fin k → S) (i : Fin k) : Plane d := s i
  have emb : MeasurableEmbedding inc := by
    refine ⟨fun a b h => funext fun i => Subtype.ext (congrFun h i),measurable_of_countable _,?_⟩
    intro s _
    exact ((Set.to_countable s).image inc).measurableSet
  have pr : MeasurePreserving inc (Measure.pi fun _ : Fin k => p) (Measure.pi fun _ : Fin k => μ) :=
    measurePreserving_pi _ _ (fun _ => ⟨measurable_subtype_coe,eq⟩)
  funext x
  unfold depth sampleDepth covers
  simp only [measureReal_def]
  rw [← pr.map_eq,emb.map_apply]
  rfl

/-- Every countably supported Borel probability on real d-space is determined by the pointwise
coverage of the closed convex hull of k iid draws, for any positive k. Support locations are
not part of the data compared. In particular k=d+1 gives ordinary simplicial depth. -/
theorem atomic_identification {d k : ℕ} (hk : 0 < k) (μ ν : Measure (Plane d))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∃ S : Set (Plane d), S.Countable ∧ ∀ᵐ x ∂μ, x ∈ S)
    (hν : ∃ T : Set (Plane d), T.Countable ∧ ∀ᵐ x ∂ν, x ∈ T)
    (same : depth k μ = depth k ν) : μ = ν := by
  obtain ⟨S,hS,hfull⟩ := hμ
  obtain ⟨T,hT,hfull'⟩ := hν
  have : Countable S := hS.to_subtype
  have : Countable T := hT.to_subtype
  obtain ⟨e,hp,ep⟩ := on_support k μ hS hfull
  obtain ⟨f,hq,eq⟩ := on_support k ν hT hfull'
  exact e.symm.trans ((identify_indexed hk _ _ _ _ (ep.symm.trans (same.trans eq))).trans f)

end AtomicSimplicial
