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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Nat.Log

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
namespace WetHull
open Set MeasureTheory
variable {d : ℕ} (μ : Measure (Space d)) [IsProbabilityMeasure μ]

theorem missing_meas_all (n : ℕ) (x : Space d) : MeasurableSet {P : Fin n → Space d | x∉hull P} := by
  cases n with
  | zero => simp [hull,Set.range_eq_empty]
  | succ n => exact missing_meas x

theorem miss_submul (a b : ℕ) (x : Space d) :
    missChance μ (a+b) x ≤ missChance μ a x * missChance μ b x := by
  let e : Fin a ⊕ Fin b ≃ Fin (a+b) := finSumFinEquiv
  let I := MeasurableEquiv.piCongrLeft (fun _ : Fin (a+b) => Space d) e
  let J := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => Space d)
  let F := fun P : (Fin a → Space d) × (Fin b → Space d) => I (J.symm P)
  have hp : MeasurePreserving F ((iid μ a).prod (iid μ b)) (iid μ (a+b)) :=
    (measurePreserving_piCongrLeft (fun _ => μ) e).comp (measurePreserving_sumPiEquivProdPi_symm (fun _ => μ))
  let A (m : ℕ) := {P : Fin m → Space d | x∉hull P}
  have sub : F ⁻¹' (A (a+b)) ⊆ A a ×ˢ A b := by
    intro P h
    have hleft : hull P.1 ⊆ hull (F P) := by
      apply convexHull_mono
      rintro _ ⟨i,rfl⟩
      refine ⟨e (Sum.inl i),?_⟩
      exact MeasurableEquiv.piCongrLeft_apply_apply e _ _
    have hright : hull P.2 ⊆ hull (F P) := by
      apply convexHull_mono
      rintro _ ⟨i,rfl⟩
      refine ⟨e (Sum.inr i),?_⟩
      exact MeasurableEquiv.piCongrLeft_apply_apply e _ _
    exact ⟨fun hx => h (hleft hx),fun hx => h (hright hx)⟩
  have h := measureReal_mono (μ:=((iid μ a).prod (iid μ b))) sub
  rw [measureReal_prod_prod] at h
  exact (congrArg ENNReal.toReal (hp.measure_preimage (missing_meas_all (a+b) x).nullMeasurableSet)).ge.trans h

theorem miss_bound_by_blocks (n k : ℕ) (x : Space d) :
    missChance μ n x ≤ (missChance μ k x)^(n/k) := by
  have aux (j : ℕ) : missChance μ (k*j) x ≤ missChance μ k x ^ j := by
    induction j with
    | zero => simp only [Nat.mul_zero,pow_zero]; exact measureReal_le_one
    | succ j ih =>
      rw [Nat.mul_succ,pow_succ]
      exact (miss_submul μ _ _ x).trans (mul_le_mul_of_nonneg_right ih measureReal_nonneg)
  calc
    missChance μ n x = missChance μ ((k*(n/k))+(n%k)) x := by rw [Nat.div_add_mod]
    _ ≤ missChance μ (k*(n/k)) x * missChance μ (n%k) x := miss_submul μ _ _ x
    _ ≤ missChance μ (k*(n/k)) x * 1 := mul_le_mul_of_nonneg_left measureReal_le_one measureReal_nonneg
    _ ≤ _ := by rw [mul_one]; exact aux (n/k)

theorem depth_bounds (x : Space d) : 0 ≤ depth μ x ∧ depth μ x ≤ 1 := by
  constructor
  · exact le_ciInf fun _ => measureReal_nonneg
  · exact (ciInf_le ⟨0,Set.forall_mem_range.mpr fun _ => measureReal_nonneg⟩ (0:Space d)).trans measureReal_le_one

theorem depth_exponential (n : ℕ) (x : Space d) :
    missChance μ n x ≤ 2 * Real.exp (-(Real.log 2/(2*(d+1:ℝ)+1)) * n * depth μ x) := by
  let δ := depth μ x
  have hδ := depth_bounds μ x
  by_cases hpos : 0 < δ
  · let k := ⌈2*((d:ℝ)+1)/δ⌉₊
    have hk : 0 < k := Nat.ceil_pos.mpr (div_pos (by positivity) hpos)
    haveI : NeZero k := ⟨hk.ne'⟩
    have kmin : 2*((d:ℝ)+1) ≤ k*δ := (div_le_iff₀ hpos).mp (Nat.le_ceil _)
    have kmax : (k:ℝ)*δ ≤ 2*((d:ℝ)+1)+1 := by
      have H := Nat.ceil_lt_add_one (show 0 ≤ 2*((d:ℝ)+1)/δ from by positivity)
      have := (mul_lt_mul_of_pos_right H hpos).le
      rw [add_mul,div_mul_cancel₀ _ hpos.ne',one_mul] at this
      linarith [show δ ≤ 1 from hδ.2]
    have non : 0 ≤ missChance μ k x := measureReal_nonneg
    have half : missChance μ k x ≤ 1/2 := by
      have h := deletion_bound μ (n:=k) x
      change ((k:ℝ)+1)*(δ*missChance μ k x) ≤ (d:ℝ)+1 at h
      by_contra! bad
      have := mul_lt_mul_of_pos_left bad (show 0 < ((k:ℝ)+1)*δ by positivity)
      nlinarith
    have he := (miss_bound_by_blocks μ n k x).trans (pow_le_pow_left₀ non half _)
    let D : ℝ := 2*((d:ℝ)+1)+1
    have hD : 0 < D := by dsimp [D]; positivity
    have divbound : (n:ℝ)*δ ≤ ((n/k:ℕ)+1:ℝ)*D := by
      have nat := Nat.mod_lt n hk
      have eq := Nat.div_add_mod n k
      have lt : n < ((n/k)+1)*k := by rw [Nat.add_mul,one_mul,Nat.mul_comm (n/k)]; omega
      have lt' : (n:ℝ) ≤ ((n/k:ℕ)+1:ℝ)*k := by exact_mod_cast lt.le
      have h1 := mul_le_mul_of_nonneg_right lt' hpos.le
      have h2 := mul_le_mul_of_nonneg_left kmax (show (0:ℝ) ≤ ((n/k:ℕ)+1:ℝ) by positivity)
      dsimp [D]; nlinarith
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have equiv : (1/2:ℝ)^(n/k) = Real.exp (-((n/k:ℕ):ℝ)*Real.log 2) := by
      rw [neg_mul,Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num : 0 < (2:ℝ))]
      simp
    rw [equiv] at he
    apply he.trans
    conv_rhs => lhs; rw [←Real.exp_log (by norm_num : 0 < (2:ℝ))]
    rw [← Real.exp_add,Real.exp_le_exp]
    have hquot : (n:ℝ)*δ/D ≤ (n/k:ℕ)+1 := (div_le_iff₀ hD).mpr divbound
    have h := mul_le_mul_of_nonneg_right hquot hlog.le
    dsimp [D,δ] at h
    simp only [div_eq_mul_inv] at h ⊢
    linarith only [h]
  · have zero : depth μ x=0 := le_antisymm (not_lt.mp hpos) hδ.1
    rw [zero,mul_zero,Real.exp_zero,mul_one]
    exact (show missChance μ n x ≤ 1 from measureReal_le_one).trans (by norm_num)

end WetHull
end

section
namespace WetHull
open Set Finset MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter
open scoped Topology InnerProductSpace
variable {d : ℕ} (μ : Measure (Space d)) [IsProbabilityMeasure μ]
def proj (u x : Space d) : ℝ := ⟪u,x⟫_ℝ
theorem proj_cont (u : Space d) : Continuous (proj u) := continuous_const.inner continuous_id

theorem cumulative_upper (ν : Measure ℝ) [IsProbabilityMeasure ν] : UpperSemicontinuous (cdf ν) := by
  intro x b hb
  rw [← (cdf ν).iInf_Ioi_eq x] at hb
  obtain ⟨t,ht⟩ := exists_lt_of_ciInf_lt hb
  filter_upwards [Iio_mem_nhds t.property] with z hz
  exact ((cdf ν).mono (le_of_lt hz)).trans_lt ht

theorem depth_upper : UpperSemicontinuous (depth μ) := by
  apply upperSemicontinuous_ciInf (fun x => ⟨0,Set.forall_mem_range.mpr fun u => measureReal_nonneg⟩)
  intro u
  let f := proj (-u)
  have hf : Continuous f := proj_cont _
  haveI : IsProbabilityMeasure (μ.map f) := inferInstance
  have eq (x : Space d) : μ.real {z | 0≤⟪u,z-x⟫_ℝ} = cdf (μ.map f) (f x) := by
    rw [cdf_eq_real,map_measureReal_apply hf.measurable measurableSet_Iic]
    congr 1
    ext z
    simp [f,proj,inner_sub_right,sub_nonneg]
  simpa only [eq,Function.comp_def] using! (cumulative_upper (μ.map f)).comp hf

theorem generic_projection [NullSingletonClass μ] :
    ∃ u : Space d, NullSingletonClass (μ.map (proj u)) := by
  have pairs : ∀ᵐ w ∂μ.prod μ, w.1≠w.2 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
    filter_upwards with x
    exact (Measure.ae_ne μ x).mono fun _ h => Ne.symm h
  have orth (w : Space d × Space d) (hne : w.1≠w.2) :
      ∀ᵐ u ∂volume, proj u w.1 ≠ proj u w.2 := by
    let v := w.1-w.2
    let K := LinearMap.ker (innerSL ℝ v).toLinearMap
    have hv : v≠0 := sub_ne_zero.mpr hne
    have proper : K ≠ ⊤ := by
      intro e
      have mem : v∈K := e ▸ Submodule.mem_top
      have hz : ⟪v,v⟫_ℝ=0 := mem
      exact hv (inner_self_eq_zero.mp hz)
    have hz := Measure.addHaar_submodule (volume : Measure (Space d)) K proper
    rw [ae_iff]
    apply measure_mono_null _ hz
    intro u hu
    change ⟪v,u⟫_ℝ=0
    rw [real_inner_comm]; change ⟪u,w.1-w.2⟫_ℝ=0
    rw [inner_sub_right,sub_eq_zero]
    exact not_ne_iff.mp hu
  have m : MeasurableSet {p : (Space d × Space d) × Space d |
        proj p.2 p.1.1 ≠ proj p.2 p.1.2} := by
    apply MeasurableSet.compl
    exact measurableSet_eq_fun ((continuous_snd.inner continuous_fst.fst).measurable)
      ((continuous_snd.inner continuous_fst.snd).measurable)
  have h := (Measure.ae_ae_comm m).mp (pairs.mono orth)
  obtain ⟨u,hu⟩ := h.exists
  refine ⟨u,⟨fun v => ?_⟩⟩
  let A := proj u ⁻¹' {v}
  have sub : A ×ˢ A ⊆ {p : Space d × Space d | ¬proj u p.1 ≠ proj u p.2} := by
    intro p hp h
    exact h ((show proj u p.1=v from hp.1).trans (show proj u p.2=v from hp.2).symm)
  have zero := measure_mono_null sub (ae_iff.mp hu)
  rw [Measure.prod_prod] at zero
  rw [Measure.map_apply (proj_cont u).measurable (measurableSet_singleton _)]
  exact (mul_eq_zero.mp zero).elim id id

theorem cdf_continuous (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] : Continuous (cdf ν) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply (cdf ν).mono.continuousAt_iff_leftLim_eq_rightLim.mpr
  rw [(cdf ν).rightLim_eq]
  have h := (cdf ν).measure_singleton x
  rw [measure_cdf,measure_singleton] at h
  have hle := ENNReal.ofReal_eq_zero.mp h.symm
  exact le_antisymm ((cdf ν).mono.leftLim_le le_rfl) (sub_nonpos.mp hle)

theorem wet_lower [NullSingletonClass μ] (t : ℝ) (ht : 0<t) (h1 : t<1) : t ≤ wetMass μ t := by
  obtain ⟨u,hu⟩ := generic_projection μ
  let ν := μ.map (proj u)
  haveI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (μ.map (proj u)))
  haveI : NullSingletonClass ν := hu
  obtain ⟨a,ha⟩ := ((tendsto_cdf_atBot ν).eventually_lt_const ht).exists
  obtain ⟨b,hb⟩ := ((tendsto_cdf_atTop ν).eventually_const_lt h1).exists
  obtain ⟨c,hc⟩ := intermediate_value_univ a b (cdf_continuous ν) (show t ∈ Set.Icc _ _ from ⟨ha.le,hb.le⟩)
  have eq : μ.real (proj u ⁻¹' Iic c) = t := by
    rw [←hc,cdf_eq_real,map_measureReal_apply (proj_cont u).measurable measurableSet_Iic]
  rw [←eq]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  change depth μ x ≤ μ.real (proj u ⁻¹' Iic c)
  apply (ciInf_le ⟨0,Set.forall_mem_range.mpr fun w => measureReal_nonneg⟩ (-u)).trans
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro z hz
  change proj u z ≤ c
  have h : proj u z ≤ proj u x := by simpa [proj,inner_neg_left,inner_sub_right] using hz
  exact h.trans hx

end WetHull
end

section
namespace WetHull
open Set Finset Real

def running (B : ℕ → ℝ) : ℕ → ℝ
  | 0 => B 0
  | n+1 => max (running B n) (B (n+1))

def record (B : ℕ → ℝ) (n : ℕ) := ∀ k≤n, B k ≤ B n
instance (B : ℕ → ℝ) (n : ℕ) : Decidable (record B n) := Classical.propDecidable _

theorem le_running (B : ℕ → ℝ) {n k : ℕ} (hk : k≤n) : B k ≤ running B n := by
  induction n with
  | zero => have h : k=0 := by omega
            subst k; exact le_rfl
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le hk with h | rfl
    · exact (ih (Nat.le_of_lt_succ h)).trans (le_max_left ..)
    · exact le_max_right ..

theorem running_le (B : ℕ → ℝ) {n : ℕ} {v : ℝ} (h : ∀ k≤n, B k≤v) : running B n ≤ v := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih => exact max_le (ih fun k hk => h k (by omega)) (h _ le_rfl)

theorem records_many (B : ℕ → ℝ) {q : ℝ} (hq : 0≤q) (hstep : ∀ k, B (k+1) ≤ B k+q)
    (n : ℕ) : running B n ≤ B 0 + q*((range n).filter fun k => record B (k+1)).card := by
  induction n with
  | zero => simp [running]
  | succ n ih =>
    by_cases isr : record B (n+1)
    · have old := le_running B (le_refl n)
      have hn := hstep n
      simp only [Finset.range_add_one,filter_insert,isr,if_true,Finset.mem_filter,Finset.mem_range,lt_irrefl,false_and,
        not_false_eq_true,card_insert_of_notMem,Nat.cast_add,Nat.cast_one,running]
      apply max_le <;> linarith
    · have keep : B (n+1) ≤ running B n := by
        unfold record at isr
        push_neg at isr
        obtain ⟨k,kle,hk⟩ := isr
        have ne : k≠n+1 := fun e => (e ▸ hk).false
        exact hk.le.trans (le_running B (by omega))
      simp only [Finset.range_add_one,filter_insert,isr,if_false,running,max_eq_left keep]
      exact ih

def dyadic (j : ℕ) : ℝ := ((2:ℝ)^j)⁻¹
def recordValue (w : ℕ → ℝ) (q : ℝ) (j : ℕ) := q*j + Real.log (w j)/Real.log 2

theorem dyadic_record_growth {q : ℝ} (w : ℕ → ℝ) (hw : ∀ j, 0 < w j) {k j : ℕ}
    (hk : k≤j) (h : record (recordValue w q) j) :
    w k ≤ (2:ℝ)^(q*(j-k:ℕ))*w j := by
  have hz : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have H := h k hk
  unfold recordValue at H
  apply Real.log_le_log_iff (hw k) (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (hw j)) |>.mp
  rw [Real.log_mul (by positivity) (hw j).ne',Real.log_rpow (by norm_num : (0:ℝ)<2),Nat.cast_sub hk]
  have I := mul_le_mul_of_nonneg_right H hz.le
  simp only [add_mul,div_mul_cancel₀ _ hz.ne'] at I
  linarith

theorem dyadic_record_count {q : ℝ} (hq : 1<q) (w : ℕ → ℝ) (h0 : w 0 = 1)
    (hm : Antitone w) (hw : ∀ j, dyadic j ≤ w j) (n : ℕ) :
    (1-1/q)*n ≤ (((range n).filter fun k => record (recordValue w q) (k+1)).card:ℝ) := by
  have pos (j) : 0 < w j := lt_of_lt_of_le (by dsimp [dyadic]; positivity) (hw j)
  have lg : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have step (k) : recordValue w q (k+1) ≤ recordValue w q k+q := by
    have le := div_le_div_of_nonneg_right (Real.log_le_log (pos _) (hm (Nat.le_succ k))) lg.le
    simp only [recordValue,Nat.cast_add,Nat.cast_one]; linarith
  have B := (le_running (recordValue w q) (le_refl n)).trans (records_many _ (by linarith : 0≤q) step n)
  have L := div_le_div_of_nonneg_right (Real.log_le_log (show 0 < dyadic n by dsimp [dyadic]; positivity) (hw n)) lg.le
  rw [dyadic,Real.log_inv,Real.log_pow,neg_div,mul_div_cancel_right₀ _ lg.ne'] at L
  simp only [recordValue,h0,Real.log_one,Nat.cast_zero,mul_zero,zero_div,add_zero,zero_add] at B
  apply (mul_le_mul_iff_left₀ (by linarith : 0<q)).mp
  rw [show (1-1/q)*(n:ℝ)*q = q*n-n by field_simp]
  linarith only [B,L]

end WetHull
end

section
namespace WetHull
open Set Finset MeasureTheory Real Filter
open scoped Topology
variable {d : ℕ}

def rate (d : ℕ) : ℝ := Real.log 2/(2*((d:ℝ)+1)+1)
def layer (b q : ℝ) (l : ℕ) : ℝ := 2 * exp (-(b/2)*(2:ℝ)^l) * ((2:ℝ)^q)^(l+1)

theorem layer_summable {b : ℝ} (hb : 0<b) (q : ℝ) : Summable (layer b q) := by
  let C := (2:ℝ)^q
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
  have hex : Tendsto (fun l : ℕ => exp (-(b/2)*(2:ℝ)^l)) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    exact tendsto_const_nhds.neg_mul_atTop (by linarith : -(b/2)<0) hpow
  have hlim : Tendsto (fun l : ℕ => C*exp (-(b/2)*(2:ℝ)^l)) atTop (𝓝 0) := by simpa using hex.const_mul C
  apply summable_of_ratio_norm_eventually_le (by norm_num : (1/2:ℝ)<1)
  filter_upwards [hlim.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with l hl
  have pos (j) : 0 ≤ layer b q j := by dsimp [layer]; positivity
  simp only [Real.norm_eq_abs,abs_of_nonneg (pos _)]
  have he : layer b q (l+1) = C*exp (-(b/2)*(2:ℝ)^l)*layer b q l := by
    dsimp [C,layer]
    rw [pow_succ (2:ℝ) l,show -(b/2)*(2^l*2)=-(b/2)*2^l+(-(b/2)*2^l) by ring,Real.exp_add,pow_succ _ (l+1)]
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_right hl.le (pos l)

theorem wet_antitone (μ : Measure (Space d)) [IsProbabilityMeasure μ] :
    Antitone (fun j => wetMass μ (dyadic j)) := by
  intro j k hjk
  have h' : dyadic k ≤ dyadic j := inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hjk)
  exact measureReal_mono (fun x hx => le_trans hx h')

theorem wet_one (μ : Measure (Space d)) [IsProbabilityMeasure μ] : wetMass μ (dyadic 0)=1 := by
  have h : {x | depth μ x≤dyadic 0} = univ := Set.eq_univ_of_forall fun x => by simpa [dyadic] using (depth_bounds μ x).2
  simp [wetMass,h]

theorem dyadic_lower (μ : Measure (Space d)) [IsProbabilityMeasure μ] [NullSingletonClass μ] (j : ℕ) :
    dyadic j ≤ wetMass μ (dyadic j) := by
  cases j with
  | zero => rw [wet_one]; simp [dyadic]
  | succ j =>
    apply wet_lower μ _ (by dsimp [dyadic]; positivity)
    dsimp [dyadic]; exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) (by omega))

theorem depth_interval {δ : ℝ} (hδ : δ≤1) {j : ℕ} (hm : dyadic (j+1)<δ) :
    ∃ l≤j, dyadic ((j-l)+1)<δ ∧ δ≤dyadic (j-l) := by
  classical
  have ex : ∃ n, dyadic n<δ := ⟨j+1,hm⟩
  let n := Nat.find ex
  have hn : dyadic n<δ := Nat.find_spec ex
  have lo : 0<n := by by_contra! h; have E : n=0 := Nat.eq_zero_of_le_zero h; simp [E,dyadic] at hn; linarith
  have hi : n≤j+1 := Nat.find_min' ex hm
  have prev : δ≤dyadic (n-1) := not_lt.mp (Nat.find_min ex (show n-1<n by omega))
  refine ⟨j-(n-1),by omega,?_⟩
  rw [show j-(j-(n-1))=n-1 by omega,show n-1+1=n by omega]
  exact ⟨hn,prev⟩

theorem sample_times_depth {j l n : ℕ} (hl : l≤j) (hn : 2^j≤n) {δ : ℝ} (hd : dyadic ((j-l)+1)<δ) :
    (2:ℝ)^l/2 ≤ n*δ := by
  have h : (2:ℝ)^j ≤ (n:ℝ) := by exact_mod_cast hn
  have pos : 0 < dyadic ((j-l)+1) := by dsimp [dyadic]; positivity
  apply le_trans _ (mul_le_mul h hd.le pos.le (by positivity))
  rw [dyadic,pow_succ,← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).mpr
  have eq : (2:ℝ)^l * 2^(j-l) = 2^j := by rw [←pow_add]; congr 1; omega
  linarith

end WetHull
end

section
namespace WetHull
open Set Finset MeasureTheory Real
variable {d : ℕ} (μ : Measure (Space d)) [IsProbabilityMeasure μ] [NullSingletonClass μ]

theorem missChance_integrable (n : ℕ) : Integrable (missChance μ n) μ := by
  cases n with
  | zero =>
    have eq : missChance μ 0 = fun _ => 1 := by funext x; simp [missChance,hull]
    rw [eq]; exact integrable_const _
  | succ n =>
    apply (integrable_const (1:ℝ)).mono' (measurable_measure_prodMk_left (ν:=iid μ (n+1)) joint_missing_meas).ennreal_toReal.aestronglyMeasurable
    filter_upwards with x
    change ‖missChance μ (n+1) x‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤missChance μ (n+1) x from measureReal_nonneg)]
    exact measureReal_le_one

theorem record_good (q : ℝ) {j n : ℕ} (hrec : record (recordValue (fun k => wetMass μ (dyadic k)) q) (j+1))
    (lower : 2^j ≤ n) (upper : n ≤ 2^(j+1)) :
    missingMass μ n ≤ (1+∑' l, layer (rate d) q l)*wetMass μ (1/n) := by
  classical
  let A (k) := {x : Space d | depth μ x≤dyadic k}
  let W (k) := wetMass μ (dyadic k)
  let b := rate d
  have hb : 0<b := div_pos (Real.log_pos (by norm_num)) (by positivity)
  let f (l : ℕ) := 2*exp (-(b/2)*(2:ℝ)^l)
  have pos (l) : 0≤f l := by dsimp [f]; positivity
  have meas (k) : MeasurableSet (A k) := measurableSet_le (depth_upper μ).measurable measurable_const
  have integr (k) (v : ℝ) : Integrable ((A k).indicator (fun _ => v)) μ := (integrable_const v).indicator (meas k)
  have point (x : Space d) : missChance μ n x ≤ (A (j+1)).indicator (fun _ => (1:ℝ)) x +
        ∑ l∈range (j+1), (A (j-l)).indicator (fun _ => f l) x := by
    have nn (l) : 0 ≤ (A (j-l)).indicator (fun _ => f l) x := Set.indicator_nonneg (fun _ _ => pos l) _
    by_cases good : x∈A (j+1)
    · rw [Set.indicator_of_mem good]
      exact (show missChance μ n x≤1 from measureReal_le_one).trans (le_add_of_nonneg_right (sum_nonneg fun l _ => nn l))
    · rw [Set.indicator_of_notMem good,zero_add]
      obtain ⟨l,hl,hd,hd'⟩ := depth_interval (depth_bounds μ x).2 (lt_of_not_ge good)
      have h := sample_times_depth hl lower hd
      have test := depth_exponential μ n x
      have expLe : missChance μ n x ≤ f l := test.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
          change -b*n*depth μ x ≤ -(b/2)*2^l
          nlinarith only [mul_le_mul_of_nonneg_left h hb.le])) zero_le_two)
      have bound := Finset.single_le_sum (s:=range (j+1)) (fun k _ => nn k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))
      rw [Set.indicator_of_mem (show x∈A (j-l) from hd')] at bound
      exact expLe.trans bound
  have h := integral_mono (missChance_integrable μ n) ((integr _ 1).add (integrable_finsetSum _ fun l _ => integr _ (f l))) point
  have ev (k) (v : ℝ) : ∫ x, (A k).indicator (fun _ => v) x ∂μ = v*W k := by
    rw [integral_indicator (meas k),setIntegral_const,smul_eq_mul,mul_comm]; rfl
  change missingMass μ n ≤ ∫ x, (A (j+1)).indicator (fun _ => (1:ℝ)) x + ∑ l∈range (j+1), (A (j-l)).indicator (fun _ => f l) x ∂μ at h
  rw [integral_add (integr _ 1) (integrable_finsetSum _ fun l _ => integr _ (f l)),integral_finsetSum _ (fun l _ => integr _ (f l))] at h
  simp only [ev,one_mul] at h
  have sumle : ∑ l∈range (j+1), f l * W (j-l) ≤ ∑ l∈range (j+1), layer b q l*W (j+1) := by
    apply sum_le_sum
    intro l hl
    have hj := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
    have posw (k) : 0<W k := lt_of_lt_of_le (by dsimp [dyadic]; positivity) (dyadic_lower μ k)
    have growth := dyadic_record_growth W posw (k:=j-l) (j:=j+1) (by omega) hrec
    rw [show j+1-(j-l) = l+1 by omega,Real.rpow_mul_natCast (by norm_num)] at growth
    have Z := mul_le_mul_of_nonneg_left growth (pos l)
    simpa only [layer,f,mul_assoc] using Z
  have total := (layer_summable hb q).sum_le_tsum (range (j+1)) (fun l _ => by dsimp [layer]; positivity)
  have scale : W (j+1) ≤ wetMass μ (1/n) := by
    have hn : 0<n := lt_of_lt_of_le (pow_pos (by decide) j) lower
    have un : (n:ℝ) ≤ (2:ℝ)^(j+1) := by exact_mod_cast upper
    have ht : dyadic (j+1) ≤ 1/(n:ℝ) := by rw [one_div]; exact inv_anti₀ (by positivity) un
    exact measureReal_mono (fun x hx => le_trans hx ht)
  have tsum_pos : 0 ≤ ∑' l, layer b q l := tsum_nonneg (fun l => by dsimp [layer]; positivity)
  calc
    _ ≤ W (j+1)+∑ l∈range (j+1), layer b q l*W (j+1) := h.trans (add_le_add le_rfl sumle)
    _ ≤ (1+∑' l, layer b q l)*W (j+1) := by
      rw [←sum_mul,add_mul,one_mul]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_right total measureReal_nonneg)
    _ ≤ _ := mul_le_mul_of_nonneg_left scale (by positivity)

end WetHull
end

section
namespace WetHull
open Set Finset MeasureTheory Real Filter intervalIntegral
open scoped Topology

def harmonicCount (S : Set ℕ) (N : ℕ) := ∑ n∈Finset.Icc 1 N, S.indicator (fun k : ℕ => (k:ℝ)⁻¹) n
def lowerLogDensity (S : Set ℕ) := liminf (fun N : ℕ => harmonicCount S N / Real.log N) atTop

theorem block_weight (j : ℕ) :
    Real.log 2 ≤ ∑ k∈Finset.Ico (2^j : ℕ) (2^(j+1)), (k:ℝ)⁻¹ := by
  have hlt : 0<(2^j:ℕ) := by positivity
  have h := (inv_antitoneOn_Icc_right (show (0:ℝ)<(2^j:ℕ) by positivity)).integral_le_sum_Ico
    (show (2^j:ℕ)≤2^(j+1) by rw [pow_succ]; omega)
  rw [integral_inv_of_pos (by positivity) (by positivity)] at h
  convert h using 2
  push_cast; field_simp; ring

theorem logarithmic_blocks (S : Set ℕ) (rec : ℕ → Prop) [DecidablePred rec]
    {ρ : ℝ} (hρ : 0 ≤ ρ) (count : ∀ j, ρ*j ≤ (((Finset.range j).filter rec).card : ℝ))
    (hs : ∀ j, rec j → ∀ n, 2^j≤n → n < 2^(j+1) → n∈S) :
    ρ ≤ lowerLogDensity S := by
  let f := S.indicator (fun k : ℕ => (k:ℝ)⁻¹)
  have nn (k) : 0≤f k := Set.indicator_nonneg (fun i _ => by positivity) _
  have block (j : ℕ) : (if rec j then Real.log 2 else 0) ≤ ∑ k∈Finset.Ico (2^j : ℕ) (2^(j+1)), f k := by
    split_ifs with hr
    · have eq : ∑ k∈Finset.Ico (2^j : ℕ) (2^(j+1)), f k = ∑ k∈Finset.Ico (2^j : ℕ) (2^(j+1)), (k:ℝ)⁻¹ := by
        apply sum_congr rfl; intro k hk
        exact Set.indicator_of_mem (hs j hr k (mem_Ico.mp hk).1 (mem_Ico.mp hk).2) _
      rw [eq]; exact block_weight j
    · exact sum_nonneg (fun k _ => nn k)
  have throughBlocks (j : ℕ) : (((Finset.range j).filter rec).card:ℝ)*Real.log 2 ≤ ∑ k∈Finset.Ico 1 (2^j : ℕ), f k := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := add_le_add ih (block j)
      rw [Finset.sum_Ico_consecutive _ (Nat.one_le_pow _ _ (by decide)) (by rw [pow_succ]; omega)] at h
      by_cases hr : rec j <;> simpa [Finset.range_add_one,filter_insert,hr,add_mul] using h
  have logpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have low (N : ℕ) (hN : 2 ≤ N) :
      ρ - (ρ*Real.log 2)/Real.log N ≤ harmonicCount S N / Real.log N := by
    let j := Nat.log 2 N
    have hn : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1<N by omega))
    have htop : N < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
    have hlog := Real.log_le_log (by positivity : 0<(N:ℝ)) (show (N:ℝ)≤(2:ℝ)^(j+1) by exact_mod_cast htop.le)
    rw [Real.log_pow] at hlog
    push_cast at hlog
    have hcomp : ∑ k∈Finset.Ico 1 (2^j : ℕ), f k ≤ harmonicCount S N := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        exact mem_Icc.mpr ⟨(mem_Ico.mp hk).1, (mem_Ico.mp hk).2.le.trans (Nat.pow_log_le_self 2 (by omega))⟩
      · exact fun k _ _ => nn k
    have H := (mul_le_mul_of_nonneg_right (count j) logpos.le).trans ((throughBlocks j).trans hcomp)
    apply (le_div_iff₀ hn).mpr
    rw [sub_mul,div_mul_cancel₀ _ hn.ne']
    linarith only [H,mul_le_mul_of_nonneg_left hlog hρ]
  have upper : ∀ᶠ N : ℕ in atTop, harmonicCount S N/Real.log N ≤ 1+1/Real.log 2 := by
    filter_upwards [eventually_ge_atTop 2] with N hn
    have posN : (0:ℝ)<Real.log N := Real.log_pos (by exact_mod_cast (show 1<N by omega))
    have h := harmonic_le_one_add_log N
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    have H : harmonicCount S N ≤ ∑ k∈Finset.Icc 1 N, (k:ℝ)⁻¹ := by
      apply sum_le_sum; intro k _
      exact Set.indicator_le_self' (fun n _ => by positivity) k
    have lg := Real.log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast hn : (2:ℝ)≤N)
    calc
      _ ≤ (1+Real.log N)/Real.log N := div_le_div_of_nonneg_right (H.trans h) posN.le
      _ = 1+1/Real.log N := by rw [add_div,div_self posN.ne',add_comm]
      _ ≤ _ := add_le_add le_rfl (one_div_le_one_div_of_le logpos lg)
  have hbound : atTop.IsCoboundedUnder (· ≥ ·) (fun N : ℕ => harmonicCount S N/Real.log N) :=
    (isBoundedUnder_of_eventually_le upper).isCoboundedUnder_ge
  apply le_of_forall_lt
  intro r hr
  obtain ⟨s,hrs,hsρ⟩ := exists_between hr
  apply hrs.trans_le
  have lim : Tendsto (fun N : ℕ => ρ-(ρ*Real.log 2)/Real.log N) atTop (𝓝 ρ) := by
    simpa only [sub_zero,Function.comp_def] using! tendsto_const_nhds.sub ((tendsto_const_nhds (x:=ρ*Real.log 2)).div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  apply le_liminf_of_le hbound
  filter_upwards [lim.eventually_const_lt hsρ,eventually_ge_atTop 2] with N h hn
  exact h.le.trans (low N hn)

theorem logarithmic_wet_part (d : ℕ) (q : ℝ) (hq : 1<q) :
    ∃ C : ℝ, 0<C ∧ ∀ (μ : Measure (Space d)) [IsProbabilityMeasure μ] [NullSingletonClass μ],
      1-1/q ≤ lowerLogDensity {n : ℕ | 0<n ∧ (∫ P, μ.real (hull P)ᶜ ∂iid μ n) ≤ C*wetMass μ (1/n)} := by
  let C := 1+∑' l, layer (rate d) q l
  have nn : 0 ≤ ∑' l, layer (rate d) q l := tsum_nonneg (fun l => by dsimp [layer]; positivity)
  refine ⟨C,by dsimp [C]; linarith,?_⟩
  intro μ _ _
  let w := fun k => wetMass μ (dyadic k)
  apply logarithmic_blocks _ (fun k => record (recordValue w q) (k+1))
    (by rw [sub_nonneg]; exact (div_le_one (by linarith)).mpr hq.le)
    (dyadic_record_count hq w (wet_one μ) (wet_antitone μ) (dyadic_lower μ))
  intro j hrec n hn hu
  have hn' : 0<n := lt_of_lt_of_le (by positivity) hn
  haveI : NeZero n := ⟨hn'.ne'⟩
  exact ⟨hn',by rw [←missing_expectation μ]; exact record_good μ q hrec hn hu.le⟩

end WetHull
end
