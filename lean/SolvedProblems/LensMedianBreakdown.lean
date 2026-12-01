module
public import SolvedProblems.LensEscapeLower
public import SolvedProblems.LensRemoteScores
@[expose] public section
noncomputable section
namespace LensMedian.Remote
open MeasureTheory Set Filter Metric
open scoped Topology
theorem hub_advantage (c : Bool) {e : ℝ} (he:e∈Icc 0 1) (h : root c<e) :
    ∃ m : ℕ, 0<m ∧ 0<gain c e-e^2/countLabels m := by
  have pos:0<gain c e := (gain_sign c he).2 h
  obtain ⟨m,hm⟩ := exists_nat_gt (1+e^2/(gain c e))
  have mm : (0:ℝ)<m := by linarith [div_nonneg (sq_nonneg e) pos.le]
  refine ⟨m,by exact_mod_cast mm,sub_pos.mpr ((div_lt_iff₀ (show 0<countLabels m by unfold countLabels;positivity)).mpr ?_)⟩
  have j : e^2/(gain c e)<m := by linarith
  rw [div_lt_iff₀ pos] at j
  unfold countLabels;nlinarith [mul_pos mm pos]
theorem hub_dominates (c : Bool) {e : ℝ} (he:e∈Icc 0 1) {m : ℕ} [NeZero m] (hm:0<gain c e-e^2/countLabels m)
    (n : ℕ) (x : Circle) :
    depth c (mix e (cleanLaw c m) (dirtyLaw c m n)) (.clean x) <
    depth c (mix e (cleanLaw c m) (dirtyLaw c m n)) (hub c m n) := by
  rw [clean_depth he,hub_depth he]
  simp only [div_eq_mul_inv] at hm
  cases c <;> simp [gain] at hm ⊢ <;> linarith
theorem escapes_model (c : Bool) {e : ℝ} (he:e∈Icc 0 1) {m : ℕ} [NeZero m] (hm:0<gain c e-e^2/countLabels m) :
    Escapes c (cleanLaw c m) e := by
  let M := fun n=>mix e (cleanLaw c m) (dirtyLaw c m n)
  have pm (n : ℕ) := mix_prob he (cleanLaw c m) (dirtyLaw c m n)
  have attain (n : ℕ) : ∃ t : Tag m, ∀ x, depth c (M n) x≤depth c (M n) (.far (n,t)) := by
    obtain ⟨t,_,hmax⟩:=Finset.exists_max_image Finset.univ (fun t : Tag m=>depth c (M n) (.far (n,t))) Finset.univ_nonempty
    refine ⟨t,?_⟩
    intro x;cases x with
    | clean x => exact (hub_dominates c he hm n x).le.trans (hmax none (by simp))
    | far p =>
      by_cases h : p.1=n
      · obtain ⟨k,s⟩:=p;dsimp at h;subst k;exact hmax s (by simp)
      · rw [show depth c (M n) (.far p)=0 from inactive_depth he n p h]
        letI := pm n
        exact (pair_bounds c (M n) (M n) _).1
  choose t ht using attain
  let x : ℕ→World c m := fun n=>.far (n,t n)
  refine ⟨World.clean 0,dirtyLaw c m,x,fun _=>inferInstance,?_,?_⟩
  · apply Filter.tendsto_atTop.2
    intro k
    obtain ⟨N,hN⟩ := exists_nat_gt k
    filter_upwards [eventually_ge_atTop N] with n hn
    change k≤L n+offset c (t n) 0
    unfold L;have hh : (N:ℝ)≤(n:ℝ) := by exact_mod_cast hn
    linarith [Nat.cast_nonneg (α:=ℝ) n,(offset_bd c (t n) 0).1]
  · have exactBest (n : ℕ) : best c (M n)=depth c (M n) (x n) := by
      letI := pm n
      apply le_antisymm
      · exact csSup_le ⟨_,mem_range_self (x n)⟩ (fun z ⟨y,hy⟩=>hy ▸ ht n y)
      · exact depth_le_best c (M n) _
    change Tendsto (fun n=>best c (M n)-depth c (M n) (x n)) atTop (𝓝 0)
    simp_rw [exactBest,sub_self];exact tendsto_const_nhds
end LensMedian.Remote
namespace LensMedian
open Set MeasureTheory
/-- An arbitrary metric probability space with jointly measurable distances. -/
structure Population where
  Carrier : Type
  metric : MetricSpace Carrier
  measurable : MeasurableSpace Carrier
  borelLaw : letI := metric; measurable = borel Carrier
  measurableDistance : @JointDistance Carrier metric.toPseudoMetricSpace measurable
  law : @Measure Carrier measurable
  probability : @IsProbabilityMeasure Carrier measurable law
attribute [instance] Population.metric Population.measurable Population.measurableDistance Population.probability
def fractions (c : Bool) : Set ℝ := {e | e∈Icc 0 1 ∧ ∃ S : Population,
  (c=false → NoLongestTie S.law) ∧ Escapes c S.law e}
def properFractions (c : Bool) : Set ℝ := {e | e∈Icc 0 1 ∧ ∃ S : Population,
  ProperSpace S.Carrier ∧ NullSingletonClass S.law ∧
  (∃ K : Set S.Carrier,IsCompact K ∧ ∀ᵐ x ∂S.law,x∈K) ∧
  (c=false → NoLongestTie S.law) ∧ Escapes c S.law e}
theorem proper_subset (c : Bool) : properFractions c⊆fractions c := by
  rintro e ⟨he,S,_,_,_,ht,hx⟩;exact ⟨he,S,ht,hx⟩
theorem sharp_above (c : Bool) {e : ℝ} (he:e∈Icc 0 1) (h:root c<e) : e∈properFractions c := by
  obtain ⟨m,hm,hgain⟩:=Remote.hub_advantage c he h
  letI : NeZero m := ⟨hm.ne'⟩
  let S : Population := ⟨Remote.World c m,inferInstance,inferInstance,rfl,inferInstance,Remote.cleanLaw c m,inferInstance⟩
  exact ⟨he,S, (inferInstance : ProperSpace (Remote.World c m)),(inferInstance : NullSingletonClass (Remote.cleanLaw c m)),
    Remote.clean_compact c m,fun _=>Remote.noTie_clean c m,Remote.escapes_model c he hgain⟩
theorem exact_threshold (c : Bool) : sInf (fractions c)=root c ∧ sInf (properFractions c)=root c := by
  have lb : ∀ e∈fractions c,root c≤e := by rintro e ⟨he,S,ht,hx⟩;exact universal_lower c he S.law ht hx
  have one : (1:ℝ)∈properFractions c := sharp_above c ⟨zero_le_one,le_rfl⟩ (root_mem c).2
  have inf_eq (F : Set ℝ) (sub : F⊆fractions c) (sup : properFractions c⊆F) : sInf F=root c := by
    have nonempty : F.Nonempty := ⟨1,sup one⟩
    have below : root c∈lowerBounds F := fun e he=>lb e (sub he)
    apply le_antisymm _ (le_csInf nonempty below)
    by_contra! hc
    obtain ⟨e,h₁,h₂⟩ := exists_between (lt_min hc (root_mem c).2)
    have inc := sup (sharp_above c ⟨(root_mem c).1.le.trans h₁.le,(lt_min_iff.mp h₂).2.le⟩ h₁)
    exact (not_lt_of_ge (csInf_le ⟨_,below⟩ inc)) (lt_min_iff.mp h₂).1
  exact ⟨inf_eq _ Subset.rfl (proper_subset c),inf_eq _ (proper_subset c) Subset.rfl⟩
/-- Sharp worst-case population breakdown thresholds, both over all admissible metric
spaces and over proper spaces with compactly supported diffuse clean laws. -/
theorem lens_median_breakdown :
    (sInf (fractions true)=(5-Real.sqrt 21)/2 ∧ sInf (properFractions true)=(5-Real.sqrt 21)/2) ∧
    (sInf (fractions false)=1-Real.sqrt 3/2 ∧ sInf (properFractions false)=1-Real.sqrt 3/2) :=
  ⟨exact_threshold true,exact_threshold false⟩
end LensMedian
