module
public import SolvedProblems.LensProbability
@[expose] public section
noncomputable section
namespace LensMedian
open MeasureTheory Set Filter Metric
open scoped Topology
class JointDistance (X : Type*) [PseudoMetricSpace X] [MeasurableSpace X] : Prop where
  meas : Measurable (fun p : X×X => dist p.1 p.2)
instance {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X] : JointDistance X := ⟨by fun_prop⟩
variable {X A : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [JointDistance X] [MeasurableSpace A]
def covers (closed : Bool) (x a b : X) : Prop :=
  if closed then max (dist x a) (dist x b)≤dist a b else max (dist x a) (dist x b)<dist a b
open Classical in
def score (closed : Bool) (x a b : X) : ℝ := if covers closed x a b then 1 else 0
theorem score_bounds (c : Bool) (x a b : X) : score c x a b∈Icc 0 1 := by unfold score;split <;> norm_num
theorem score_symm (c : Bool) (x a b : X) : score c x a b=score c x b a := by
  have h : covers c x a b ↔ covers c x b a := by unfold covers;rw [max_comm (dist x a),dist_comm a b]
  by_cases hc : covers c x a b
  · simp [score,hc,h.mp hc]
  · simp [score,hc,h.not.mp hc]
theorem score_meas (c : Bool) (x a b : A→X) (hx : Measurable x) (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun t=> score c (x t) (a t) (b t)) := by
  have md (f g : A→X) (hf : Measurable f) (hg : Measurable g) : Measurable (fun t=>dist (f t) (g t)) :=
    JointDistance.meas.comp (hf.prodMk hg)
  classical
  cases c
  · exact Measurable.ite (measurableSet_lt ((md x a hx ha).max (md x b hx hb)) (md a b ha hb)) measurable_const measurable_const
  · exact Measurable.ite (measurableSet_le ((md x a hx ha).max (md x b hx hb)) (md a b ha hb)) measurable_const measurable_const
def bs (c : Bool) (x a b : A→X) (hx : Measurable x) (ha : Measurable a) (hb : Measurable b) : BFun A :=
  ⟨_,score_meas c x a b hx ha hb,⟨1,fun t=>by rw [Real.norm_of_nonneg (score_bounds c _ _ _).1];exact (score_bounds c _ _ _).2⟩⟩
def pair (c : Bool) (P Q : Measure X) (x : X) := ∫ a, ∫ b,score c x a b ∂Q ∂P
def depth (c : Bool) (P : Measure X) := pair c P P
def best (c : Bool) (P : Measure X) := sSup (Set.range (depth c P))
def pairB (c : Bool) (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] : BFun X :=
  ((bs c (fun t : (X×X)×X=>t.1.1) (fun t=>t.1.2) (fun t=>t.2) (by fun_prop) (by fun_prop) (by fun_prop)).mean Q).mean P
theorem pair_bounds (c : Bool) (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (x : X) :
    pair c P Q x∈Icc 0 1 := by
  have h (a:X) : (∫ b,score c x a b ∂Q)≤1 := (integral_mono
    ((bs c (fun _=>x) (fun _=>a) id measurable_const measurable_const measurable_id).integrable Q)
    (integrable_const (1:ℝ)) (fun b=>(score_bounds c x a b).2)).trans_eq (by simp)
  constructor
  · exact integral_nonneg fun a=>integral_nonneg fun b=>(score_bounds c x a b).1
  · exact (integral_mono
      (((bs c (fun _ : X×X=>x) Prod.fst Prod.snd measurable_const measurable_fst measurable_snd).mean Q).integrable P)
      (integrable_const (1:ℝ)) h).trans_eq (by simp)
theorem pair_swap (c : Bool) (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (x : X) :
    pair c P Q x=pair c Q P x := by
  have eq := (bs c (fun _ : X×X=>x) Prod.fst Prod.snd measurable_const measurable_fst measurable_snd).swap P Q
  unfold pair;refine eq.trans ?_;apply integral_congr_ae;filter_upwards with b;apply integral_congr_ae;filter_upwards with a;exact score_symm _ _ _ _
theorem depth_le_best (c : Bool) (M : Measure X) [IsProbabilityMeasure M] (x : X) : depth c M x≤best c M :=
  le_csSup ⟨1,fun _ ⟨x,h⟩=>h ▸ (pair_bounds c M M x).2⟩ ⟨x,rfl⟩
theorem depth_mix (c : Bool) {e : ℝ} (he : e∈Icc 0 1) (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (x : X) :
    depth c (mix e P Q) x=(1-e)^2*pair c P P x+2*(1-e)*e*pair c P Q x+e^2*pair c Q Q x := by
  let F := bs c (fun _ : X×X=>x) Prod.fst Prod.snd measurable_const measurable_fst measurable_snd
  let M := mix e P Q
  letI := mix_prob he P Q
  have lin (U : Measure X) [IsProbabilityMeasure U] :
      pair c U M x=(1-e)*pair c U P x+e*pair c U Q x := by
    unfold pair
    have h (a : X) := (bs c (fun _=>x) (fun _=>a) id measurable_const measurable_const measurable_id).integral_mix he P Q
    change ∀ a, (∫ b,score c x a b ∂M)=(1-e)*(∫ b,score c x a b ∂P)+e*(∫ b,score c x a b ∂Q) at h
    simp_rw [h]
    change (∫ a,(1-e)*(F.mean P a)+e*(F.mean Q a) ∂U)=_
    rw [integral_add (((F.mean P).integrable U).const_mul _) (((F.mean Q).integrable U).const_mul _),integral_const_mul,integral_const_mul]
    rfl
  change pair c M M x=_
  have out := (F.mean M).integral_mix he P Q
  change pair c M M x=(1-e)*pair c P M x+e*pair c Q M x at out
  rw [out,lin,lin,pair_swap c Q P];ring
/-- An iid clean triangle has a unique longest edge almost surely. -/
def NoLongestTie (P : Measure X) := ∀ᵐ x ∂P,∀ᵐ a ∂P,∀ᵐ b ∂P,
  covers false x a b ∨ covers false a b x ∨ covers false b x a
def Escapes (c : Bool) (P : Measure X) (e : ℝ) := ∃ (o : X) (Q : ℕ→Measure X) (x : ℕ→X),
  (∀ n, IsProbabilityMeasure (Q n)) ∧ Tendsto (fun n=>dist o (x n)) atTop atTop ∧
  Tendsto (fun n=>best c (mix e P (Q n))-depth c (mix e P (Q n)) (x n)) atTop (𝓝 0)
end LensMedian
