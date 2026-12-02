module
public import SolvedProblems.HypergraphBorelExpressions
public import SolvedProblems.HypergraphWordMeasurable
public import SolvedProblems.UncountableHypergraphDiagonal
@[expose] public section
noncomputable section
namespace HypergraphProof
open HypergraphCodes HypergraphFusion HypergraphDiagonal Set MeasureTheory MeasurableSpace Classical
variable {X : Type*} [MeasurableSpace X]
theorem countable_test {J : Type*} [Countable J] [MeasurableSpace J] [MeasurableSingletonClass J]
    {j : X→J} (hj : Measurable j) {P : X→J→Prop}
    (h : ∀ i,MeasurableSet {x | P x i}) : MeasurableSet {x | P x (j x)} := by
  have eq : {x | P x (j x)} = ⋃ i : J,{x | j x=i} ∩ {x | P x i} := by ext x; simp
  rw [eq]
  exact MeasurableSet.iUnion fun i => (measurableSet_eq_fun hj measurable_const).inter (h i)

def Infinite (c d : Index) := ∀ n,∃ p q : Node,d (n+1)=Encodable.encode p ∧ d n=Encodable.encode q ∧ Child c p q

theorem invalid_iff (c : Index) : ¬WellFounded (Child c) ↔ ∃ d,Infinite c d := by
  have e : ¬ WellFounded (Child c) ↔ ∃ f : ℕ→Node,∀ n,Child c (f (n+1)) (f n) := by
    rw [wellFounded_iff_isEmpty_descending_chain,not_isEmpty_iff]
    exact ⟨fun ⟨g,hg⟩ => ⟨g,hg⟩,fun ⟨g,hg⟩ => ⟨⟨g,hg⟩⟩⟩
  rw [e]
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨fun n => Encodable.encode (f n),fun n => ⟨_,_,rfl,rfl,hf n⟩⟩
  · rintro ⟨d,hd⟩
    refine ⟨fun n => (Encodable.decode (α:=Node) (d n)).getD [],fun n => ?_⟩
    obtain ⟨p,q,ep,eq,h⟩ := hd n
    simpa [ep,eq] using h

theorem label_meas {c : X→Index} (hc : Measurable c) (q : Node) :
    Measurable fun x => label (c x) q := (measurable_pi_apply _).comp hc

theorem child_meas {c : X→Index} (hc : Measurable c) (p q : Node) :
    MeasurableSet {x | Child (c x) p q} := by
  simp only [Child,setOf_or,setOf_and]
  exact ((measurableSet_eq_fun (label_meas hc q) measurable_const).inter (MeasurableSet.const _)).union
    ((measurableSet_eq_fun (label_meas hc q) measurable_const).inter (MeasurableSet.const _))

theorem infinite_meas {c d : X→Index} (hc : Measurable c) (hd : Measurable d) :
    MeasurableSet {x | Infinite (c x) (d x)} := by
  simp only [Infinite,setOf_forall,setOf_exists,setOf_and]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun q =>
    (measurableSet_eq_fun ((measurable_pi_apply _).comp hd) measurable_const).inter
      ((measurableSet_eq_fun ((measurable_pi_apply _).comp hd) measurable_const).inter (child_meas hc p q))

variable [CountablyGenerated Index] in
theorem matches_meas {c z : X→Index} {v : X→Transcript} (hc : Measurable c) (hz : Measurable z) (hv : Measurable v) :
    MeasurableSet {x | Matches (c x) (z x) (v x)} := by
  simp only [Matches,setOf_forall]
  apply MeasurableSet.iInter; intro q
  apply (measurableSet_eq_fun ((measurable_pi_apply _).comp hv) measurable_const).iff
  simp only [Answer,setOf_or,setOf_and,setOf_exists]
  exact ((measurableSet_eq_fun (label_meas hc q) measurable_const).inter
    (measurableSet_eq_fun ((measurable_pi_apply _).comp hv) measurable_const)).union <|
      ((measurableSet_eq_fun (label_meas hc q) measurable_const).inter
        (MeasurableSet.iUnion fun i => measurableSet_eq_fun ((measurable_pi_apply _).comp hv) measurable_const)).union
      (MeasurableSet.iUnion fun k => (measurableSet_eq_fun (label_meas hc q) measurable_const).inter
        (hz (measurableSet_natGeneratingSequence _)))

theorem good_meas {T : X→Tree} (ht : Measurable T) : MeasurableSet {x | GoodTree (T x)} := by
  simp only [GoodTree,setOf_and,setOf_forall]
  apply MeasurableSet.inter
  · exact MeasurableSet.iInter fun s => countable_test (P:=fun _ w => cyl w ⊆ cyl (child (cut (fun _ => false) 0) false)) ((measurable_pi_apply s).comp ((measurable_pi_apply 0).comp ht))
      (fun _ => MeasurableSet.const _)
  · apply MeasurableSet.iInter; intro n; apply MeasurableSet.iInter; intro s
    apply countable_test (P:=fun x w => Refines w (child (T x n (parent s)) (s (Fin.last n)))) ((measurable_pi_apply s).comp ((measurable_pi_apply (n+1)).comp ht))
    intro w
    apply countable_test (P:=fun _ old => Refines w (child old (s (Fin.last n)))) ((measurable_pi_apply (parent s)).comp ((measurable_pi_apply n).comp ht))
    exact fun _ => MeasurableSet.const _

theorem body_meas {T : X→Tree} {z : X→D} (ht : Measurable T) (hz : Measurable z) :
    MeasurableSet {x | z x ∈ body (T x)} := by
  change MeasurableSet {x | ∀ n,∃ s,z x∈cyl (T x n s)}
  simp only [setOf_forall,setOf_exists]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun s => ?_
  apply countable_test (P:=fun x w => z x ∈ cyl w) ((measurable_pi_apply s).comp ((measurable_pi_apply n).comp ht))
  intro w
  apply hz
  change MeasurableSet {x : D | ∀ i,i<w.1 → x i=tip w i}
  simp only [setOf_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => measurableSet_eq_fun (measurable_pi_apply _) measurable_const

end HypergraphProof
