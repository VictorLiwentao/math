module

public import SolvedProblems.HypergraphAnalyticTranscripts
public import Mathlib.SetTheory.Cardinal.SchroederBernstein
@[expose] public section
noncomputable section
namespace HypergraphProof
open HypergraphCodes HypergraphFusion HypergraphDiagonal Set MeasureTheory MeasurableSpace Classical

theorem class_cardinality (x : Vertex) : Nonempty ({y : Vertex // relationOf table x y} ≃ Cantor) := by
  have rich (c P b) (h : table c=some (P,b)) :
      (∃ f : Cantor→Cantor,Function.Injective f ∧ ∀ z,f z∈P) ∧
      (∃ f : Cantor→Cantor,Function.Injective f ∧ ∀ z,f z∉P) := by
    by_cases wf : WellFounded (Child c)
    · rw [table,dif_pos wf] at h
      let t := decode (transcript_exists c c wf).choose
      change fromOutput t=some (P,b) at h
      by_cases good : GoodTree t.1
      · rw [fromOutput,if_pos good,Option.some.injEq] at h
        have hp : body t.1=P := congrArg Prod.fst h
        rw [←hp]; exact body_rich good
      · simp [fromOutput,good] at h
    · simp [table,wf] at h
  obtain ⟨f,fi,fr⟩ := continuum_classes table rich x
  obtain ⟨g,_,gi⟩ := measurable_injection_nat_bool_of_countablySeparated Vertex
  exact Function.Embedding.antisymm ⟨fun z => g z.val,gi.comp Subtype.val_injective⟩
    ⟨fun z => ⟨f z,fr z⟩,fun _ _ eq => fi (congrArg Subtype.val eq)⟩

theorem no_borel_generator (H : Family) (hH : BorelFamily H) : ¬Generates H (relationOf table) := by
  obtain ⟨T,b,mt,mb,good,edge⟩ := family_fusion hH
  let choice (c : Index) : Param := ((T c,b c),fun _ => false)
  have m : Measurable choice := ((Measurable.of_eval mt).prodMk mb).prodMk measurable_const
  let f (c : Index) := borelCoding (choice c)
  obtain ⟨c,wf,eval⟩ := universal (f:=f) (fun n => (measurable_pi_apply _).comp (borelCoding.measurable.comp m))
  obtain ⟨v,hv⟩ := transcript_exists c c wf
  have dec : decode v=(T c,b c) := by
    have bits : readBits v=f c := funext (eval c v hv)
    unfold decode; rw [bits]; exact congrArg Prod.fst (borelCoding.symm_apply_apply (choice c))
  have entry : table c=some (body (T c),b c) := by
    rw [transcript_table wf hv,dec]
    simp [fromOutput,good c]
  exact own_entry entry ⟨branch _ default,branch_mem (good c) _⟩ (edge c)

/-- An analytic equivalence relation on the product of Baire space, a two-point space, and Cantor
space with every class equipotent to the continuum and no Borel family of finite
hyperedges generating connectedness. -/
theorem continuum_classes_without_borel_hypergraph :
    ∃ E : Vertex→Vertex→Prop, Equivalence E ∧ AnalyticSet {p : Vertex×Vertex | E p.1 p.2} ∧
      (∀ x,Nonempty ({y : Vertex // E x y} ≃ Cantor)) ∧
      ∀ H : Family,BorelFamily H → ¬Generates H E :=
  ⟨relationOf table,relation_equivalence table,analytic_relation,class_cardinality,no_borel_generator⟩
end HypergraphProof
