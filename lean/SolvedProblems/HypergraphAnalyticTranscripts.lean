module

public import SolvedProblems.HypergraphTranscriptTests
public import SolvedProblems.HypergraphFusionTest
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
@[expose] public section
noncomputable section
namespace HypergraphProof
open HypergraphCodes HypergraphFusion HypergraphDiagonal Set MeasureTheory MeasurableSpace Classical
variable {X : Type*} [MeasurableSpace X]

abbrev Param := (Tree × Bool) × D

def borelCoding : Param ≃ᵐ D := PolishSpace.measurableEquivNatBoolOfNotCountable <| by
  intro small
  haveI : Countable Param := small
  have onto : Function.Surjective (Prod.snd : Param→D) := fun z => ⟨(default,z),rfl⟩
  haveI : Countable D := onto.countable
  obtain ⟨enum,h⟩ := exists_surjective_nat D
  obtain ⟨n,eq⟩ := h (fun i => !(enum i i))
  have opp := congrFun eq n
  cases he : enum n n <;> simp [he] at opp

def readBits (v : Transcript) : D := fun n => v [n]
def decode (v : Transcript) := (borelCoding.symm (readBits v)).1
theorem decode_meas : Measurable decode := (measurable_fst.comp borelCoding.symm.measurable).comp
  (Measurable.of_eval fun n => measurable_pi_apply [n])

def fromOutput (t : Tree × Bool) : Entry := if GoodTree t.1 then some (body t.1,t.2) else none
def table (c : Index) : Entry := if h : WellFounded (Child c) then
  fromOutput (decode (transcript_exists c c h).choose) else none

theorem transcript_table {c : Index} (wf : WellFounded (Child c)) {v : Transcript} (hv : Matches c c v) :
    table c=fromOutput (decode v) := by
  rw [table,dif_pos wf,transcript_unique wf (transcript_exists c c wf).choose_spec hv]

def allowed (v : Transcript) (x y : Bool × Cantor) :=
  ¬GoodTree (decode v).1 ∨ sameClass (body (decode v).1) (decode v).2 x y

theorem allowed_meas {v : X→Transcript} {x y : X→Bool×Cantor} (hv : Measurable v) (hx : Measurable x)
    (hy : Measurable y) : MeasurableSet {z | allowed (v z) (x z) (y z)} := by
  let t := decode ∘ v
  have ht := decode_meas.comp hv
  have h₁ := body_meas ht.fst hx.snd
  have h₂ := body_meas ht.fst hy.snd
  simp only [allowed,sameClass,setOf_or,setOf_and]
  exact (good_meas ht.fst).compl.union <| (h₁.iff h₂).inter <|
    h₁.imp ((measurableSet_eq_fun ht.snd measurable_const).imp (measurableSet_eq_fun hx.fst hy.fst))

theorem relation_characterization (x y : Vertex) :
    relationOf table x y ↔ ∃ d : Index,∃ v : Transcript,x.1=y.1 ∧
      (Infinite x.1 d ∨ (Matches x.1 x.1 v ∧ allowed v x.2 y.2)) := by
  by_cases wf : WellFounded (Child x.1)
  · obtain ⟨v,hv⟩ := transcript_exists x.1 x.1 wf
    have out := transcript_table wf hv
    have no : ∀ d,¬Infinite x.1 d := fun d h => (invalid_iff x.1).mpr ⟨d,h⟩ wf
    have outputRule (z w : Bool×Cantor) : (match fromOutput (decode v) with
        | none => True
        | some (P,b) => sameClass P b z w) ↔ allowed v z w := by
      by_cases hg : GoodTree (decode v).1 <;> simp [fromOutput,allowed,hg]
    rw [relationOf,out]
    constructor
    · rintro ⟨eq,ans⟩; exact ⟨default,v,eq,Or.inr ⟨hv,(outputRule _ _).mp ans⟩⟩
    · rintro ⟨d,v',eq,bad|⟨hv',ans⟩⟩
      · exact (no d bad).elim
      · rw [transcript_unique wf hv' hv] at ans; exact ⟨eq,(outputRule _ _).mpr ans⟩
  · obtain ⟨d,hd⟩ := (invalid_iff _).mp wf
    simp only [relationOf,table,dif_neg wf,and_true]
    exact ⟨fun eq => ⟨d,default,eq,Or.inl hd⟩,fun ⟨_,_,eq,_⟩ => eq⟩

theorem analytic_relation : AnalyticSet {p : Vertex×Vertex | relationOf table p.1 p.2} := by
  let A : Set ((Vertex×Vertex)×(Index×Transcript)) := {p |
    p.1.1.1=p.1.2.1 ∧ (Infinite p.1.1.1 p.2.1 ∨
      (Matches p.1.1.1 p.1.1.1 p.2.2 ∧ allowed p.2.2 p.1.1.2 p.1.2.2))}
  have m : MeasurableSet A := (measurableSet_eq_fun (by fun_prop) (by fun_prop)).inter
    ((infinite_meas (by fun_prop) (by fun_prop)).union
      ((matches_meas (by fun_prop) (by fun_prop) (by fun_prop)).inter (allowed_meas (by fun_prop) (by fun_prop) (by fun_prop))))
  have eq : Prod.fst '' A = {p : Vertex×Vertex | relationOf table p.1 p.2} := by
    ext p; simp only [mem_setOf_eq,relation_characterization]
    exact ⟨fun ⟨⟨_,d,v⟩,h,rfl⟩ => ⟨d,v,h⟩,fun ⟨d,v,h⟩ => ⟨(p,d,v),h,rfl⟩⟩
  letI : BorelSpace Vertex := inferInstance
  letI : SecondCountableTopology Vertex := inferInstance
  letI : BorelSpace (Vertex × Vertex) := Prod.borelSpace
  rw [← eq]
  exact m.analyticSet_image (f:=Prod.fst) measurable_fst

end HypergraphProof
