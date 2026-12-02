module

public import Mathlib.Data.Fintype.Sigma
public import SolvedProblems.HypergraphSectionCodes
public import SolvedProblems.HypergraphSimultaneousRefinement
public import SolvedProblems.HypergraphWordMeasurable
@[expose] public section
noncomputable section
namespace HypergraphFusion
open HypergraphBaire Set MeasureTheory Classical TopologicalSpace
variable {C : Type*} [MeasurableSpace C]

def Safe {k : ℕ} (G : OpenCode C (Fin k→D)) (c : C) (w : Fin k→Word) :=
  ∃ B : Basis (Fin k→D),c ∈ G.active B ∧ box w ⊆ B.val

theorem safe_meas {k : ℕ} (G : OpenCode C (Fin k→D)) (w : Fin k→Word) :
    MeasurableSet {c | Safe G c w} := by
  simp only [Safe,setOf_exists,setOf_and]
  exact MeasurableSet.iUnion fun B => (G.measurable B).inter (MeasurableSet.const _)

def Meets {arity : ℕ→ℕ} (G : ∀ i,OpenCode C (Fin (arity i)→D)) (c : C) {n : ℕ}
    (w : Stage (n+1)) (r : Constraint arity n) := Safe (G r.1) c (w ∘ r.2)

theorem refine_finite {arity : ℕ→ℕ} (G : ∀ i,OpenCode C (Fin (arity i)→D))
    (dense : ∀ i c,Dense ((G i).sectionSet c)) (c : C) {n : ℕ}
    (r : Finset (Constraint arity n)) (w : Stage (n+1)) :
    ∃ u : Stage (n+1),(∀ i,Refines (u i) (w i)) ∧ ∀ a ∈ r,Meets G c u a := by
  let U (i : ℕ) := {B : Set (Fin (arity i)→D) | ∃ j : Basis (Fin (arity i)→D),c∈(G i).active j ∧ B=j.val}
  have union (i : ℕ) : ⋃₀ U i=(G i).sectionSet c := by
    ext z
    exact ⟨fun ⟨_,⟨B,a,rfl⟩,hz⟩ => ⟨B,a,hz⟩,fun ⟨B,a,hz⟩ => ⟨B.val,⟨B,a,rfl⟩,hz⟩⟩
  obtain ⟨u,ref,ok⟩ := finite_requirements U (fun i _ ⟨B,_,eq⟩ => eq ▸ isOpen_of_mem_countableBasis B.prop)
    (fun i => union i ▸ dense i c) r w
  refine ⟨u,ref,fun a ar => ?_⟩
  obtain ⟨_,⟨B,active,rfl⟩,sub⟩ := ok a ar
  exact ⟨B,active,sub⟩

def Suitable {arity : ℕ→ℕ} (G : ∀ i,OpenCode C (Fin (arity i)→D))
    (c : C) {n : ℕ} (w : Stage n) (u : Stage (n+1)) :=
  (∀ s,Refines (u s) (child (w (parent s)) (s (Fin.last n)))) ∧ ∀ r,Meets G c u r

theorem suitable_exists {arity : ℕ→ℕ} (G : ∀ i,OpenCode C (Fin (arity i)→D))
    (dense : ∀ i c,Dense ((G i).sectionSet c)) (c : C) {n : ℕ} (w : Stage n) :
    ∃ u,Suitable G c w u := by
  obtain ⟨u,ref,good⟩ := refine_finite G dense c (n:=n) Finset.univ
    (fun s => child (w (parent s)) (s (Fin.last n)))
  exact ⟨u,ref,fun r => good r (Finset.mem_univ _)⟩

theorem select_countable {A : Type*} [Countable A] [Nonempty A] [MeasurableSpace A]
    (p : C→A→Prop) (mp : ∀ a,MeasurableSet {c | p c a}) (h : ∀ c,∃ a,p c a) :
    ∃ f : C→A,Measurable f ∧ ∀ c,p c (f c) := by
  obtain ⟨enum,onto⟩ := exists_surjective_nat A
  have hex (c : C) : ∃ n,p c (enum n) := by obtain ⟨a,ha⟩ := h c; obtain ⟨n,rfl⟩ := onto a; exact ⟨n,ha⟩
  exact ⟨fun c => enum (Nat.find (hex c)),(measurable_of_countable enum).comp
    (measurable_find hex fun n => mp _),fun c => Nat.find_spec (hex c)⟩

theorem uniform_tree {arity : ℕ→ℕ} (G : ∀ i,OpenCode C (Fin (arity i)→D))
    (dense : ∀ i c,Dense ((G i).sectionSet c)) :
    ∃ T : C→Tree,(∀ n,Measurable fun c => T c n) ∧ (∀ c,GoodTree (T c)) ∧
      ∀ c n (r : Constraint arity n),Meets G c (T c (n+1)) r := by
  let S n := {f : C→Stage n // Measurable f}
  have next {n} (w : S n) : ∃ u : S (n+1),∀ c,Suitable G c (w.val c) (u.val c) := by
    have meas (u : Stage (n+1)) : MeasurableSet {c | Suitable G c (w.val c) u} := by
      have eq : {c | Suitable G c (w.val c) u} =
          ⋃ old : Stage n,{c | w.val c=old} ∩ {c | Suitable G c old u} := by ext c; simp
      rw [eq]; apply MeasurableSet.iUnion; intro old
      apply (w.prop (measurableSet_singleton old)).inter
      simp only [Suitable,setOf_and]
      apply (MeasurableSet.const _).inter
      rw [setOf_forall]
      exact MeasurableSet.iInter fun r => safe_meas _ _
    obtain ⟨u,mu,ok⟩ := select_countable (fun c u => Suitable G c (w.val c) u) meas
      (fun c => suitable_exists G dense c _)
    exact ⟨⟨u,mu⟩,ok⟩
  let root : S 0 := ⟨fun _ _ => child (cut (fun _ => false) 0) false,measurable_const⟩
  let seq : (n : ℕ)→S n := Nat.rec root (fun _ w => (next w).choose)
  have good (n : ℕ) := (next (seq n)).choose_spec
  exact ⟨fun c n => (seq n).val c,fun n => (seq n).prop,fun c => ⟨fun _ => Subset.rfl,fun n => (good n c).1⟩,
    fun c n => (good n c).2⟩

end HypergraphFusion
