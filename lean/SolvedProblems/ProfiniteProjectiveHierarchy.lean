module

public import SolvedProblems.ProfiniteArithmeticMatrix
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section
noncomputable section
namespace ProfiniteGraph
open MeasureTheory Set

theorem BP.preimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {P : Y→Prop}
    (h : BP P) {f : X→Y} (cf : Continuous f) : BP (fun x=>P (f x)) := by
  borelize X Y
  exact cf.measurable h

/-- The boldface projective hierarchy in projection/complement normal form.
Level zero is the Borel sets. Each positive level projects a complement
along Baire space, allowing arbitrary Borel parameters. -/
def SigmaLevel {X : Type} [TopologicalSpace X] : ℕ→(X→Prop)→Prop
  | 0,A=>BP A
  | k+1,A=>∃B : X×Baire→Prop,SigmaLevel k B ∧ ∀x,A x ↔ ∃y,¬B (x,y)

def PiLevel {X : Type} [TopologicalSpace X] (k : ℕ) (A : X→Prop) := SigmaLevel k (fun x=>¬A x)

theorem SigmaLevel.guards {X : Type} [TopologicalSpace X] {k : ℕ} {A E : X→Prop}
    (σ : SigmaLevel k A) (b : BP E) : SigmaLevel k (fun x=>E x ∧ A x) ∧ SigmaLevel k (fun x=>E x ∨ A x) := by
  induction k generalizing X with
  | zero => exact ⟨b.both σ,b.either σ⟩
  | succ k ih =>
    classical
    obtain ⟨B,hB,defn⟩:=σ
    obtain ⟨i,u⟩:=ih hB (b.neg.preimage (continuous_fst (Y:=Baire)))
    constructor
    · refine ⟨_,u,fun x=>?_⟩
      change (E x ∧ A x) ↔ ∃y,¬(¬E x ∨ B (x,y))
      rw [defn];simp only [not_or,not_not,exists_and_left]
    · refine ⟨_,i,fun x=>?_⟩
      change (E x ∨ A x) ↔ ∃y,¬(¬E x ∧ B (x,y))
      rw [defn];by_cases h:E x <;> simp [h]

def ContinuousHard {X : Type} [TopologicalSpace X] (k : ℕ) (A : X→Prop) :=
  ∀P : (ℕ→Bool)→Prop,SigmaLevel k P→∃f : (ℕ→Bool)→X,Continuous f ∧ ∀x,P x↔A (f x)

namespace MFormula
inductive Prefix : ℕ→{i j : ℕ}→MFormula i j→Prop
  | zero {i j} {φ : MFormula i j} (h : Matrix φ) : Prefix 0 φ
  | step {k i j} {φ : MFormula i (j+1)} (h : Prefix k φ) : Prefix (k+1) φ.allS.neg

theorem Prefix.upper {k i j : ℕ} {φ : MFormula i j} (h : Prefix k φ)
    {X : Type} [TopologicalSpace X] {T : X→Tower} (cf : Continuous T) (A : Fin i→Tower.Name)
    (Y : Fin j→X→Baire) (cy : ∀b,Continuous (Y b)) :
    SigmaLevel k (fun x=>(T x).interpret φ A (fun b=>Y b x)) := by
  induction h generalizing X with
  | zero mat => exact mat.borel cf A Y cy
  | @step k i j φ pre ih =>
    let F (z : X×Baire):=T z.1
    let W : Fin (j+1)→X×Baire→Baire:=Fin.cons Prod.snd (fun b z=>Y b z.1)
    have cW (b : Fin (j+1)) : Continuous (W b) := by
      refine Fin.cases continuous_snd (fun l=>(cy l).comp continuous_fst) b
    have s:=ih (cf.comp continuous_fst) A W cW
    have v:=Tower.borel_valid (cf.comp (continuous_fst (Y:=Baire))) continuous_snd
    refine ⟨_,(s.guards v.neg).2,fun x=>?_⟩
    change (¬∀y,(T x).valid y→(T x).interpret φ A (Fin.cons y (fun b=>Y b x))) ↔
      ∃y,¬(¬(T x).valid y∨(T x).interpret φ A (fun b=>W b (x,y)))
    have eq (y : Baire) : (fun b=>W b (x,y))=Fin.cons y (fun b=>Y b x) := by
      funext b;refine Fin.cases ?_ (fun _=>?_) b <;> rfl
    simp only [eq,not_forall,Classical.not_imp,not_or,not_not,exists_prop]

theorem Prefix.satisfaction {k : ℕ} {φ : MFormula 0 0} (h : Prefix k φ) :
    SigmaLevel k (fun T : Tower=>T.satisfies φ.sentence) := by
  have eq : (fun T : Tower=>T.satisfies φ.sentence)=(fun T=>T.interpret φ Fin.elim0 Fin.elim0) := by
    funext T;exact propext (T.interpret_sentence φ).symm
  rw [eq]
  have base := h.upper (X:=Tower) continuous_id Fin.elim0 (fun b=>b.elim0) (fun b=>b.elim0)
  convert base using 1
  funext T
  congr 1
  funext b;exact b.elim0

end MFormula
end ProfiniteGraph
