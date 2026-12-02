module

public import SolvedProblems.PermutationFirstMinimum
public import Mathlib.ModelTheory.Semantics

@[expose] public section
namespace PermutationLimit.TwoOrders
open FirstOrder FirstOrder.Language AtomicGrowth Filter
open scoped Topology

inductive Symbol : ℕ → Type
  | position : Symbol 2
  | value : Symbol 2

def language : FirstOrder.Language := ⟨fun _ => Empty,Symbol⟩

/-- Both orders are interpreted on the positions of the same word. -/
@[instance_reducible] def structureOf (w : Word) : language.Structure (Fin w.length) where
  funMap := fun f => nomatch f
  RelMap := fun {k} r =>
    match k,r with
    | _,Symbol.position => fun args => args 0 < args 1
    | _,Symbol.value => fun args => w.get (args 0) < w.get (args 1)

def models (w : Word) (φ : language.Sentence) : Prop :=
  letI := structureOf w
  Sentence.Realize (Fin w.length) φ

def bound (i : Fin 2) : language.Term (Empty ⊕ Fin 2) := .var (.inr i)

def noEarlier (r : language.Relations 2) : language.BoundedFormula Empty 2 :=
  (r.boundedFormula₂ (bound 1) (bound 0)).not

/-- The sentence ∃x ∀y (¬(y <pos x) ∧ ¬(y <val x)). -/
def firstSentence : language.Sentence :=
  ((noEarlier Symbol.position ⊓ noEarlier Symbol.value).all).ex

theorem firstSentence_models (w : Word) : models w firstSentence ↔ firstMinimum w := by
  letI := structureOf w
  change (BoundedFormula.Realize firstSentence (default : Empty → Fin w.length) (default : Fin 0 → Fin w.length)) ↔ _
  simp only [firstSentence,BoundedFormula.realize_ex,BoundedFormula.realize_all,
    BoundedFormula.realize_inf,noEarlier,BoundedFormula.realize_not,BoundedFormula.realize_rel₂,
    bound,Term.realize_var,Sum.elim_inr]
  rfl

/-- This probability uses Mathlib's standard satisfaction relation, uniformly
over all distinct length-n permutations in the class. -/
noncomputable def sentenceProbability (A : Class) (φ : language.Sentence) (n : ℕ) : ℝ := by
  classical
  exact (((level A n).filter (fun w => models w φ)).card : ℝ) / (level A n).card

def LimitLaw (A : Class) : Prop :=
  ∀ φ : language.Sentence, ∃ p : ℝ,Tendsto (sentenceProbability A φ) atTop (𝓝 p)

theorem firstSentence_probability (A : Class) : sentenceProbability A firstSentence = probability A := by
  classical
  funext n
  unfold sentenceProbability probability witnesses
  simp only [firstSentence_models]

/-- Quantifier depth of native Mathlib two-order formulas. -/
def depth : ∀ {n}, language.BoundedFormula Empty n → ℕ
  | _,.falsum | _,.equal .. | _,.rel .. => 0
  | _,.imp p q => max (depth p) (depth q)
  | _,.all p => depth p + 1

theorem firstSentence_rank : depth firstSentence=2 := rfl

private theorem term_var {n} (t : language.Term (Empty ⊕ Fin n)) :
    ∃ i : Fin n,t=.var (.inr i) := by
  cases t with
  | var x => cases x with
    | inl a => exact a.elim
    | inr i => exact ⟨i,rfl⟩
  | func f _ => exact nomatch f

private def evalTerm (w : Word) {n} (a : Fin n → Fin w.length)
    (t : language.Term (Empty ⊕ Fin n)) : Fin w.length :=
  letI := structureOf w
  t.realize (Sum.elim Empty.elim a)

private theorem transfer {u w : Word} (hu : 0<u.length) (hw : 0<w.length) {n}
    (p : language.BoundedFormula Empty n) (h : depth p + n ≤ 1)
    (a : Fin n → Fin u.length) (b : Fin n → Fin w.length) :
    @BoundedFormula.Realize _ _ (structureOf u) _ _ p Empty.elim a ↔
    @BoundedFormula.Realize _ _ (structureOf w) _ _ p Empty.elim b := by
  induction p with
  | falsum => rfl
  | equal t s =>
    obtain ⟨i,rfl⟩ := term_var t
    obtain ⟨j,rfl⟩ := term_var s
    have e : i=j := Fin.ext (by have := i.isLt; have := j.isLt; simp [depth] at h; omega)
    subst j
    exact ⟨fun _ => rfl,fun _ => rfl⟩
  | rel r ts =>
    cases r with
    | position =>
      obtain ⟨i,hi⟩ := term_var (ts 0)
      obtain ⟨j,hj⟩ := term_var (ts 1)
      have e : i=j := Fin.ext (by have := i.isLt; have := j.isLt; simp [depth] at h; omega)
      subst j
      change (evalTerm u a (ts 0) < evalTerm u a (ts 1)) ↔ (evalTerm w b (ts 0) < evalTerm w b (ts 1))
      simp [hi,hj]
    | value =>
      obtain ⟨i,hi⟩ := term_var (ts 0)
      obtain ⟨j,hj⟩ := term_var (ts 1)
      have e : i=j := Fin.ext (by have := i.isLt; have := j.isLt; simp [depth] at h; omega)
      subst j
      change (u.get (evalTerm u a (ts 0)) < u.get (evalTerm u a (ts 1))) ↔ (w.get (evalTerm w b (ts 0)) < w.get (evalTerm w b (ts 1)))
      simp [hi,hj]
  | imp p q ip iq =>
    simp only [depth] at h
    exact imp_congr (ip (by omega) a b) (iq (by omega) a b)
  | all p ih =>
    simp only [depth] at h
    constructor
    · intro hp y
      exact (ih (by omega) (Fin.snoc a ⟨0,hu⟩) (Fin.snoc b y)).mp (hp _)
    · intro hp x
      exact (ih (by omega) (Fin.snoc a x) (Fin.snoc b ⟨0,hw⟩)).mpr (hp _)

private theorem models_eq (w : Word) (φ : language.Sentence) : models w φ ↔
    @BoundedFormula.Realize _ _ (structureOf w) _ _ φ Empty.elim default := by
  unfold models Sentence.Realize Formula.Realize
  rw [Subsingleton.elim (default : Empty → Fin w.length) Empty.elim]

theorem rank_one_uniform {A : Class} (all : ∀ n,(level A n).Nonempty) (φ : language.Sentence)
    (h : depth φ ≤ 1) : ∃ b : Bool,∀ n, 0<n → sentenceProbability A φ n = if b then 1 else 0 := by
  classical
  have same (n) (hn : 0<n) (w) (hw : w∈level A n) : models w φ ↔ models [0] φ := by
    obtain ⟨_,len,_⟩ := mem_level.mp hw
    rw [models_eq,models_eq]
    apply transfer (u:=w) (w:=[0]) (len ▸ hn) (by decide) φ (by simpa using h)
  by_cases yes : models [0] φ
  · refine ⟨true,fun n hn => ?_⟩
    have e := Finset.filter_eq_self.mpr (fun w hw => (same n hn w hw).mpr yes)
    simp [sentenceProbability,e,(Finset.card_pos.mpr (all n)).ne']
  · refine ⟨false,fun n hn => ?_⟩
    have e := Finset.filter_eq_empty_iff.mpr (fun w hw hy => yes ((same n hn w hw).mp hy))
    simp [sentenceProbability,e]

end PermutationLimit.TwoOrders
