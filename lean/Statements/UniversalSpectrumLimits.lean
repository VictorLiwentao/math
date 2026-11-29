module

public import Mathlib.ModelTheory.Semantics
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

section

namespace BareInterpretations
open FirstOrder

/-- A quantifier-free tuple domain in the equality-only language. -/
inductive Domain (d : ℕ) where
  | bot
  | equal (i j : Fin d)
  | neg (a : Domain d)
  | conj (a b : Domain d)

abbrev Pattern (d : ℕ) := Fin d → Fin d → Bool

def pattern {d n : ℕ} (x : Fin d → Fin n) : Pattern d := fun i j => decide (x i = x j)

def Domain.accept {d : ℕ} (p : Pattern d) : Domain d → Bool
  | .bot => false
  | .equal i j => p i j
  | .neg a => !(a.accept p)
  | .conj a b => a.accept p && b.accept p

def Domain.output {d} (q : Domain d) (n : ℕ) :=
  (Finset.univ.filter (fun x : Fin d → Fin n => q.accept (pattern x))).card

def sizeFor {d} (a : Pattern d → Bool) (n : ℕ) :=
  (Finset.univ.filter (fun x : Fin d → Fin n => a (pattern x))).card

/-- Truth in some interpretation of the source language on exactly n elements. -/
def hasModel {L : Language.{0,0}} (φ : L.Sentence) (n : ℕ) : Prop :=
  ∃ st : L.Structure (Fin n), @Language.Sentence.Realize L (Fin n) st φ

def Reduces {L : Language.{0,0}} (φ : L.Sentence) (U : Set ℕ) {d} (q : Domain d) :=
  ∀ n, 0<n → (hasModel φ n ↔ q.output n ∈ U)

/-- A single sentence using equality only, with exactly one allowed model order. -/
def exactSize (m : ℕ) : Language.empty.Sentence :=
  Language.Sentence.cardGe _ m ⊓ (Language.Sentence.cardGe _ (m+1)).not

theorem singleton_spectrum (m n : ℕ) : hasModel (exactSize m) n ↔ n=m := by
  have test (st : Language.empty.Structure (Fin n)) :
      @Language.Sentence.Realize _ _ st (exactSize m) ↔ n=m := by
    let _ := st
    simp only [exactSize,Language.Sentence.realize_inf,Language.Sentence.realize_not,
      Language.Sentence.realize_cardGe,Cardinal.mk_fin,Nat.cast_le]
    omega
  exact ⟨fun ⟨st,h⟩ => (test st).mp h, fun h => ⟨_,(test Language.emptyStructure).mpr h⟩⟩

/-- A fixed bound on arity permits only finitely many interpretations, even
if formula lengths are unbounded: the accepted truth table is finite. -/
theorem dimension_obstruction (D : ℕ) (U : Set ℕ) :
    ∃ m : ℕ, 0<m ∧ ∀ d ≤ D, ∀ q : Domain d, ¬ Reduces (exactSize m) U q := by
  classical
  by_contra! h
  have existsInput (i : ℕ) : ∃ code : (j : Fin (D+1)) × (Pattern j.val → Bool),
      ∀ n, 0<n → (n=i+1 ↔ sizeFor code.2 n ∈ U) := by
    obtain ⟨d,hd,q,hq⟩ := h (i+1) (by omega)
    exact ⟨⟨⟨d,by omega⟩,fun p => q.accept p⟩, fun n hn =>
      (singleton_spectrum _ _).symm.trans (hq n hn)⟩
  choose f hf using existsInput
  obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hi := (hf i (i+1) (by omega)).mp rfl
  rw [e] at hi
  exact ne (Nat.succ.inj ((hf j _ (by omega)).mpr hi))

theorem output_le {d} (q : Domain d) (n : ℕ) : q.output n ≤ n^d := by
  have h := Finset.card_filter_le (s := Finset.univ) (p := fun x : Fin d → Fin n => q.accept (pattern x))
  simpa [Domain.output,Fintype.card_pi_const] using h

theorem output_monotone {d} (q : Domain d) : Monotone q.output := by
  intro a b h
  let e := Fin.castLEEmb h
  apply Finset.card_le_card_of_injOn (fun x i => e (x i))
  · intro x hx
    have hp : pattern (fun i => e (x i)) = pattern x := by
      funext i j
      simp [pattern,e.injective.eq_iff]
    simpa [hp] using hx
  · intro x hx y hy eq
    exact funext fun i => e.injective (congrFun eq i)

end BareInterpretations

end

section

namespace BareInterpretations
open FirstOrder

inductive Unary : ℕ → Type where
  | sym : Unary 1

def unaryLanguage : Language := ⟨Unary,fun _ => Empty⟩

def app {α : Type} (x : unaryLanguage.Term α) : unaryLanguage.Term α := .func Unary.sym (fun _ => x)

def perfectPairs : unaryLanguage.Sentence :=
  let x : unaryLanguage.Term (Empty ⊕ Fin 1) := .var (.inr 0)
  .all ((Language.BoundedFormula.equal (app (app x)) x) ⊓ (Language.BoundedFormula.equal (app x) x).not)

def step {n} (st : unaryLanguage.Structure (Fin n)) (x : Fin n) : Fin n :=
  st.funMap Unary.sym (fun _ => x)

theorem pairs_semantics {n} (st : unaryLanguage.Structure (Fin n)) :
    @Language.Sentence.Realize _ _ st perfectPairs ↔
    ∀ x, step st (step st x) = x ∧ step st x ≠ x := by
  let _ := st
  change (∀ x : Fin n, _) ↔ _
  apply forall_congr'
  intro x
  simp [perfectPairs,Language.BoundedFormula.realize_inf,Language.BoundedFormula.realize_not,
    Language.BoundedFormula.Realize, Language.Term.realize,app, step,Fin.snoc]

theorem even_of_pairing {n} (f : Fin n → Fin n) (h : ∀ x, f (f x)=x ∧ f x≠x) : Even n := by
  classical
  let s := Finset.univ.filter fun i => i<f i
  have low (i : Fin n) : i∈s ↔ i<f i := by simp [s]
  have high (i : Fin n) : i∈sᶜ ↔ f i < i := by rw [Finset.mem_compl,low]; have hi := (h i).2; omega
  let e : ↥s ≃ ↥(sᶜ : Finset _) :=
    { toFun := fun i => ⟨f i,(high _).mpr (by rw [(h _).1]; exact (low _).mp i.property)⟩
      invFun := fun i => ⟨f i,(low _).mpr (by rw [(h _).1]; exact (high _).mp i.property)⟩
      left_inv := fun i => Subtype.ext (h _).1
      right_inv := fun i => Subtype.ext (h _).1 }
  have eq := Fintype.card_congr e
  simp only [Fintype.card_coe,Finset.card_compl,Fintype.card_fin] at eq
  have bound : s.card ≤ n := by simpa using s.card_le_univ
  exact ⟨s.card,by omega⟩

def swapHalf (m : ℕ) (i : Fin (m+m)) : Fin (m+m) :=
  if h : i.val < m then ⟨i.val+m,by omega⟩ else ⟨i.val-m,by omega⟩

theorem swap_val (m : ℕ) (i : Fin (m+m)) :
    (swapHalf m i).val = if i.val < m then i.val+m else i.val-m := by
  unfold swapHalf
  split <;> simp_all

theorem swap_invol (m : ℕ) (i : Fin (m+m)) :
    swapHalf m (swapHalf m i) = i ∧ swapHalf m i ≠ i := by
  have hi := i.isLt
  constructor
  · apply Fin.ext
    rw [swap_val,swap_val]
    by_cases lo : i.val < m
    · simp [lo]
    · have lt : i.val-m < m := by omega
      simp [lo,lt]
      omega
  · intro h
    have eq := congrArg Fin.val h
    rw [swap_val] at eq
    split at eq <;> omega

def pairModel (m : ℕ) : unaryLanguage.Structure (Fin (m+m)) where
  funMap := fun {d} u => match u with | .sym => fun xs => swapHalf m (xs 0)
  RelMap := fun {_} e => nomatch e

theorem even_spectrum (n : ℕ) : hasModel perfectPairs n ↔ Even n := by
  constructor
  · rintro ⟨st,h⟩
    exact even_of_pairing _ ((pairs_semantics st).mp h)
  · rintro ⟨m,rfl⟩
    exact ⟨pairModel m,(pairs_semantics (pairModel m)).mpr (swap_invol m)⟩

/-- The target may be any set of natural numbers. The interpretations must
work on every positive order; zero is allowed as an output domain size. -/
def Universal (U : Set ℕ) := ∀ (L : Language.{0,0}) (φ : L.Sentence),
  ∃ d, ∃ q : Domain d, Reduces φ U q

/-- Counting function on positive orders up to and including X. -/
noncomputable def countUpTo (U : Set ℕ) (X : ℕ) : ℕ :=
  by classical exact ((Finset.Icc 1 X).filter (· ∈ U)).card

theorem parity_growth {U : Set ℕ} {d} (q : Domain d) (r : Reduces perfectPairs U q) :
    ∀ N, N ≤ countUpTo U ((2*N+2)^d) := by
  classical
  have alt (n : ℕ) : (q.output (n+1) ∈ U) ↔ Even (n+1) :=
    ((r _ (by omega)).symm).trans (even_spectrum _)
  have strict : StrictMono (fun n => q.output (n+1)) := by
    apply strictMono_nat_of_lt_succ
    intro i
    have le := output_monotone q (show i+1 ≤ i+1+1 by omega)
    apply lt_of_le_of_ne le
    intro eq
    have e : Even (i+1) ↔ Even (i+1+1) := by rw [← alt i,← alt (i+1),eq]
    simp only [Nat.even_iff] at e
    omega
  intro N
  let f : ℕ → ℕ := fun i => q.output (2*i+2)
  have inj : Function.Injective f := by
    intro a b he
    have r : 2*a+1=2*b+1 := strict.injective he
    omega
  let s := (Finset.range N).image f
  have subset : s ⊆ (Finset.Icc 1 ((2*N+2)^d)).filter (· ∈ U) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    have jN := Finset.mem_range.mp hj
    have inc : q.output 1 < f j := strict (show 0<2*j+1 by omega)
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,?_⟩,?_⟩
    · exact (output_le q (2*j+2)).trans (Nat.pow_le_pow_left (by omega) _)
    · exact (alt (2*j+1)).mpr ⟨j+1,by omega⟩
  have bound := Finset.card_le_card subset
  simpa [s,countUpTo,Finset.card_image_of_injective _ inj] using bound

/-- Every universal target has a power-law lower bound along an explicit
unbounded sequence of arguments. Dimension zero cannot realize parity. -/
theorem density_obstruction (U : Set ℕ) (h : Universal U) :
    ∃ d, 0<d ∧ ∀ N, N ≤ countUpTo U ((2*N+2)^d) := by
  obtain ⟨d,q,hq⟩ := h _ perfectPairs
  have b := parity_growth q hq
  refine ⟨d,?_,b⟩
  by_contra! z
  have e : d=0 := by omega
  have bad := b (countUpTo U 1 + 1)
  rw [e,pow_zero] at bad
  omega

end BareInterpretations

end
