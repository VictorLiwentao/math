module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring

@[expose] public section
namespace TypeDEulerian
open Finset

/-- Successive signed ranks when a new rightmost entry is appended. -/
def SignedCode : ℕ→Type
  | 0 => Unit
  | n+1 => Fin (2*(n+1)) × SignedCode n

instance codesFinite : (n : ℕ) → Fintype (SignedCode n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => letI := codesFinite n; inferInstanceAs (Fintype (Fin (2*(n+1))×SignedCode n))

def minus {n} (i : Fin (2*(n+1))) : Bool := decide (n < i.val)

def magnitude {n} (i : Fin (2*(n+1))) : Fin (n+1) :=
  if i.val≤n then ⟨n-i.val,by omega⟩ else ⟨i.val-(n+1),by have := i.isLt; omega⟩

theorem rank_unique {n} {i j : Fin (2*(n+1))} (hs : minus i=minus j)
    (hm : magnitude i=magnitude j) : i=j := by
  apply Fin.ext
  have h := congrArg Fin.val hm
  simp only [minus,decide_eq_decide] at hs
  unfold magnitude at h; split at h <;> split at h <;> dsimp at h <;> omega

/-- Both position functions use indices from the rightmost entry to the leftmost. -/
def absWord : {n : ℕ}→SignedCode n→Fin n→Fin n
  | 0,_ => Fin.elim0
  | _+1,c => Fin.cases (magnitude c.1) (fun j => (magnitude c.1).succAbove (absWord c.2 j))

def signs : {n : ℕ}→SignedCode n→Fin n→Bool
  | 0,_ => Fin.elim0
  | _+1,c => Fin.cases (minus c.1) (fun j => signs c.2 j)

theorem absWord_injective {n} (c : SignedCode n) : Function.Injective (absWord c) := by
  induction n with
  | zero => exact Function.injective_of_subsingleton _
  | succ n ih =>
    intro i j e
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [absWord,Fin.cases_zero,Fin.cases_succ] at e ⊢
    · exact False.elim (Fin.ne_succAbove _ _ e)
    · exact False.elim (Fin.succAbove_ne _ _ e)
    · exact congrArg Fin.succ (ih c.2 (Fin.succAbove_right_injective e))

theorem signed_injective {n} {c d : SignedCode n} (a : absWord c=absWord d) (s : signs c=signs d) : c=d := by
  induction n with
  | zero => exact Subsingleton.elim (α:=Unit) _ _
  | succ n ih =>
    rcases c with ⟨i,c⟩; rcases d with ⟨j,d⟩
    have h := rank_unique (i:=i) (j:=j) (congrFun s 0) (congrFun a 0)
    subst j
    congr 1
    apply ih
    · funext x; exact Fin.succAbove_right_injective (congrFun a x.succ)
    · funext x; exact congrFun s x.succ

abbrev SignedPermutation (n : ℕ) := Equiv.Perm (Fin n) × (Fin n→Bool)

theorem absWord_bijective {n} (c : SignedCode n) : Function.Bijective (absWord c) :=
  ⟨absWord_injective c,Finite.surjective_of_injective (absWord_injective c)⟩

noncomputable def signedPermutation {n} (c : SignedCode n) : SignedPermutation n :=
  (Equiv.ofBijective (absWord c) (absWord_bijective c),signs c)

theorem count_codes (n : ℕ) : Fintype.card (SignedCode n)=n.factorial*2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    change Fintype.card (Fin (2*(n+1))×SignedCode n)=_
    simp [ih,Nat.factorial_succ,pow_succ]; ring

theorem signedPermutation_bijective (n : ℕ) : Function.Bijective (@signedPermutation n) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro c d e
    exact signed_injective (congrArg (fun z : SignedPermutation n => DFunLike.coe z.1) e) (congrArg Prod.snd e)
  · simp [count_codes,SignedPermutation,Fintype.card_perm]

/-- Signed letters use absolute values 1 through n. -/
def letter {n} (b : Bool) (a : Fin n) : ℤ := if b then -((a.val:ℤ)+1) else a.val+1

def word {n} (c : SignedCode n) (i : Fin n) : ℤ := letter (signs c i) (absWord c i)

def negativeCount {n} (b : Fin n→Bool) : ℕ := ∑ i, if b i then 1 else 0

def descentCount {n} (w : Fin (n+2)→ℤ) : ℕ :=
  (if w (Fin.last (n+1))+w (Fin.last n).castSucc<0 then 1 else 0) +
    ∑ i : Fin (n+1), if w i.succ>w i.castSucc then 1 else 0

theorem val_above {n} (a : Fin (n+1)) (b : Fin n) :
    (a.succAbove b).val = if b.val<a.val then b.val else b.val+1 := by
  simp only [Fin.succAbove]; split <;> simp_all [Fin.lt_def]

theorem compare_above {n} (a : Fin (n+1)) (i j : Fin n) (b c : Bool) :
    letter b (a.succAbove i)>letter c (a.succAbove j) ↔ letter b i>letter c j := by
  cases b <;> cases c <;> simp [letter,val_above] <;> split <;> split <;> omega

theorem sum_above {n} (a : Fin (n+1)) (i j : Fin n) (b c : Bool) :
    letter b (a.succAbove i)+letter c (a.succAbove j)<0 ↔ letter b i+letter c j<0 := by
  cases b <;> cases c <;> simp [letter,val_above] <;> split <;> split <;> omega

end TypeDEulerian
