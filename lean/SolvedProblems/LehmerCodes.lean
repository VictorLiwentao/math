module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section
namespace Lehmer
open Finset

/-- Zero-based ranks among the remaining entries, from left to right. -/
def Code : ℕ→Type
  | 0 => Unit
  | n+1 => Fin (n+1) × Code n

instance codeEq : (n : ℕ) → DecidableEq (Code n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n+1 => letI := codeEq n; inferInstanceAs (DecidableEq (Fin (n+1) × Code n))

instance codeFin : (n : ℕ) → Fintype (Code n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => letI := codeFin n; inferInstanceAs (Fintype (Fin (n+1) × Code n))

def decode : {n : ℕ} → Code n → Fin n→Fin n
  | 0,_ => Fin.elim0
  | n+1,c => Fin.cases c.1 (fun j => c.1.succAbove (decode c.2 j))

theorem tick_bound (n t : ℕ) : t%(n+1)<n+1 := Nat.mod_lt t (Nat.succ_pos n)

def tick (n t : ℕ) : Fin (n+1) := ⟨t%(n+1),tick_bound n t⟩

def rotate (t : ℕ) : {n : ℕ} → Code n→Code n
  | 0,c => c
  | n+1,c => (c.1+(tick n t), rotate t c.2)

theorem decode_injective {n} (c : Code n) : Function.Injective (decode c) := by
  induction n with
  | zero => exact Function.injective_of_subsingleton _
  | succ n ih =>
    intro i j h
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [decode,Fin.cases_zero,Fin.cases_succ] at h ⊢
    · exact False.elim (Fin.ne_succAbove _ _ h)
    · exact False.elim (Fin.succAbove_ne _ _ h)
    · exact congrArg Fin.succ (ih c.2 (Fin.succAbove_right_injective h))

theorem decode_bijective {n} (c : Code n) : Function.Bijective (decode c) :=
  ⟨decode_injective c,Finite.surjective_of_injective (decode_injective c)⟩

noncomputable def permutation {n} (c : Code n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (decode c) (decode_bijective c)

theorem decode_codes {n} : Function.Injective (@decode n) := by
  induction n with
  | zero => intro a b _; exact Subsingleton.elim (α := Unit) a b
  | succ n ih =>
    rintro ⟨a,c⟩ ⟨b,d⟩ h
    have ab := congrFun h 0
    change a=b at ab
    subst b
    congr 1
    apply ih; funext i
    exact Fin.succAbove_right_injective (congrFun h i.succ)

theorem code_card (n : ℕ) : Fintype.card (Code n)=n.factorial := by
  induction n with
  | zero => decide
  | succ n ih => change Fintype.card (Fin (n+1) × Code n)=_; simp [ih,Nat.factorial_succ]

theorem all_permutations {n} (p : Equiv.Perm (Fin n)) : ∃ c : Code n, permutation c=p := by
  have hin : Function.Injective (@permutation n) := fun _ _ e => decode_codes (congrArg DFunLike.coe e)
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hin,by simp [code_card,Fintype.card_perm]⟩ |>.2 p

@[simp] theorem rotate_zero {n} (c : Code n) : rotate 0 c=c := by
  induction n with
  | zero => rfl
  | succ n ih => rcases c with ⟨a,d⟩; change (a+tick n 0,rotate 0 d)=(a,d); rw [ih]; congr 1; exact add_zero a

/-- The rightmost radix-two digit is inverted, with every other digit
left unchanged. The radix-four digit prevents a rotation reaching the
original code. -/
def twist : (n : ℕ) → Code (n+4)→Code (n+4)
  | 0,c => (c.1,c.2.1,c.2.2.1+1,c.2.2.2)
  | n+1,c => (c.1,twist n c.2)

theorem twist_disjoint (n : ℕ) (c : Code (n+4)) (t : ℕ) : rotate t (twist n c)≠c := by
  induction n with
  | zero =>
    rintro h
    have e4 : c.1 + (tick 3 t) = c.1 := congrArg Prod.fst h
    have e2 : c.2.2.1+1+(tick 1 t) = c.2.2.1 := congrArg (fun w : Code 4 => w.2.2.1) h
    have f4 : (tick 3 t)=0 := add_left_cancel (e4.trans (add_zero c.1).symm)
    have f2 : (1:Fin 2)+(tick 1 t)=0 := add_left_cancel ((add_assoc _ _ _).symm.trans (e2.trans (add_zero c.2.2.1).symm))
    have a := congrArg Fin.val f4
    have b := congrArg Fin.val f2
    simp [Fin.val_add,tick] at a b
    omega
  | succ n ih => exact fun e => ih c.2 (congrArg Prod.snd e)

end Lehmer
