import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
A kernel-reducible checker for three-variable integer Bézout identities.
A dense polynomial is a row of rows of rows of natural numbers, in
ascending order. A sparse signed polynomial is a list of monomial shifts.
A certificate has two sides, with no negative or rational literals needed
in the large dense arrays. The integer identity is interpreted in the
target ring only after the natural-coefficient calculation is verified.
-/
namespace DMM.Bezout

inductive Row (A : Type) where
  | nil
  | cons : A → Row A → Row A

namespace Row
variable {A : Type}
def plus (op : A → A → A) : Row A → Row A → Row A
  | nil, y => y
  | cons a r, nil => cons a r
  | cons a r, cons b s => cons (op a b) (plus op r s)

def action (f : A → A) : Row A → Row A
  | nil => nil
  | cons a r => cons (f a) (action f r)

def shift (z : A) (r : Row A) : ℕ → Row A
  | 0 => r
  | k+1 => cons z (shift z r k)

variable {K : Type*} [CommRing K]
def eval (f : A → K) (x : K) : Row A → K
  | nil => 0
  | cons a r => f a + x * eval f x r

lemma eval_plus (op : A → A → A) (f : A → K) (x : K)
    (h : ∀ a b, f (op a b) = f a + f b) (a b : Row A) :
    eval f x (plus op a b) = eval f x a + eval f x b := by
  induction a generalizing b with
  | nil => simp [plus,eval]
  | cons a t ih =>
    cases b with
    | nil => simp [plus,eval]
    | cons b s =>
      rw [plus,eval,ih,h,eval,eval]
      ring

lemma eval_action (op : A → A) (f : A → K) (x c : K)
    (h : ∀ a, f (op a) = c * f a) (a : Row A) :
    eval f x (action op a) = c * eval f x a := by
  induction a with
  | nil => simp [action,eval]
  | cons a t ih =>
    rw [action,eval,ih,h,eval]
    ring

lemma eval_shift (f : A → K) (x : K) (z : A) (h : f z = 0) (a : Row A) (k : ℕ) :
    eval f x (shift z a k) = x ^ k * eval f x a := by
  induction k with
  | zero => simp [shift]
  | succ k ih =>
    rw [shift,eval,h,ih,pow_succ]
    ring
end Row

open Row
abbrev Grid := Row (Row (Row ℕ))
def merge : Grid → Grid → Grid := plus (plus (plus Nat.add))
def move (c i j k : ℕ) (a : Grid) : Grid :=
  shift nil (action (fun b =>
    shift nil (action (fun d =>
      shift 0 (action (Nat.mul c) d) k) b) j) a) i

variable {K : Type*} [CommRing K]
def val (x y z : K) : Grid → K := eval (eval (eval Nat.cast z) y) x
theorem merge_val (x y z : K) (a b : Grid) :
    val x y z (merge a b) = val x y z a + val x y z b := by
  exact eval_plus _ _ _ (eval_plus _ _ _ (eval_plus _ _ _ Nat.cast_add)) _ _

theorem move_val (x y z : K) (c i j k : ℕ) (a : Grid) :
    val x y z (move c i j k a) = c * x^i * y^j * z^k * val x y z a := by
  have h (d : Row ℕ) :
      eval Nat.cast z (shift 0 (action (Nat.mul c) d) k) =
        (z^k * (c:K)) * eval Nat.cast z d := by
    rw [eval_shift _ _ _ (Nat.cast_zero),eval_action (Nat.mul c) Nat.cast z (c:K) (Nat.cast_mul c),mul_assoc]
  have h' (b : Row (Row ℕ)) :
      eval (eval Nat.cast z) y
        (shift nil (action (fun d => shift 0 (action (Nat.mul c) d) k) b) j) =
        (y^j * (z^k * (c:K))) * eval (eval Nat.cast z) y b := by
    rw [eval_shift (eval Nat.cast z) y nil rfl,eval_action _ _ _ _ h]
    ring
  unfold move val
  rw [eval_shift (eval (eval Nat.cast z) y) x nil rfl,eval_action _ _ _ _ h']
  ring

structure Term where
  c : ℕ
  i : ℕ
  j : ℕ
  k : ℕ

def mul : List Term → Grid → Grid
  | [], _ => nil
  | t::ts, a => merge (move t.c t.i t.j t.k a) (mul ts a)

def form (x y z : K) : List Term → K
  | [] => 0
  | t::ts => t.c * x^t.i * y^t.j * z^t.k + form x y z ts

theorem mul_val (x y z : K) (ts : List Term) (a : Grid) :
    val x y z (mul ts a) = form x y z ts * val x y z a := by
  induction ts with
  | nil => simp [form,mul,val,eval]
  | cons t ts ih =>
    rw [mul,merge_val,move_val,ih,form,add_mul]

structure Pair where
  pos : List Term
  neg : List Term
  up : Grid
  down : Grid

def lhs (p : Pair) := merge (mul p.pos p.up) (mul p.neg p.down)
def rhs (p : Pair) := merge (mul p.neg p.up) (mul p.pos p.down)
def atPoint (x y z : K) (p : Pair) := form x y z p.pos - form x y z p.neg

theorem pair_val (x y z : K) (p : Pair) (h : atPoint x y z p = 0) :
    val x y z (lhs p) = val x y z (rhs p) := by
  unfold lhs rhs
  rw [merge_val,merge_val,mul_val,mul_val,mul_val,mul_val,sub_eq_zero.mp h]

def total (side : Pair → Grid) (a b c d : Pair) :=
  merge (merge (side a) (side b)) (merge (side c) (side d))

def constGrid (d : ℕ) : Grid := cons (cons (cons d nil) nil) nil

theorem cert {K : Type*} [Field K] [CharZero K] (x y z : K) (a b c d : Pair) (n : ℕ)
    (hn : n ≠ 0) (pad : Grid)
    (eq : merge pad (total lhs a b c d) =
          merge pad (merge (constGrid n) (total rhs a b c d)))
    (ha : atPoint x y z a = 0) (hb : atPoint x y z b = 0)
    (hc : atPoint x y z c = 0) (hd : atPoint x y z d = 0) : False := by
  have e := congrArg (val x y z) eq
  unfold total at e
  simp only [merge_val,pair_val x y z a ha,pair_val x y z b hb,pair_val x y z c hc,
    pair_val x y z d hd,add_right_inj] at e
  have hv : val x y z (constGrid n) = 0 := add_right_cancel (e.symm.trans (zero_add _).symm)
  exact hn (by simpa [val,eval,constGrid] using hv)
end DMM.Bezout
