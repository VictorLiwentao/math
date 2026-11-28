module

public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

namespace RootDestruction

/-- The finite rooted trees used as witnesses have at most two children. -/
inductive Tree where
  | leaf
  | unary (child : Tree)
  | fork (left right : Tree)

open RootDestruction.Tree Polynomial

def size : Tree → ℕ
  | leaf => 1
  | unary a => 1 + size a
  | fork a b => 1 + size a + size b

/-- Root matching allows either bijection of two unordered children. -/
inductive Iso : Tree → Tree → Prop where
  | leaf : Iso .leaf .leaf
  | unary {a b} : Iso a b → Iso (.unary a) (.unary b)
  | fork {a b c d} : Iso a c → Iso b d → Iso (.fork a b) (.fork c d)
  | swap {a b c d} : Iso a d → Iso b c → Iso (.fork a b) (.fork c d)

def invariant : Tree → ℕ
  | leaf => 1
  | unary a => 2 * invariant a
  | fork a b => 1 + invariant a * invariant b

theorem invariant_iso {a b} (h : Iso a b) : invariant a = invariant b := by
  induction h <;> simp_all [invariant,Nat.mul_comm]

/-- Burghart's admissible-subtree polynomial, with leaves treated separately. -/
def A {R : Type*} [CommRing R] (x y : R) : Tree → R
  | leaf => y
  | unary a => y + x * A x y a
  | fork a b => y + x * (A x y a * A x y b)

noncomputable def rootTerm {R : Type*} [CommRing R] (z : R) (t : Tree) : R :=
  ((1 - A (X : ℤ[X]) (1 - X) t).divX).eval₂ (Int.castRingHom R) z

/-- Burghart's trivariate destruction polynomial in a commutative ring. -/
noncomputable def M {R : Type*} [CommRing R] (x y z : R) : Tree → R
  | leaf => 1
  | unary a => rootTerm z (unary a) + x * M x y z a
  | fork a b => rootTerm z (fork a b) + x * (M x y z a * A x y b + M x y z b * A x y a)

def seed₀ := fork (fork leaf leaf) (unary (fork leaf (unary leaf)))
def seed₁ := fork (unary leaf) (fork leaf (unary (fork leaf leaf)))
def tree₀ := fork (fork seed₀ seed₀) (fork seed₁ seed₁)
def tree₁ := fork (fork seed₀ seed₁) (fork seed₀ seed₁)

theorem seed_eq {R : Type*} [CommRing R] (x y : R) : A x y seed₀ = A x y seed₁ := by
  simp only [seed₀,seed₁,A]
  ring

theorem branch_eq {R : Type*} [CommRing R] (x y : R) :
    A x y (fork seed₀ seed₀) = A x y (fork seed₀ seed₁) ∧
    A x y (fork seed₁ seed₁) = A x y (fork seed₀ seed₁) := by simp [A,seed_eq]

theorem sameA {R : Type*} [CommRing R] (x y : R) : A x y tree₀ = A x y tree₁ := by
  simp [tree₀,tree₁,A,seed_eq]

theorem sameM {R : Type*} [CommRing R] (x y z : R) : M x y z tree₀ = M x y z tree₁ := by
  have rt : rootTerm z tree₀ = rootTerm z tree₁ := by simp only [rootTerm,sameA]
  have aa := branch_eq (X : ℤ[X]) (1-X)
  have rr : rootTerm z (fork seed₀ seed₀) = rootTerm z (fork seed₀ seed₁) ∧
      rootTerm z (fork seed₁ seed₁) = rootTerm z (fork seed₀ seed₁) := by
    simp only [rootTerm,aa.1,aa.2,and_self]
  change rootTerm z tree₀ + _ = rootTerm z tree₁ + _
  rw [rt]
  congr 1
  simp only [M,rr.1,rr.2,A,seed_eq]
  ring

def extend : ℕ → Tree → Tree
  | 0,t => t
  | n+1,t => unary (extend n t)

theorem extend_size (n : ℕ) (t : Tree) : size (extend n t) = n + size t := by
  induction n with
  | zero => simp [extend]
  | succ n ih => simp [extend,size,ih]; omega

theorem extend_invariant (n : ℕ) (t : Tree) : invariant (extend n t) = 2^n * invariant t := by
  induction n with
  | zero => simp [extend]
  | succ n ih => simp [extend,invariant,ih,pow_succ]; ring

theorem extend_A (n : ℕ) {R : Type*} [CommRing R] (x y : R) :
    A x y (extend n tree₀) = A x y (extend n tree₁) := by
  induction n with
  | zero => exact sameA _ _
  | succ n ih => simp [extend,A,ih]

theorem extend_M (n : ℕ) {R : Type*} [CommRing R] (x y z : R) :
    M x y z (extend n tree₀) = M x y z (extend n tree₁) := by
  induction n with
  | zero => exact sameM _ _ _
  | succ n ih =>
    change rootTerm z (extend (n+1) tree₀) + x * _ = rootTerm z (extend (n+1) tree₁) + x * _
    simp only [rootTerm,extend_A,ih]

/-- At each order n ≥ 39 there are nonisomorphic finite rooted trees
with the same formal destruction polynomial in three independent variables. -/
theorem counterexample (n : ℕ) (hn : 39 ≤ n) :
    ∃ t u : Tree, size t = n ∧ size u = n ∧ ¬Iso t u ∧
      M (MvPolynomial.X (0 : Fin 3)) (.X 1) (.X 2) t =
      M (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℤ) (.X 1) (.X 2) u := by
  let k := n-39
  have ht : size tree₀ = 39 := rfl
  have hu : size tree₁ = 39 := rfl
  have kn : k+39 = n := Nat.sub_add_cancel hn
  refine ⟨extend k tree₀,extend k tree₁,by rw [extend_size,ht,kn],
    by rw [extend_size,hu,kn],?_,extend_M _ _ _ _⟩
  intro iso
  have e := invariant_iso iso
  rw [extend_invariant,extend_invariant] at e
  have bad : invariant tree₀ ≠ invariant tree₁ := by decide
  exact bad (Nat.eq_of_mul_eq_mul_left (by positivity) e)

end RootDestruction
