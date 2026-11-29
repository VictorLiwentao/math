module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.List.Perm.Basic

@[expose] public section

namespace CoincidentPowerSums

/-- A monomial coordinate is indexed by the positive exponents on the
occupied variables, in increasing order of variable index. -/
abbrev Coefficients := List ℕ → ℚ

def monomial (parts : List ℕ) (index : List ℕ) : ℚ :=
  if parts = index then 1 else 0

/-- The unnormalized type I power sum for two parts: on merging them,
the block denominator is the product of the two prefix sums. -/
def psi (a b : ℕ) (index : List ℕ) : ℚ :=
  monomial [a,b] index / (a*b : ℚ) + monomial [a+b] index / (a*(a+b) : ℚ)

/-- The unnormalized type II power sum for two parts: the merged
block denominator is the factorial of its length times its parts. -/
def phi (a b : ℕ) (index : List ℕ) : ℚ :=
  monomial [a,b] index / (a*b : ℚ) + monomial [a+b] index / (2*a*b : ℚ)

def symmetric (f : Coefficients) : Prop :=
  ∀ p q, p.Perm q → f p = f q

/-- For total degree k+5 use first parts 1 and 2. -/
def combination (basis : ℕ → ℕ → Coefficients) (k : ℕ) (index : List ℕ) : ℚ :=
  ((k:ℚ)+1)*(k+4) * basis 1 (k+4) index -
    2*((k:ℚ)+3)^2 * basis 2 (k+3) index

theorem equal_coordinates (k : ℕ) : combination psi k = combination phi k := by
  funext i
  have he : 2+(k+3) = 1+(k+4) := by omega
  simp only [combination, psi, phi, he, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  field_simp <;> ring

theorem not_symmetric (k : ℕ) : ¬ symmetric (combination psi k) := by
  intro h
  have perm : [1,k+4].Perm [k+4,1] := List.Perm.swap _ _ _
  have contra := h _ _ perm
  simp [combination, psi, monomial] at contra
  rcases contra with h | h <;> have := Nat.cast_nonneg (α := ℚ) k <;> linarith

theorem counterexample_every_degree (n : ℕ) (hn : 5 ≤ n) :
    ∃ k, n = k+5 ∧ combination psi k = combination phi k ∧ ¬ symmetric (combination psi k) :=
  ⟨n-5, by omega, equal_coordinates _, not_symmetric _⟩

end CoincidentPowerSums
