module

public import SolvedProblems.TwistedGrahamLargePrime
public import SolvedProblems.TwistedGrahamSmallPrime

@[expose] public section
namespace TwistedGraham

/-- The progression given by polygon size and odd prime in the classification. -/
def progression (p m : ℕ) : ℕ :=
  if p=3 ∧ m%9=4 then 9
  else if p=3 ∧ (m%9=1 ∨ m%9=7) then 3
  else if p=5 ∧ m%5=2 then 5
  else if p=7 ∧ m%7=4 then 7
  else 1

theorem table_three (m : ℕ) (hm : 3≤m) : progression 3 m=modulus (m-2) := by
  simp [progression,modulus]
  split_ifs <;> omega

theorem table_five (m : ℕ) (hm : 3≤m) : progression 5 m=Uniform.dFive (m-2) := by
  simp [progression,Uniform.dFive]
  split_ifs <;> omega

theorem table_seven (m : ℕ) (hm : 3≤m) : progression 7 m=Uniform.dSeven (m-2) := by
  simp [progression,Uniform.dSeven]
  split_ifs <;> omega

theorem table_other {p : ℕ} (h : 7<p) (m : ℕ) : progression p m=1 := by
  simp [progression,show p ≠ 3 by omega,show p ≠ 5 by omega,show p ≠ 7 by omega]

theorem prime_cases {p : ℕ} [Fact p.Prime] (hp : Odd p) : p=3 ∨ p=5 ∨ p=7 ∨ 7<p := by
  have pr := Fact.out (p:=p.Prime)
  have lo := pr.two_le
  obtain ⟨k,hk⟩ := hp
  omega

/-- Necessity of the progressions, with no lower bound on the target weight. -/
theorem all_necessary (p m n : ℕ) [Fact p.Prime] (hp : Odd p) (hm : 3≤m)
    (h : Represents p (m-2) n) : n ≡ 1 [MOD progression p m] := by
  rcases prime_cases hp with rfl|rfl|rfl|big
  · rw [table_three m hm]; exact necessary _ _ h
  · rw [table_five m hm]; exact Uniform.necessary_five _ h
  · rw [table_seven m hm]; exact Uniform.necessary_seven _ h
  · rw [table_other big]; exact Nat.modEq_one

/-- The full effective classification, for all odd primes and polygon sizes. -/
theorem effective_classification (p m n : ℕ) [Fact p.Prime] (hp : Odd p) (hm : 3≤m)
    (hn : 1+16*m^2*p^5 ≤ n) : Represents p (m-2) n ↔ n ≡ 1 [MOD progression p m] := by
  refine ⟨all_necessary p m n hp hm,?_⟩
  have bound : 1+16*(m-2+2)^2*p^5 ≤ n := by rwa [show m-2+2=m by omega]
  rcases prime_cases hp with rfl|rfl|rfl|big
  · rw [table_three m hm]; exact sufficient _ _ bound
  · rw [table_five m hm]; exact Uniform.sufficient_five _ _ bound
  · rw [table_seven m hm]; exact Uniform.sufficient_seven _ _ bound
  · intro _; exact Uniform.unrestricted_large p _ big _ bound

end TwistedGraham
