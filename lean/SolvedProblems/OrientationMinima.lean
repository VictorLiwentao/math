module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace OrientationDeck

open Finset MvPolynomial

/-- A proper orientation receives one factor of t for every directed arc
whose colours increase. Its highest possible ascent coefficient enumerates
precisely the colourings increasing on every arc. -/
def Increasing {V : Type*} (D : V → V → Prop) {m : ℕ} (a : V → Fin m) :=
  ∀ v w, D v w → a v < a w

noncomputable def multiplicities {V : Type*} [Fintype V] {m : ℕ} (a : V → Fin m) : Fin m →₀ ℕ :=
  ∑ v, Finsupp.single (a v) 1

noncomputable def top {V : Type*} [Fintype V] (D : V → V → Prop) (m : ℕ) :
    MvPolynomial (Fin m) ℕ := by
  classical
  exact ∑ a : V → Fin m, if Increasing D a then monomial (multiplicities a) 1 else 0

theorem monomial_occurs {V : Type*} [Fintype V] {D : V → V → Prop} {m} {p : Fin m →₀ ℕ} :
    (top D m).coeff p ≠ 0 ↔ ∃ a : V → Fin m, Increasing D a ∧ multiplicities a = p := by
  classical
  simp only [top,coeff_sum,ne_eq,Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Nat.zero_le _),
    Finset.mem_univ,true_implies,not_forall]
  apply exists_congr
  intro a
  by_cases h : Increasing D a <;> simp [h,coeff_monomial]

def Source {V : Type*} (D : V → V → Prop) (x : V) := ∀ y, ¬ D y x

theorem zero_count {V : Type*} [Fintype V] {m : ℕ} (a : V → Fin (m+1)) :
    multiplicities a 0 = (univ.filter fun x => a x = 0).card := by
  classical
  simp only [multiplicities,Finsupp.finsetSum_apply,Finsupp.single_apply,Finset.card_filter]

/-- Degree in the smallest colour detects the number of sources, using
every coefficient of every finite alphabet and an actual topological rank. -/
theorem degree_test {V : Type*} [Fintype V] (D : V → V → Prop)
    (rank : V → ℕ) (strict : ∀ x y, D x y → rank x < rank y) :
    (∀ m (p : Fin (m+1) →₀ ℕ), (top D (m+1)).coeff p ≠ 0 → p 0 ≤ 1) ↔
    ∀ x y, Source D x → Source D y → x = y := by
  classical
  constructor
  · intro test x y hx hy
    let M := univ.sup rank + 1
    let a (v : V) : Fin (M+1) :=
      if Source D v then 0 else ⟨rank v + 1, by
        have h := Finset.le_sup (f := rank) (Finset.mem_univ v)
        dsimp [M]; omega⟩
    have inc : Increasing D a := by
      intro v w edge
      have ns : ¬Source D w := fun h => h v edge
      by_cases hv : Source D v
      · simp [a,hv,ns]; exact Nat.zero_lt_succ _
      · simpa [a,hv,ns] using strict _ _ edge
    have bound := test M _ (monomial_occurs.mpr ⟨a,inc,rfl⟩)
    rw [zero_count,Finset.card_le_one] at bound
    exact bound x (by simp [a,hx]) y (by simp [a,hy])
  · intro uniq m p present
    obtain ⟨a,inc,rfl⟩ := monomial_occurs.mp present
    rw [zero_count,Finset.card_le_one]
    intro x hx y hy
    have zeroSource (v : V) (v0 : a v = 0) : Source D v := by
      intro u hu
      have smaller := inc u v hu
      rw [v0] at smaller
      exact (Fin.not_lt_zero _) smaller
    exact uniq _ _ (zeroSource _ (mem_filter.mp hx).2) (zeroSource _ (mem_filter.mp hy).2)

end OrientationDeck
