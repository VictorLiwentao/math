module

public import SolvedProblems.AffineCompactShell
public import Mathlib.Order.Extension.Linear

public section
namespace AffineCompact

/-- Every integral family on the one-point deletions of a finite poset which
agrees after deleting a second point is the family of marginals of an integral
weight on the full linear extensions. The background partial order is unrestricted. -/
theorem integral_marginal_lift {A : Type u} [orig : PartialOrder A] [eqA : DecidableEq A] (S : Finset A)
    (m : ∀ i : {x // x ∈ S}, Word ((· < ·) : A → A → Prop) (S.erase i.val) → ℤ)
    (compatible : (wordDeletions ((· < ·) : A → A → Prop) S).Compatible m) :
    ∃ c : Word ((· < ·) : A → A → Prop) S → ℤ, ∀ (i : {x // x ∈ S}) w,
      marginal (fun t => t.drop i.val) c w = m i w := by
  classical
  let P : A → A → Prop := (· < ·)
  obtain ⟨r, hr, hle⟩ := extend_partialOrder ((· ≤ ·) : A → A → Prop)
  let lo : LinearOrder A := {
    le := r, lt := fun x y => r x y ∧ ¬ r y x, le_refl := hr.refl, le_trans := hr.trans, le_antisymm := hr.antisymm,
    le_total := hr.total, toDecidableLE := Classical.decRel r, toDecidableEq := eqA }
  have lext {a b : A} (h : P a b) : @LT.lt A lo.toLT a b :=
    @lt_of_le_of_ne A lo.toPartialOrder a b (hle a b h.le) h.ne
  obtain ⟨l,cover,hs⟩ := @linear_extension_shell A lo P (fun {_ _} => lext) S
  let D := wordDeletions P S
  have shell : D.Shelled l := hs
  apply D.lift_shell l shell m compatible
  intro i w _
  obtain ⟨v,hv⟩ := Word.extend_drop (P := P) lt_trans lt_irrefl i.property w
  exact ⟨v,cover v,Word.ext hv⟩

theorem lift_relation {A : Type u} [DecidableEq A] {P : A → A → Prop}
    (tr : ∀ {a b c}, P a b → P b c → P a c) (ir : ∀ a, ¬ P a a)
    (S : Finset A) (m : ∀ i : {x // x ∈ S}, Word P (S.erase i.val) → ℤ)
    (hc : (wordDeletions P S).Compatible m) :
    ∃ c : Word P S → ℤ, ∀ (i : {x // x ∈ S}) w, marginal (fun t => t.drop i.val) c w = m i w := by
  let order : PartialOrder A := {
    le := fun x y => x = y ∨ P x y
    lt := P
    le_refl := fun _ => Or.inl rfl
    le_trans := by rintro x y z (rfl | xy) (rfl | yz) <;> first | exact Or.inl rfl | exact Or.inr xy | exact Or.inr yz | exact Or.inr (tr xy yz)
    le_antisymm := by rintro x y (rfl | xy) (yx | yx) <;> first | rfl | exact yx.symm | exact (ir x (tr xy yx)).elim
    lt_iff_le_not_ge := by
      intro x y
      constructor
      · intro h
        exact ⟨Or.inr h, fun | .inl eq => ir _ (eq ▸ h) | .inr rev => ir _ (tr h rev)⟩
      · rintro ⟨rfl | h,hn⟩
        · exact (hn (Or.inl rfl)).elim
        · exact h }
  exact @integral_marginal_lift A order _ S m hc

end AffineCompact
