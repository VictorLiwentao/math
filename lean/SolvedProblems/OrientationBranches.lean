module

public import SolvedProblems.OrientationPositions
public import Mathlib.Logic.Relation

@[expose] public section

namespace OrientationDeck

abbrev Reach {V : Type*} (D : V → V → Prop) := Relation.ReflTransGen D

def LeftUnique {V : Type*} (D : V → V → Prop) :=
  ∀ ⦃u v w⦄, D u w → D v w → u = v

theorem reach_rank {V : Type*} {D : V → V → Prop} {h : V → ℕ}
    (rise : ∀ x y, D x y → h x < h y) {a b : V} (p : Reach D a b) : h a ≤ h b := by
  induction p with
  | refl => exact le_rfl
  | tail _ e ih => exact ih.trans (rise _ _ e).le

theorem first_unique {V : Type*} {D : V → V → Prop} (h : V → ℕ)
    (rise : ∀ x y, D x y → h x < h y) (unique : LeftUnique D) {u v a b : V}
    (ua : D u a) (ub : D u b) (av : Reach D a v) (bv : Reach D b v) : a = b := by
  induction av with
  | refl =>
    rcases bv.cases_tail with e | ⟨t,bt,ta⟩
    · exact e
    · have eq := unique ta ua
      subst t
      exact False.elim ((rise _ _ ub).not_ge (reach_rank rise bt))
  | @tail s t path last ih =>
    rcases bv.cases_tail with e | ⟨w,bw,wt⟩
    · subst t
      have eq := unique last ub
      subst s
      exact False.elim ((rise _ _ ua).not_ge (reach_rank rise path))
    · have eq := unique last wt
      subst w
      exact ih bw

/-- A source is reached backwards after finitely many strict decreases. -/
theorem reachable_source {V : Type*} {D : V → V → Prop} (h : V → ℕ)
    (rise : ∀ x y, D x y → h x < h y) (v : V) : ∃ u, Source D u ∧ Reach D u v := by
  by_cases source : Source D v
  · exact ⟨v,source,.refl⟩
  · obtain ⟨w,e⟩ := Classical.not_forall.mp source
    have wv := Classical.not_not.mp e
    obtain ⟨u,hu,uw⟩ := reachable_source h rise w
    exact ⟨u,hu,uw.tail wv⟩
termination_by h v
decreasing_by exact rise _ _ wv

end OrientationDeck
