module

public import SolvedProblems.MultiweightedOrder
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Field.Rat

@[expose] public section
namespace Multiweighted
open Finset IncidenceAlgebra
noncomputable section
open scoped Classical

/-- Whitney sum at block-count k in the actual weighted partition poset. -/
def whitney (n k r : ℕ) : ℚ := ∑ p : Part n k r, mu ℚ (⊥ : Weighted n r) p.asWeighted

theorem mobius_below {n r} (q : Weighted n r) :
    (∑ p : Weighted n r, if p≤q then mu ℚ (⊥ : Weighted n r) p else 0) =
      if (⊥ : Weighted n r)=q then 1 else 0 := by
  classical
  rw [←sum_filter]
  have e : univ.filter (·≤q)=Icc (⊥ : Weighted n r) q := by ext; simp
  rw [e]; exact sum_Icc_mu_right _ _

instance {n r} : Unique (Part n n r) where
  default := Part.one n r
  uniq p := p.unique_top_level

theorem bottom_at_level (n k r : ℕ) :
    (∑ q : Part n k r, if (⊥ : Weighted n r)=q.asWeighted then (1:ℚ) else 0) =
      if n=k then 1 else 0 := by
  classical
  by_cases nk : n=k
  · subst k; rw [if_pos rfl,Fintype.sum_unique]
    exact if_pos (show (⊥ : Weighted n r)=(default : Part n n r).asWeighted by
      rw [Part.unique_top_level default]; rfl)
  · rw [if_neg nk]
    apply sum_eq_zero; intro q _
    rw [if_neg]
    exact fun e => nk (congrArg (fun z : Weighted n r => z.1.val) e)

theorem whitney_inverse (n k r : ℕ) :
    (∑ j : Fin (n+1),whitney n j r * Fintype.card (Part j k r)) =
      if n=k then 1 else 0 := by
  classical
  rw [←bottom_at_level n k r]
  simp_rw [←mobius_below]
  rw [sum_comm,Fintype.sum_sigma]
  apply sum_congr rfl
  intro j _
  unfold whitney
  rw [sum_mul]
  apply sum_congr rfl
  intro p _
  have e := congrArg (Nat.cast : ℕ→ℚ) (coarsening_count (k:=k) p)
  calc
    _ = ∑ q ∈ univ.filter (fun q : Part n k r => p.asWeighted≤q.asWeighted),
        mu ℚ (⊥ : Weighted n r) p.asWeighted := by rw [←e]; simp [mul_comm]
    _ = _ := by rw [sum_filter]; rfl

end
end Multiweighted
