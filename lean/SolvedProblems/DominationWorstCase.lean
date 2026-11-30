module

public import SolvedProblems.DominationVC
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Order.Lattice.Nat

@[expose] public section

namespace DominationVC

/-- All VC dimensions attained by finite posets whose incomparability graph omits
some induced graph with prescribed clique side sizes. The cross edges may vary. -/
def Dimensions (a b : ℕ) : Set ℕ :=
  {d | ∃ (V : Type) (o : PartialOrder V) (f : Fintype V) (q : DecidableEq V)
      (P : Fin a → Fin b → Prop),
      ¬Nonempty (twoCliques P ↪g @incomparability V o) ∧
      d = (@closedFamily V f q (@incomparability V o)).vcDim}

noncomputable def worstDimension (a b : ℕ) : ℕ := sSup (Dimensions a b)

theorem dimension_bounds {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    IsGreatest (Dimensions a b) (worstDimension a b) ∧
    lowerSize a b ≤ worstDimension a b ∧ worstDimension a b < threshold a b := by
  classical
  obtain ⟨hex, hlow⟩ := vc_lower ha hab
  let V := Host (lowerSize a b)
  have hmem : (closedFamily (incomparability V)).vcDim ∈ Dimensions a b :=
    ⟨V, inferInstance, inferInstance, inferInstance, _, hex, rfl⟩
  have hub : ∀ d ∈ Dimensions a b, d < threshold a b := by
    rintro _ ⟨W,o,f,q,P,h,rfl⟩
    exact vc_bound P h
  have hfin : (Dimensions a b).Finite := (Finset.range (threshold a b)).finite_toSet.subset
    fun n hn => Finset.mem_range.mpr (hub n hn)
  have hg : IsGreatest (Dimensions a b) (worstDimension a b) :=
    Set.Nonempty.isGreatest_csSup ⟨_,hmem⟩ hfin
  exact ⟨hg, hlow.trans (hg.2 hmem), hub _ hg.1⟩

/-- Explicit uniform constants in the two-parameter worst-case order of
magnitude. At and beyond six units of scale the additive slack disappears.
The maximum is attained by a finite host. -/
theorem sharp_order {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    let k := a + Nat.log 2 (b+1)
    IsGreatest (Dimensions a b) (worstDimension a b) ∧
    (6 ≤ k → k ≤ 4 * worstDimension a b) ∧ worstDimension a b ≤ 16*k := by
  dsimp only
  obtain ⟨hg,lo,hi⟩ := dimension_bounds ha hab
  have hpow := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (b+1)).le
  have hpow' : b ≤ 2 ^ (Nat.log 2 (b+1)+1) := by omega
  have hclog : Nat.clog 2 (b^2) ≤ 2 * (Nat.log 2 (b+1)+1) := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2
    rw [Nat.mul_comm 2, pow_mul]
    exact Nat.pow_le_pow_left hpow' 2
  dsimp [lowerSize] at lo
  dsimp [threshold] at hi
  exact ⟨hg, by omega, by omega⟩

end DominationVC
