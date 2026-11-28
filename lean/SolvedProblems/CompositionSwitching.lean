module

public import SolvedProblems.CompositionExample
public import SolvedProblems.CompositionCoarsenings

@[expose] public section

namespace CompositionCuts

/-- The longest full cut word of a nonempty composition is itself a
substring once. Thus positive-length substrings already determine its weight. -/
theorem weight_from_spectra {n m : ℕ} (hn : 0<n) (hm : 0<m) (A B : Finset ℕ)
    (eq : ∀ k, 0<k → ∀ b, spectrum n A k b = spectrum m B k b) : n=m := by
  have le {n m : ℕ} (hm : 0<m) (A B : Finset ℕ)
      (same : ∀ k, 0<k → ∀ b, spectrum n A k b = spectrum m B k b) : n ≤ m := by
    by_contra h
    let k := n-1
    have pos : 0<k := by dsimp [k]; omega
    have hits : 0 < spectrum n A k (ones A 0 k) := by
      apply Finset.card_pos.mpr
      exact ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by dsimp [k]; omega,rfl⟩⟩
    have zero : spectrum m B k (ones A 0 k) = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      have small := (Finset.mem_filter.mp ha).2.1
      dsimp [k] at small
      omega
    rw [same k pos _,zero] at hits
    omega
  exact le_antisymm (le hm A B eq) (le hn B A (fun k hk b => (eq k hk b).symm))

theorem exact_histogram {n m : ℕ} (hn : 0<n) (hm : 0<m) (A B : Finset ℕ) :
    (∀ k, coarsening n A k = coarsening m B k) ↔
      ∀ k, 0<k → ∀ b, spectrum n A k b = spectrum m B k b := by
  rw [coarsening_characterization]
  constructor
  · exact fun h k _ b => h k b
  · intro h
    obtain rfl := weight_from_spectra hn hm A B h
    intro k b
    cases k with
    | zero => simp [spectrum,ones]
    | succ k => exact h _ (Nat.succ_pos _) _

/-- The concrete counterexample, using the full coarsening sum rather than
its interval marginal. -/
theorem original_question :
    (∀ k, coarsening 24 (cutsOf firstWord) k = coarsening 24 (cutsOf secondWord) k) ∧
      ¬ Switch firstWord secondWord := by
  refine ⟨fun k => ?_,nonswitching⟩
  rw [coarsening_eq_zeta,coarsening_eq_zeta]
  exact congrFun equal_zeta k

end CompositionCuts
