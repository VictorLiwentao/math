module

public import SolvedProblems.CompositionWindows
public import SolvedProblems.CompositionSwitch

@[expose] public section

namespace CompositionCuts

open Finset

def cutsOf (w : List Bool) := (range (weight w)).filter fun i => i ≠ 0 ∧ bit w i = true

def slices (n : ℕ) (cuts : Finset ℕ) (k : ℕ) : Multiset ℕ :=
  (range (n-k)).val.map (fun a => ones cuts a k)

theorem slices_count (n : ℕ) (cuts : Finset ℕ) (k b : ℕ) :
    (slices n cuts k).count b = spectrum n cuts k b := by
  have h : ((range (n-k)).filter (fun a => ones cuts a k = b)) =
      (range n).filter (fun a => a+k < n ∧ ones cuts a k = b) := by
    ext a; simp only [mem_filter,mem_range]; omega
  rw [slices,Multiset.count_map]
  change ((range (n-k)).filter (fun a => b = ones cuts a k)).card = _
  simpa [eq_comm, spectrum] using congrArg Finset.card h

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem slice_certificate : ∀ k : Fin 24,
    slices 24 (cutsOf firstWord) k.val = slices 24 (cutsOf secondWord) k.val := by decide

theorem equal_zeta : zeta (weight firstWord) (cutsOf firstWord) =
    zeta (weight secondWord) (cutsOf secondWord) := by
  change zeta 24 _ = zeta 24 _
  rw [characterization]
  intro k b
  rw [← slices_count,← slices_count]
  by_cases small : k < 24
  · exact congrArg (Multiset.count b) (slice_certificate ⟨k,small⟩)
  · simp [slices,Nat.sub_eq_zero_of_le (Nat.le_of_not_gt small)]

/-- Both compositions of 24 have the same invariant and switching does not
relate them. Irreducibility of the first word and its reversal, including all
possible product sizes, is checked separately from the invariant calculation. -/
theorem switching_counterexample :
    zeta (weight firstWord) (cutsOf firstWord) = zeta (weight secondWord) (cutsOf secondWord) ∧
    ¬Switch firstWord secondWord := ⟨equal_zeta,nonswitching⟩

end CompositionCuts
