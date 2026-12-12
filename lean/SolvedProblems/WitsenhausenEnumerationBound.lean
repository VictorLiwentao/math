module
public import SolvedProblems.WitsenhausenSolve
public import SolvedProblems.WitsenhausenBits

/-! Bound the number of candidates built by the algorithm before any validity filtering, counting duplicates. -/
@[expose] public section
namespace Witsenhausen.Score.Exact
open Polynomial
open Grid

theorem flat_bound {α β : Type*} {a b : ℕ} {xs : List α} {f : α → List β}
    (hx : xs.length ≤ a) (hf : ∀ x ∈ xs, (f x).length ≤ b) :
    (xs.flatMap f).length ≤ a*b := by
  rw [List.length_flatMap]
  apply le_trans (List.sum_le_length_nsmul _ b ?_)
  · rw [List.length_map,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hx
  intro z hz
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  exact hf x hx

theorem grid_count (B n : ℕ) (u : ℚ) : (gridQ B n u).length ≤ 2^bits B n := by
  apply (List.length_filter_le _ _).trans
  rw [List.length_map,List.length_range]

theorem vector_count (B n k : ℕ) : (vectors B n k).length ≤ 2^(bits B n*k) := by
  induction k with
  | zero => simp [vectors]
  | succ k ih =>
    rw [vectors,Nat.mul_succ,pow_add,mul_comm]
    apply flat_bound (grid_count B n (capQ B n))
    intro z _
    rwa [List.length_map]

def alphabet (B n : ℕ) := 2^(3+M B n+bits B n)

theorem alphabet_pos (B n : ℕ) : 0 < alphabet B n := by unfold alphabet; positivity

theorem alphabet_large (B n : ℕ) :
    (M B n+1) * (2^bits B n + 1) ≤ alphabet B n := by
  have hm : M B n + 1 ≤ 2^M B n := Nat.lt_two_pow_self
  have hb : 0 < 2^bits B n := by positivity
  rw [alphabet,pow_add,pow_add]
  nlinarith [Nat.mul_le_mul_right (2^bits B n) hm]

theorem alphabet_count (B n : ℕ) : M B n + 1 ≤ alphabet B n :=
  (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (alphabet_large B n)

theorem trees_count (B n : ℕ) (P : Uni) (f k i : ℕ) (x y : ℚ) (hk : k ≤ M B n) :
    (trees B n P f k i x y).length ≤ alphabet B n ^ (2*k-1) := by
  induction f generalizing k i x y with
  | zero => simp [trees]
  | succ f ih =>
    rw [trees]
    split
    next e =>
      subst k
      split
      next =>
        simp only [List.length_map,choicesQ,List.length_cons,show 2*1-1 = 1 by decide,pow_one]
        exact (Nat.succ_le_succ (grid_count B n _)).trans
          ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (alphabet_large B n))
      simp
    next he =>
      by_cases hz : k = 0
      · simp [hz]
      have hp : 2 ≤ k := by omega
      have h₁ : ((List.range k).filter (fun j => decide (0 < j))).length ≤ M B n+1 :=
        (List.length_filter_le _ _).trans (by rw [List.length_range]; omega)
      have h₂ : (splitsQ B n x y).length ≤ 2^bits B n + 1 :=
        (List.length_filter_le _ _).trans ((grid_count B n 1).trans (Nat.le_succ _))
      apply le_trans (b := (M B n+1)*((2^bits B n+1)*alphabet B n^(2*k-2)))
      · apply flat_bound h₁
        intro j hj
        have hj₁ := of_decide_eq_true (List.mem_filter.mp hj).2
        have hj₂ := List.mem_range.mp (List.mem_filter.mp hj).1
        apply flat_bound h₂
        intro z _
        rw [show 2*k-2 = (2*j-1) + (2*(k-j)-1) by omega,pow_add]
        apply flat_bound (ih j i x z (by omega))
        intro a _
        rw [List.length_map]
        exact ih _ _ _ _ (by omega)
      rw [←mul_assoc,show 2*k-1 = 2*k-2+1 by omega,pow_succ']
      exact Nat.mul_le_mul_right _ (alphabet_large B n)

def unfiltered (B n : ℕ) : List Pieces :=
  (vectors B n (D B n + 1)).flatMap fun P =>
    (List.range (M B n + 1)).flatMap fun k => trees B n P k k 0 (-1) 1

theorem unfiltered_count (B n : ℕ) : (unfiltered B n).length ≤ 2^storage B n := by
  rw [storage,pow_add,pow_mul (2:ℕ) (3+M B n+bits B n)]
  apply flat_bound (vector_count B n (D B n+1))
  intro P _
  by_cases hm : M B n = 0
  · simp [hm,List.range_succ,trees]
  change _ ≤ alphabet B n ^ (2*M B n)
  rw [show 2*M B n = (2*M B n-1)+1 by omega,pow_succ']
  apply flat_bound (a := alphabet B n) (by rw [List.length_range]; exact alphabet_count B n)
  intro k hk
  have h := Nat.le_of_lt_succ (List.mem_range.mp hk)
  exact (trees_count B n P k k 0 _ _ h).trans (Nat.pow_le_pow_right (alphabet_pos B n) (by omega))

theorem enumeration_precision (B : ℕ) {p : ℕ} (hp : 0 < p) :
    let n := levelQ p
    (retained B n).length ≤ (unfiltered B n).length ∧
      (unfiltered B n).length ≤ 2^(bitConstant B*p^2) := by
  intro n
  exact ⟨List.length_filter_le _ _,(unfiltered_count B n).trans
    (Nat.pow_le_pow_right (by decide) (storage_precision (levelQ_lower hp)))⟩

end Witsenhausen.Score.Exact
