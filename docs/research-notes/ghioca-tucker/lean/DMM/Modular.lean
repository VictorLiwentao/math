import DMM.ChartData
/-! Bézout identities in residue characteristic 101. The signed multiple
of 101 is included in the list as another generator. All computations
reduce over natural numbers before interpretation in the residue field. -/
namespace DMM.Bezout
def sumGrid (f : Pair → Grid) : List Pair → Grid
  | [] => Row.nil
  | a::t => merge (f a) (sumGrid f t)

variable {K : Type*} [Field K] (x y z : K)

lemma sumGrid_eval (l : List Pair) (zero : ∀ a ∈ l, atPoint x y z a = 0) :
    val x y z (sumGrid lhs l) = val x y z (sumGrid rhs l) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [sumGrid,sumGrid,merge_val,merge_val,pair_val x y z a (zero a (by simp)),
      ih (fun b hb => zero b (by simp [hb]))]

def Checked (n : ℕ) (l : List Pair) :=
  merge (padGrid n) (sumGrid lhs l) =
    merge (padGrid n) (merge (constGrid 1) (sumGrid rhs l))

theorem checked_impossible {n : ℕ} {l : List Pair} (cert : Checked n l)
    (zero : ∀ a ∈ l, atPoint x y z a = 0) : False := by
  have e := congrArg (val x y z) cert
  rw [merge_val,merge_val,merge_val,sumGrid_eval x y z l zero] at e
  have h := add_left_cancel e
  have v : val x y z (constGrid 1) = 0 := add_right_cancel (h.symm.trans (zero_add _).symm)
  simpa [val,Row.eval,constGrid] using v
end DMM.Bezout
