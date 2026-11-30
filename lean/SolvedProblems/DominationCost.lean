module

public import SolvedProblems.DominationListing

@[expose] public section

namespace DominationVC.Listing

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- At each level of the trie, one consistency test is made for every
distinct extension and non-extension of a surviving assignment. -/
def traceTests (H : Finset (Finset V)) (k : ℕ) (xs : List V) : ℕ :=
  xs.rec 1 fun x ys previous =>
    let B := states H k ys
    previous + (B ∪ B.image (insert x)).card

theorem traceTests_le (H : Finset (Finset V)) {d : ℕ} (hd : H.vcDim ≤ d) (xs : List V) :
    traceTests H (d+1) xs ≤ 1 + xs.length * (2 * (Fintype.card V + 1)^d) := by
  induction xs with
  | nil => simp [traceTests]
  | cons x xs ih =>
    let B := states H (d+1) xs
    have hb : B.card ≤ (Fintype.card V+1)^d := states_card H hd xs
    have hu : (B ∪ B.image (insert x)).card ≤ (Fintype.card V+1)^d + (Fintype.card V+1)^d :=
      (Finset.card_union_le ..).trans (Nat.add_le_add hb (Finset.card_image_le.trans hb))
    change traceTests H (d+1) xs + (B ∪ B.image (insert x)).card ≤ _
    rw [List.length_cons,Nat.succ_mul]
    omega

theorem marks_card (G : Finset (Finset V)) :
    (marks G).card ≤ Fintype.card V * (G.card+1) := by
  rw [marks,Finset.card_product,Finset.card_univ]
  exact Nat.mul_le_mul_left _ ((Finset.card_insert_le ..).trans (Nat.add_le_add_right Finset.card_image_le 1))

/-- Conservative count of trace/edge comparisons and hypergraph hit tests.
A trie visit checks small subsets against the input edges. Each marker set
invokes one greedy pass and each final candidate invokes two hit tests and
at most one further greedy pass. A greedy pass makes one hit test per vertex.
Each test compares listed finite subsets of the graph's vertices. -/
def comparisonBudget (H G : Finset (Finset V)) (d : ℕ) (xs : List V) : ℕ :=
  traceTests H (d+1) xs * (supports (Finset.univ : Finset V) (d+1)).card * (H.card+1) +
  (supports (marks G) (d+1)).card * xs.length + (candidates H G d xs).card * (xs.length+2)

/-- An explicit polynomial in input and previous output sizes for the
enumerator's family comparisons. All exponents depend only on VC dimension. -/
theorem incremental_work (H G : Finset (Finset V)) {d : ℕ} (hd : H.vcDim ≤ d) (xs : List V) :
    let n := Fintype.card V
    let L := xs.length
    let B := (n+1)^d
    let Q := (n*(G.card+1)+1)^(d+1)
    comparisonBudget H G d xs ≤
      (1+L*(2*B))*(n+1)^(d+1)*(H.card+1) + Q*L + (B+Q)*(L+2) := by
  dsimp only
  unfold comparisonBudget
  have h1 := traceTests_le H hd xs
  have h2 := supports_card (Finset.univ : Finset V) (d+1)
  rw [Finset.card_univ] at h2
  have h3 := (supports_card (marks G) (d+1)).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right (marks_card G) 1) (d+1))
  have h4 := candidates_card H G hd xs
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2))
    (Nat.mul_le_mul_right _ h3)) (Nat.mul_le_mul_right _ h4)

end DominationVC.Listing
