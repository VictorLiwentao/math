module

public import SolvedProblems.DisclosureSpaces

@[expose] public section
namespace LinearDisclosure
open Module
variable {K S Z : Type*} [Field K] [AddCommGroup S] [Module K S]
  [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z] [FiniteDimensional K S]

/-- The rational dual certificate for the noise subspace intersection inequalities.
Each line applies one dimension inequality to the explicit access structure. -/
theorem intersection_bound (U : V → Submodule K Z) (A : (v : V) → U v →ₗ[K] S)
    (N : ℕ) (size : ∀ v, finrank K (U v) = N)
    (recovers : ∀ u v, (u,v) ∈ qualified → Function.Surjective (delta U A u v))
    (secure : ∀ u v, (u,v) ∈ unqualified → Private U A u v) :
    9 * finrank K S ≤ 5 * finrank K Z := by
  have c0 := ((rank_single U 0 1 (by decide)).trans (size 0)).symm.le
  have c1 := ((rank_single U 2 4 (by decide)).trans (size 2)).le
  have c2 := ((rank_single U 4 16 (by decide)).trans (size 4)).le
  have c3 := ((rank_single U 5 32 (by decide)).trans (size 5)).le
  have c4 := ((rank_single U 6 64 (by decide)).trans (size 6)).symm.le
  have c5 := ((rank_single U 7 128 (by decide)).trans (size 7)).symm.le
  have c6 := super U 0 1 2 3 (by decide) (by decide) (by decide)
  have c7 := super U 0 1 64 65 (by decide) (by decide) (by decide)
  have c8 := super U 0 4 128 132 (by decide) (by decide) (by decide)
  have c9 := super U 1 3 65 67 (by decide) (by decide) (by decide)
  have c10 := super U 2 3 34 35 (by decide) (by decide) (by decide)
  have c11 := super U 3 35 67 99 (by decide) (by decide) (by decide)
  have c12 := super U 4 5 68 69 (by decide) (by decide) (by decide)
  have c13 := super U 4 6 68 70 (by decide) (by decide) (by decide)
  have c14 := super U 4 68 132 196 (by decide) (by decide) (by decide)
  have c15 := super U 5 37 69 101 (by decide) (by decide) (by decide)
  have c16 := super U 6 22 38 54 (by decide) (by decide) (by decide)
  have c17 := super U 16 17 20 21 (by decide) (by decide) (by decide)
  have c18 := super U 16 18 20 22 (by decide) (by decide) (by decide)
  have c19 := super U 20 21 22 23 (by decide) (by decide) (by decide)
  have c20 := super U 22 23 54 55 (by decide) (by decide) (by decide)
  have c21 := super U 32 34 36 38 (by decide) (by decide) (by decide)
  have c22 := super U 37 53 101 117 (by decide) (by decide) (by decide)
  have c23 := super U 53 55 117 119 (by decide) (by decide) (by decide)
  have c24 := super U 68 70 196 198 (by decide) (by decide) (by decide)
  have c25 := super U 99 107 115 123 (by decide) (by decide) (by decide)
  have c26 := rank_mono U 107 111 (by decide)
  have c27 := rank_mono U 111 127 (by decide)
  have c28 := super U 115 119 123 127 (by decide) (by decide) (by decide)
  have c29 := recovery_rank U A 0 4 17 (by decide) (recovers _ _ (by decide))
  have c30 := recovery_rank U A 1 4 18 (by decide) (recovers _ _ (by decide))
  have c31 := path_rank U A 1 6 0 5 34 99 (by decide) (by decide) (recovers _ _ (by decide)) (secure _ _ (by decide)) (secure _ _ (by decide)) (secure _ _ (by decide))
  have c32 := recovery_rank U A 2 4 20 (by decide) (recovers _ _ (by decide))
  have c33 := recovery_rank U A 2 5 36 (by decide) (recovers _ _ (by decide))
  have c34 := recovery_rank U A 2 6 68 (by decide) (recovers _ _ (by decide))
  have c35 := path_rank U A 2 7 1 6 68 198 (by decide) (by decide) (recovers _ _ (by decide)) (secure _ _ (by decide)) (secure _ _ (by decide)) (secure _ _ (by decide))
  have bound := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 c0) (Nat.mul_le_mul_left 2 c1)) (Nat.add_le_add (Nat.mul_le_mul_left 2 c2) c3)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 c4) c5) (Nat.add_le_add (Nat.mul_le_mul_left 2 c6) (Nat.mul_le_mul_left 2 c7)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add c8 (Nat.mul_le_mul_left 2 c9)) (Nat.add_le_add (Nat.mul_le_mul_left 2 c10) (Nat.mul_le_mul_left 2 c11))) (Nat.add_le_add (Nat.add_le_add c12 c13) (Nat.add_le_add c14 c15)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add c16 c17) (Nat.add_le_add c18 c19)) (Nat.add_le_add (Nat.add_le_add c20 c21) (Nat.add_le_add c22 c23))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add c24 c25) (Nat.add_le_add c26 c27)) (Nat.add_le_add (Nat.add_le_add c28 c29) (Nat.add_le_add c30 (Nat.mul_le_mul_left 3 c31)))))) (Nat.add_le_add (Nat.add_le_add c32 c33) (Nat.add_le_add c34 c35)))
  rw [rank_zero] at bound
  clear c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 c30 c31 c32 c33 c34 c35
  omega

end LinearDisclosure
