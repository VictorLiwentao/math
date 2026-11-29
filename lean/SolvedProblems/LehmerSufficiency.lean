module

public import SolvedProblems.LehmerMonotone

@[expose] public section
namespace Lehmer
open Finset

theorem singleton (p : Code 1) (m : ℕ) : homomesic (k := 1) p m := by
  intro n a b
  have eq (w v : Code n) (J : Fin 1→Fin n) : occurrence p m w J ↔ occurrence p m v J := by
    have h (z : Code n) (i j : Fin 1) :
        decode p i < decode p j ↔ decode z (J i) < decode z (J j) := by
      obtain rfl : i=j := Subsingleton.elim _ _
      simp
    simp [occurrence,h]
  apply sum_congr rfl; intro t _
  unfold occurrences
  congr 1; ext J
  simpa only [mem_filter,mem_univ,true_and] using eq (rotate t a) (rotate t b) J

theorem positive_pair (p : Code 2) {m : ℕ} (h : m∈([0,1,2,3,6,7]:List ℕ)) : homomesic (k := 2) p m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact classical_pairs p
  · exact anchored_pairs p
  all_goals apply bonded_pairs p <;> decide

theorem positive_triple (p : Code 3) {m : ℕ}
    (h : m∈([2,3,14,15]:List ℕ) ∨
       (m∈([6,7]:List ℕ) ∧ (p=(0,0,0,()) ∨ p=(2,1,0,())))) : homomesic (k := 3) p m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|⟨hm,hp⟩
  · rcases h with rfl|rfl|rfl|rfl <;> apply first_pair_triples p <;> decide
  · rcases hp with rfl|rfl
    · rcases hm with rfl|rfl <;> apply monotone_triples true <;> decide
    · rcases hm with rfl|rfl <;> apply monotone_triples false <;> decide

end Lehmer
