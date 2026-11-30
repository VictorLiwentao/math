module

public import SolvedProblems.DominationTransversals

@[expose] public section

namespace DominationVC
namespace Listing
variable {V : Type*} [DecidableEq V]


/-- This bounded test reads only the given edges and their listed vertices. -/
def hitTest (H : Finset (Finset V)) (A : Finset V) : Bool :=
  decide (∀ e ∈ H, ∃ x ∈ e, x ∈ A)

theorem hitTest_spec (H : Finset (Finset V)) (A : Finset V) :
    hitTest H A = true ↔ Hits H A := by
  simp only [hitTest,decide_eq_true_eq,Hits]
  grind

theorem hits_mono {H : Finset (Finset V)} {A B : Finset V} (h : A ⊆ B) (ha : Hits H A) :
    Hits H B := by
  intro e he
  obtain ⟨x,hx,hxe⟩ := ha e he
  exact ⟨x,h hx,hxe⟩

def prune (H : Finset (Finset V)) : List V → Finset V → Finset V
  | [], A => A
  | x::xs, A => prune H xs (if hitTest H (A.erase x) then A.erase x else A)

theorem prune_subset (H : Finset (Finset V)) (xs : List V) (A : Finset V) : prune H xs A ⊆ A := by
  induction xs generalizing A with
  | nil => rfl
  | cons x xs ih =>
    simp only [prune]
    split
    · exact (ih _).trans (Finset.erase_subset ..)
    · exact ih _

theorem prune_hits (H : Finset (Finset V)) (xs : List V) {A : Finset V} (h : Hits H A) :
    Hits H (prune H xs A) := by
  induction xs generalizing A with
  | nil => exact h
  | cons x xs ih =>
    simp only [prune]
    split
    · apply ih; apply (hitTest_spec ..).1; assumption
    · exact ih h

theorem prune_essential (H : Finset (Finset V)) {x : V} (xs : List V) (hx : x ∈ xs)
    (A : Finset V) (hin : x ∈ prune H xs A) : ¬ Hits H ((prune H xs A).erase x) := by
  induction xs generalizing A with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [prune] at hin ⊢
    by_cases h : x = y
    · subst y
      by_cases he : hitTest H (A.erase x) = true
      · rw [if_pos he] at hin
        exact (Finset.notMem_erase x A (prune_subset _ _ _ hin)).elim
      · rw [if_neg he]
        intro hh
        apply he
        exact (hitTest_spec ..).2 (hits_mono (Finset.erase_subset_erase _ (prune_subset ..)) hh)
    · exact ih (List.mem_cons.mp hx |>.resolve_left h) _ hin

theorem prune_minimal (H : Finset (Finset V)) (xs : List V) (full : ∀ x, x ∈ xs)
    {A : Finset V} (ha : Hits H A) : Minimal (Hits H) (prune H xs A) := by
  refine ⟨prune_hits _ _ ha,?_⟩
  intro B hB hs x hx
  by_contra hn
  apply prune_essential H xs (full x) A hx
  exact hits_mono (Finset.subset_erase.mpr ⟨hs,hn⟩) hB

/-- Every vertex in a minimal transversal has a private hyperedge. -/
theorem private_edge {H : Finset (Finset V)} {Y : Finset V} (hy : Minimal (Hits H) Y)
    {x : V} (hx : x ∈ Y) : ∃ e ∈ H, x ∈ e ∧ ∀ z ∈ e, z ∈ Y → z = x := by
  have hn : ¬ Hits H (Y.erase x) := fun hh => Finset.notMem_erase _ _ (hy.2 hh (Finset.erase_subset ..) hx)
  unfold Hits at hn
  push Not at hn
  obtain ⟨e,he,h⟩ := hn
  obtain ⟨v,hv,hve⟩ := hy.1 e he
  have uniq (w) (hw : w ∈ e) (hy : w ∈ Y) : w = x := by
    by_contra hne
    exact h w (Finset.mem_erase.mpr ⟨hne,hy⟩) hw
  exact ⟨e,he,uniq v hve hv ▸ hve,uniq⟩

end Listing
end DominationVC
