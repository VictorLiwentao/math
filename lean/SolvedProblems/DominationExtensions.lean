module

public import SolvedProblems.DominationPrefixes
public import Mathlib.Data.Finset.Prod

@[expose] public section

namespace DominationVC.Listing

variable {V : Type*} [DecidableEq V] [Fintype V]

abbrev Mark (V : Type*) := V × Option (Finset V)

def marks (G : Finset (Finset V)) : Finset (Mark V) :=
  Finset.univ ×ˢ insert none (G.image some)

/-- A negative marker excludes one vertex. A private-edge marker excludes all
other members of its specified hyperedge. -/
def permits (m : Mark V) (x : V) : Prop :=
  m.2.elim (decide (x ≠ m.1)) (fun e => decide (x = m.1 ∨ x ∉ e)) = true

instance permitsDecidable (m : Mark V) (x : V) : Decidable (permits m x) := by
  unfold permits
  infer_instance

def allowed (R : Finset (Mark V)) : Finset V := Finset.univ.filter fun x => ∀ m ∈ R, permits m x

/-- Pruning the marker-constrained universes finds a minimal transversal with
the same trace on every unrealizable small test set as some missing transversal.
The trie separately handles transversals with no such unrealizable test. -/
theorem extension_witness (H G : Finset (Finset V)) (xs : List V) (full : ∀ x, x ∈ xs)
    {Y S : Finset V} {k : ℕ} (hy : Minimal (Hits G) Y) (hk : S.card ≤ k)
    (bad : ¬ ∃ h ∈ H, S ∩ h = S ∩ Y) :
    ∃ R ∈ supports (marks G) k,
      Minimal (Hits G) (prune G xs (allowed R)) ∧ prune G xs (allowed R) ∉ H := by
  classical
  have priv := fun x (hx : x ∈ Y) => private_edge hy hx
  let mark (x : V) : Mark V := (x, if hx : x ∈ Y then some ((priv x hx).choose) else none)
  let R := S.image mark
  have hm (x : V) : mark x ∈ marks G := by
    apply Finset.mem_product.mpr ⟨Finset.mem_univ _,?_⟩
    by_cases hx : x ∈ Y
    · simpa [mark,hx] using (priv x hx).choose_spec.1
    · simp [mark,hx]
  have hR : R ∈ supports (marks G) k := by
    apply supports_spec.2
    exact ⟨Finset.image_subset_iff.mpr (fun x _ => hm x),Finset.card_image_le.trans hk⟩
  have sub : Y ⊆ allowed R := by
    intro z hz
    apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    intro m hmem
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hmem
    by_cases hx : x ∈ Y
    · simp only [mark,hx,dif_pos,permits,Option.elim_some,decide_eq_true_eq]
      by_cases h : z ∈ (priv x hx).choose
      · exact Or.inl ((priv x hx).choose_spec.2.2 z h hz)
      · exact Or.inr h
    · simpa [mark,hx,permits] using (show z ≠ x by grind)
  let Z := prune G xs (allowed R)
  have zmin : Minimal (Hits G) Z := prune_minimal G xs full (hits_mono sub hy.1)
  have zperm {z : V} (hz : z ∈ Z) {x : V} (hx : x ∈ S) : permits (mark x) z :=
    (Finset.mem_filter.mp (prune_subset G xs (allowed R) hz)).2 (mark x) (Finset.mem_image_of_mem mark hx)
  refine ⟨R,hR,zmin,?_⟩
  intro hZH
  apply bad ⟨Z,hZH,?_⟩
  ext z
  simp only [Finset.mem_inter]
  apply and_congr_right
  intro hz
  by_cases hzy : z ∈ Y
  · obtain ⟨w,hw,hwe⟩ := zmin.1 _ (priv z hzy).choose_spec.1
    have he := zperm hw hz
    simp only [mark,hzy,dif_pos,permits,Option.elim_some,decide_eq_true_eq] at he
    have heq := he.resolve_right (not_not_intro hwe)
    exact iff_of_true (heq ▸ hw) hzy
  · have hn : z ∉ Z := by
      intro hw
      have he := zperm hw hz
      simpa [mark,hzy,permits] using he
    exact iff_of_false hn hzy

def candidates (H G : Finset (Finset V)) (d : ℕ) (xs : List V) : Finset (Finset V) :=
  states H (d+1) xs ∪ (supports (marks G) (d+1)).image (fun R => prune G xs (allowed R))

theorem candidates_card (H G : Finset (Finset V)) {d : ℕ} (hd : H.vcDim ≤ d) (xs : List V) :
    (candidates H G d xs).card ≤ (Fintype.card V + 1)^d +
      (Fintype.card V * (G.card + 1) + 1)^(d+1) := by
  have hcard : (marks G).card ≤ Fintype.card V * (G.card+1) := by
    rw [marks,Finset.card_product,Finset.card_univ]
    apply Nat.mul_le_mul_left
    exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right Finset.card_image_le 1)
  apply (Finset.card_union_le ..).trans (Nat.add_le_add (states_card H hd xs) _)
  exact Finset.card_image_le.trans ((supports_card ..).trans (Nat.pow_le_pow_left (by omega) _))

end DominationVC.Listing
