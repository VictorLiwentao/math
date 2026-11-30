module

public import SolvedProblems.DominationGreedy
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace DominationVC.Listing

variable {V : Type*} [DecidableEq V]

/-- Enumerate bounded-size supports by adjoining one label per round. -/
def supports (A : Finset V) : ℕ → Finset (Finset V)
  | 0 => {∅}
  | d+1 => supports A d ∪ A.biUnion (fun x => (supports A d).image (insert x))

theorem supports_spec {A T : Finset V} {k : ℕ} : T ∈ supports A k ↔ T ⊆ A ∧ T.card ≤ k := by
  induction k generalizing T with
  | zero => simp [supports]; rintro rfl; simp
  | succ k ih =>
    rw [supports,Finset.mem_union]
    constructor
    · rintro (h | h)
      · exact ⟨(ih.1 h).1,(ih.1 h).2.trans (Nat.le_succ _)⟩
      · obtain ⟨x,hx,W,hw,rfl⟩ := by simpa only [Finset.mem_biUnion,Finset.mem_image] using h
        obtain ⟨sub,le⟩ := ih.1 hw
        exact ⟨Finset.insert_subset hx sub,(Finset.card_insert_le ..).trans (by omega)⟩
    · rintro ⟨hs,hc⟩
      by_cases h : T.card ≤ k
      · exact .inl (ih.2 ⟨hs,h⟩)
      · obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0<T.card)
        exact .inr (Finset.mem_biUnion.mpr ⟨x,hs hx,Finset.mem_image.mpr
          ⟨T.erase x,ih.2 ⟨(Finset.erase_subset ..).trans hs,by rw [Finset.card_erase_of_mem hx]; omega⟩,
            Finset.insert_erase hx⟩⟩)

theorem supports_card (A : Finset V) (k : ℕ) : (supports A k).card ≤ (A.card+1)^k := by
  induction k with
  | zero => simp [supports]
  | succ k ih =>
    let B := supports A k
    have h : (A.biUnion fun x => B.image (insert x)).card ≤ A.card * B.card := by
      calc
        _ ≤ ∑ x ∈ A, (B.image (insert x)).card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ A, B.card := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
        _ = _ := by simp
    calc
      _ ≤ B.card + (A.biUnion fun x => B.image (insert x)).card := Finset.card_union_le ..
      _ ≤ (A.card+1) * B.card := by rw [Nat.add_mul]; simpa [Nat.add_comm] using Nat.add_le_add_left h B.card
      _ ≤ _ := by rw [pow_succ']; exact Nat.mul_le_mul_left _ ih

def consistent (H : Finset (Finset V)) (k : ℕ) (P Y : Finset V) : Bool :=
  decide (∀ s ∈ supports P k, ∃ e ∈ H, s ∩ e = s ∩ Y)

theorem consistent_spec (H : Finset (Finset V)) (k : ℕ) (P Y : Finset V) :
    consistent H k P Y = true ↔ ∀ s ⊆ P, s.card ≤ k → ∃ e ∈ H, s ∩ e = s ∩ Y := by
  simp only [consistent,decide_eq_true_eq,supports_spec,and_imp]

/-- The trie of consistent assignments on a prefix. Each step tests the two
children of each surviving assignment. No powerset of the full domain is generated. -/
def states (H : Finset (Finset V)) (k : ℕ) : List V → Finset (Finset V)
  | [] => ({∅} : Finset (Finset V)).filter (fun Y => consistent H k ∅ Y = true)
  | x::xs =>
      let B := states H k xs
      (B ∪ B.image (insert x)).filter (fun Y => consistent H k (x::xs).toFinset Y = true)

theorem states_spec (H : Finset (Finset V)) (k : ℕ) (xs : List V) (Y : Finset V) :
    Y ∈ states H k xs ↔ Y ⊆ xs.toFinset ∧ consistent H k xs.toFinset Y = true := by
  induction xs generalizing Y with
  | nil => simp [states]
  | cons x xs ih =>
    rw [states,Finset.mem_filter]
    apply and_congr_left
    intro hy
    rw [Finset.mem_union]
    constructor
    · rintro (h | h)
      · exact (ih _ |>.1 h).1.trans (by simp)
      · obtain ⟨Z,hz,rfl⟩ := Finset.mem_image.mp h
        exact Finset.insert_subset (by simp) ((ih _ |>.1 hz).1.trans (by simp))
    · intro sub
      let Z := Y ∩ xs.toFinset
      have hz : Z ∈ states H k xs := by
        apply (ih Z).2
        refine ⟨Finset.inter_subset_right,(consistent_spec ..).2 ?_⟩
        intro s hs hc
        obtain ⟨h,hh,he⟩ := (consistent_spec ..).1 hy s (hs.trans (by simp)) hc
        exact ⟨h,hh,by rw [he]; ext v; simp only [Z,Finset.mem_inter]; grind⟩
      by_cases h : x ∈ Y
      · apply Or.inr
        refine Finset.mem_image.mpr ⟨Z,hz,?_⟩
        ext v
        have hv : v ∈ Y → v = x ∨ v ∈ xs.toFinset := by simpa using sub (x:=v)
        simp only [Finset.mem_insert, Z, Finset.mem_inter]
        grind
      · apply Or.inl
        convert hz using 1
        symm
        apply Finset.inter_eq_left.mpr
        intro v hv
        have := sub hv
        simp only [List.toFinset_cons,Finset.mem_insert] at this
        exact this.resolve_left (by grind)

theorem states_card [Fintype V] (H : Finset (Finset V)) {d : ℕ} (hd : H.vcDim ≤ d)
    (xs : List V) : (states H (d+1) xs).card ≤ (Fintype.card V + 1)^d := by
  let B := states H (d+1) xs
  have sub : B.shatterer ⊆ supports Finset.univ d := by
    intro S hs
    have sh := Finset.mem_shatterer.1 hs
    apply supports_spec.2 ⟨Finset.subset_univ _,?_⟩
    by_contra! h
    obtain ⟨U,hu,hc⟩ := Finset.exists_subset_card_eq (s:=S) h
    have sh' := sh.mono_right hu
    have hU : U ⊆ xs.toFinset := by
      obtain ⟨T,ht,ht'⟩ := sh'.exists_superset
      exact ht'.trans ((states_spec ..).1 ht).1
    have : H.Shatters U := by
      intro D hd'
      obtain ⟨T,ht,hT⟩ := sh' hd'
      obtain ⟨E,he,hE⟩ := (consistent_spec ..).1 ((states_spec ..).1 ht).2 U hU hc.le
      exact ⟨E,he,hE.trans hT⟩
    have := this.card_le_vcDim
    omega
  exact B.card_le_card_shatterer.trans ((Finset.card_le_card sub).trans (by simpa using supports_card (Finset.univ : Finset V) d))

end DominationVC.Listing
