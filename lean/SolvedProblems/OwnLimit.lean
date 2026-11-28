module

public import SolvedProblems.OwnLimitAvoid
public import SolvedProblems.OwnLimitLayers

@[expose] public section

namespace OwnLimit
open Set

def IsIndexIdeal (I : Set Point) : Prop :=
  (∀ a : Point, a.Finite → a ∈ I) ∧ (∀ a ∈ I, ∀ b ⊆ a, b ∈ I) ∧
  (∀ a ∈ I, ∀ b ∈ I, a ∪ b ∈ I) ∧ univ ∉ I

/-- Here x is simultaneously an index set and a point of Cantor space. -/
def limits (s : ℕ → Point) (I : Set Point) : Set Point :=
  {x | ∃ B : Point, B ∉ I ∧ Converges s B x}

theorem fixed_ideal {s : ℕ → Point} (dense : DenseSequence s) :
    ∃ I : Set Point, IsIndexIdeal I ∧ I = limits s I := by
  classical
  let J (x : Point) := (cluster s x).Finite
  let next (x : Point) : Set Point := if J x then cluster s x else ∅
  have small (x : Point) : (next x).Countable := by
    by_cases h : J x
    · simpa [next,h] using h.countable
    · simp [next,h]
  let β := birth next
  let layer (x : Point) := {a : Point | β a = β x ∧ J a}
  have ct (x : Point) : (layer x).Countable :=
    (layer_countable small x).mono (fun _ h => h.1)
  choose W conv avoid using fun x => avoid_family dense (layer x) (ct x) (fun _ h => h.2) x
  let r (z x : Point) := β z < β x
  have wf : WellFounded r := InvImage.wf β wellFounded_lt
  let criteria (x : Point) (prior : ∀ z, r z x → Prop) := J x ∧
    ∀ z (h : r z x), prior z h → (x ∩ W z).Finite
  let T := wf.fix criteria
  have law (x) : T x ↔ J x ∧ ∀ z, β z < β x → T z → (x ∩ W z).Finite := by
    rw [show T x = criteria x (fun z _ => T z) from wf.fix_eq criteria x]
  let I : Set Point := {a | J a ∧ ∀ z, T z → (a ∩ W z).Finite}
  have eq (x) : T x ↔ x ∈ I := by
    constructor
    · intro hx
      obtain ⟨jx,prior⟩ := (law x).mp hx
      refine ⟨jx,fun z hz => ?_⟩
      rcases lt_trichotomy (β z) (β x) with lt | same | gt
      · exact prior z lt hz
      · simpa [inter_comm] using avoid z x ⟨same.symm,jx⟩
      · by_contra large
        have acc := common_cluster s large (conv z)
        have rel : z ∈ next x := by simpa [next,jx] using acc
        exact gt.not_ge (birth_step next rel)
    · rintro ⟨jx,pass⟩
      exact (law x).mpr ⟨jx,fun z _ hz => pass z hz⟩
  have finite_mem (a : Point) (ha : a.Finite) : a ∈ I :=
    ⟨by simp [J,cluster_finite_indices s ha],fun _ _ => ha.inter_of_left _⟩
  refine ⟨I,⟨finite_mem,?_,?_,?_⟩,?_⟩
  · intro a ha b ba
    exact ⟨ha.1.subset (cluster_mono s ba),fun z hz => (ha.2 z hz).subset (inter_subset_inter_left _ ba)⟩
  · intro a ha b hb
    exact ⟨by simpa [J,cluster_union] using ha.1.union hb.1,
      fun z hz => by simpa [union_inter_distrib_right] using (ha.2 z hz).union (hb.2 z hz)⟩
  · intro h
    have hz := (eq ∅).mpr (finite_mem ∅ finite_empty)
    exact (conv ∅).1 (by simpa using h.2 ∅ hz)
  · ext x
    constructor
    · intro hx
      refine ⟨W x,fun h => (conv x).1 ?_,conv x⟩
      simpa using h.2 x ((eq x).mpr hx)
    · rintro ⟨B,pos,hB⟩
      by_contra hx
      apply pos
      refine ⟨by simp [J,cluster_of_converges hB],fun z hz => ?_⟩
      by_contra inf
      have acc := common_cluster s inf (conv z)
      rw [cluster_of_converges hB] at acc
      exact hx (acc ▸ (eq z).mp hz)

end OwnLimit
