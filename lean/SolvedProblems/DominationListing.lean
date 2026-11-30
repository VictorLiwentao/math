module

public import SolvedProblems.DominationExtensions

@[expose] public section

namespace DominationVC.Listing

variable {V : Type*} [DecidableEq V] [Fintype V]

theorem missing_certificate (H G : Finset (Finset V)) (xs : List V) (full : ∀ x, x ∈ xs)
    (old : ∀ T ∈ G, Minimal (Hits H) T) {T : Finset V} (ht : Minimal (Hits H) T) (ht' : T ∉ G) :
    ∃ Y, Minimal (Hits G) Y ∧ Y ∉ H := by
  classical
  let A := Finset.univ \ T
  have hA : Hits G A := by
    intro E he
    have hnt : ¬ E ⊆ T := by
      intro hsub
      have hT : T ⊆ E := ht.2 (old E he).1 hsub
      exact ht' (Finset.Subset.antisymm hsub hT ▸ he)
    obtain ⟨v,hv,hn⟩ := Finset.not_subset.mp hnt
    exact ⟨v,by simpa [A] using hn,hv⟩
  let Y := prune G xs A
  refine ⟨Y,prune_minimal G xs full hA,?_⟩
  intro hh
  obtain ⟨v,hv,hv'⟩ := ht.1 Y hh
  have h := prune_subset G xs A hv'
  exact (Finset.mem_sdiff.mp h).2 hv

theorem complement_hits {H G : Finset (Finset V)} (old : ∀ T ∈ G, Hits H T)
    {Y : Finset V} (hy : Minimal (Hits G) Y) (hn : Y ∉ H) : Hits H (Finset.univ \ Y) := by
  classical
  intro e he
  have hne : ¬e ⊆ Y := by
    intro h
    have hit : Hits G e := by
      intro T ht
      obtain ⟨x,hx,hxe⟩ := old T ht e he
      exact ⟨x,hxe,hx⟩
    exact hn ((Finset.Subset.antisymm h (hy.2 hit h)) ▸ he)
  obtain ⟨v,hv,hv'⟩ := Finset.not_subset.mp hne
  exact ⟨v,by simpa using hv',hv⟩

/-- A new batch of minimal transversals. Every operation manipulates the
input families, a polynomially bounded list of candidates, or a single
vertex set. The vertex traversal can be supplied with the input. -/
def newBatch (H G : Finset (Finset V)) (d : ℕ) (xs : List V) : Finset (Finset V) :=
  ((candidates H G d xs).filter (fun Y => hitTest G Y = true ∧ hitTest H (Finset.univ \ Y) = true)).image
    (fun Y => prune H xs (Finset.univ \ Y))

theorem batch_sound (H G : Finset (Finset V)) (d : ℕ) (xs : List V) (full : ∀ x, x ∈ xs)
    {T} (h : T ∈ newBatch H G d xs) : Minimal (Hits H) T ∧ T ∉ G := by
  obtain ⟨Y,hy,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨_,hyG,hyH⟩ := Finset.mem_filter.mp hy
  refine ⟨prune_minimal H xs full ((hitTest_spec ..).1 hyH),?_⟩
  intro he
  obtain ⟨v,hv,hw⟩ := (hitTest_spec ..).1 hyG _ he
  exact (Finset.mem_sdiff.mp (prune_subset H xs _ hw)).2 hv

theorem batch_complete (H G : Finset (Finset V)) (d : ℕ) (xs : List V) (full : ∀ x, x ∈ xs)
    (old : ∀ T ∈ G, Minimal (Hits H) T) :
    (newBatch H G d xs).Nonempty ↔ ∃ T, Minimal (Hits H) T ∧ T ∉ G := by
  classical
  constructor
  · rintro ⟨T,hT⟩
    exact ⟨T,batch_sound H G d xs full hT⟩
  rintro ⟨T,hT,hn⟩
  obtain ⟨Y,hY,hYH⟩ := missing_certificate H G xs full old hT hn
  have mem (Z) (hc : Z ∈ candidates H G d xs) (hZ : Minimal (Hits G) Z) (hz : Z ∉ H) :
      (newBatch H G d xs).Nonempty := by
    refine ⟨_,Finset.mem_image.mpr ⟨Z,Finset.mem_filter.mpr ⟨hc,(hitTest_spec ..).2 hZ.1,?_⟩,rfl⟩⟩
    exact (hitTest_spec ..).2 (complement_hits (fun e he => (old e he).1) hZ hz)
  by_cases hgood : consistent H (d+1) xs.toFinset Y = true
  · apply mem Y _ hY hYH
    exact Finset.mem_union_left _ ((states_spec ..).2 ⟨fun x _ => List.mem_toFinset.mpr (full x),hgood⟩)
  · rw [consistent_spec] at hgood
    push Not at hgood
    obtain ⟨S,_,hk,hbad⟩ := hgood
    obtain ⟨R,hr,hmin,hn'⟩ := extension_witness H G xs full hY hk (by simpa using hbad)
    exact mem _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hr)) hmin hn'

/-- The raw closed-neighbourhood list is computed from adjacency alone. -/
def neighborhoods (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Finset V) :=
  Finset.univ.image fun v => Finset.univ.filter fun w => w = v ∨ G.Adj v w

theorem neighborhoods_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    neighborhoods G = closedFamily G := by
  classical
  unfold neighborhoods closedFamily
  congr 1
  funext v
  ext x
  simp

def graphBatch (G : SimpleGraph V) [DecidableRel G.Adj] (old : Finset (Finset V))
    (d : ℕ) (xs : List V) : Finset (Finset V) := newBatch (neighborhoods G) old d xs

/-- For any fixed two-clique obstruction the next batch consists of new
minimal dominating sets, and is empty exactly at completion. Its trie
has polynomial width at every prefix and its remaining candidate search
has polynomial size in both the graph and previous output. -/
theorem enumeration {a b : ℕ} (P : Fin a → Fin b → Prop) [PartialOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rep : G = incomparability V)
    (avoids : ¬ Nonempty (twoCliques P ↪g G)) (old : Finset (Finset V))
    (valid : ∀ D ∈ old, Minimal (Dominates G) D) (xs : List V) (full : ∀ x, x ∈ xs) :
    let d := threshold a b - 1
    let H := neighborhoods G
    let n := Fintype.card V
    (∀ D ∈ graphBatch G old d xs, Minimal (Dominates G) D ∧ D ∉ old) ∧
    ((graphBatch G old d xs).Nonempty ↔ ∃ D, Minimal (Dominates G) D ∧ D ∉ old) ∧
    (∀ part : List V, (states H (d+1) part).card ≤ (n+1)^d) ∧
    (candidates H old d xs).card ≤ (n+1)^d + (n*(old.card+1)+1)^(d+1) := by
  let d := threshold a b - 1
  let H := neighborhoods G
  have hf : Dominates G = Hits H := by
    funext T
    exact propext (by rw [show H = closedFamily G from neighborhoods_eq G]; exact dominates_iff G T)
  have hd : H.vcDim ≤ d := by
    rw [show H = closedFamily G from neighborhoods_eq G,rep]
    rw [rep] at avoids
    have h := vc_bound P avoids
    dsimp [d]; omega
  change (∀ D ∈ newBatch H old d xs, _) ∧ ((newBatch H old d xs).Nonempty ↔ _) ∧ _ ∧ _
  rw [hf] at valid ⊢
  exact ⟨fun _ h => batch_sound H old d xs full h,batch_complete H old d xs full valid,
    states_card H hd,candidates_card H old hd xs⟩

end DominationVC.Listing
