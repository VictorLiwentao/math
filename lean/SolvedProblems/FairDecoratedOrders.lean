module

public import SolvedProblems.FairCovers

@[expose] public section

namespace FairOrder
variable {V : Type*} [PartialOrder V] [DecidableEq V] [DecidableLT V]

/-- Generate the fair series-parallel orders by singleton, disjoint union,
and ordinal sum with one common color on every new cover. A parallel join
has no cross covers and satisfies the monochrome condition vacuously. -/
inductive Fair (C : V → V → Bool) : Finset V → Prop where
  | vertex (x : V) : Fair C {x}
  | combine {A B : Finset V} (a : Fair C A) (b : Fair C B)
      (separate : ∀ x∈A, x∉B) (join : Join A B) (color : monochrome C A B) : Fair C (A∪B)

theorem fair_avoids {C : V → V → Bool} {S : Finset V} (p : Fair C S) :
    NFree S ∧ noFork C S := by
  induction p with
  | vertex x =>
    constructor
    · intro a ha b hb _ _ _ _ ab
      obtain rfl := Finset.mem_singleton.mp ha
      obtain rfl := Finset.mem_singleton.mp hb
      exact False.elim (lt_irrefl _ ab)
    · intro o a b c hb hc
      have b_eq := Finset.mem_singleton.mp (incident_ends hb).2
      have c_eq := Finset.mem_singleton.mp (incident_ends hc).2
      rw [b_eq,c_eq]
  | combine _ _ _ join color ia ib =>
    exact ⟨combine_free join ia.1 ib.1,combine_forks join ia.2 ib.2 color⟩

theorem nfree_mono {S T : Finset V} (sub : S ⊆ T) (h : NFree T) : NFree S :=
  fun a ha b hb c hc d hd => h a (sub ha) b (sub hb) c (sub hc) d (sub hd)

theorem fair_of_avoids [Finite V] {C : V → V → Bool} (S : Finset V) (ne : S.Nonempty)
    (nf : NFree S) (fork : noFork C S) : Fair C S := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases small : S.card ≤ 1
    · have one : S.card=1 := by have := Finset.card_pos.mpr ne; omega
      obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp one
      exact .vertex v
    · obtain ⟨A,B,na,nb,uni,apart,j⟩ := decomposition nf (by omega)
      subst S
      have l : A ⊂ A∪B := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left,by
        obtain ⟨b,hb⟩ := nb
        intro eq
        exact apart b (eq ▸ Finset.mem_union_right A hb) hb⟩
      have r : B ⊂ A∪B := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_right,by
        obtain ⟨a,ha⟩ := na
        intro eq
        exact apart a ha (eq ▸ Finset.mem_union_left B ha)⟩
      have forks := inherited j fork
      exact .combine (ih A l na (nfree_mono l.le nf) forks.1)
        (ih B r nb (nfree_mono r.le nf) forks.2) apart j (construct_color j fork)

/-- A nonempty finite edge-decorated poset is fair series-parallel exactly
when its underlying order has no induced N and its cover diagram contains
no two differently colored covers with a common bottom or common top. -/
theorem forbidden_subposets [Finite V] (C : V → V → Bool) (S : Finset V) (ne : S.Nonempty) :
    Fair C S ↔ NFree S ∧ noFork C S :=
  ⟨fair_avoids,fun h => fair_of_avoids S ne h.1 h.2⟩

end FairOrder
