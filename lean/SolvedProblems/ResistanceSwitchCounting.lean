module

public import SolvedProblems.ResistanceMatchingOracle
public import Mathlib.Data.Finset.Powerset

@[expose] public section
noncomputable section
namespace ResistanceQuery
open Finset
variable {m q : ℕ}
abbrev fiveMarks (m : ℕ) := (univ : Finset (Fin m)).powersetCard 5

def containing (T : Finset (Fin m)) := (fiveMarks m).filter (T ⊆ ·)

theorem count_containing (T : Finset (Fin m)) (small : T.card≤5) :
    (containing T).card=(m-T.card).choose (5-T.card) := by
  simpa [containing] using card_filter_powersetCard_subset T univ 5 (subset_univ T) small

theorem matched_ticket {σ : Equiv.Perm (Fin m)} {x : Request m} {i : Fin m}
    (ne : x.1≠x.2) (l : edgeIndex σ x.1=some i) (r : edgeIndex σ x.2=some i) :
    ticket x=some (i,σ i) := by
  rcases x with ⟨a,b⟩
  rcases a with a|⟨a,ba⟩ <;> rcases b with b|⟨b,bb⟩ <;> simp [edgeIndex] at *
  cases ba <;> cases bb <;> simp_all [edgeIndex,ticket,Equiv.symm_apply_eq]

theorem seen_subset (σ : Equiv.Perm (Fin m)) (A : Strategy (Request m) q)
    (D : Finset (Fin m)) : D⊆discoveries σ A D := by
  induction A generalizing D with
  | done=>exact Subset.rfl
  | ask x next ih=>
    cases h:ticket x with
    | none=>simpa [discoveries,h] using ih (miss x) D
    | some ij=>
      obtain ⟨i,j⟩:=ij
      by_cases pos:σ i=j
      · simpa [discoveries,h,pos] using (subset_insert i D).trans (ih (1/2) (insert i D))
      · simpa [discoveries,h,pos] using ih (miss x) D

theorem found_in_history (σ : Equiv.Perm (Fin m)) (A : Strategy (Request m) q)
    (D : Finset (Fin m)) {x : Request m} {i : Fin m} (mem : x∈history A (base σ))
    (hit : ticket x=some (i,σ i)) : i∈discoveries σ A D := by
  induction A generalizing D with
  | done=>simp [history] at mem
  | ask y next ih=>
    rcases List.mem_cons.mp mem with rfl|tail
    · simp only [discoveries,hit,ite_true]
      exact seen_subset σ _ _ (mem_insert_self ..)
    · cases e:ticket y with
      | none=>simpa [discoveries,base,e] using ih (base σ y) D tail
      | some pair=>
        obtain ⟨a,b⟩:=pair
        by_cases yes:σ a=b
        · simpa [discoveries,base,e,yes] using ih (base σ y) (insert a D) tail
        · simpa [discoveries,base,e,yes] using ih (base σ y) D tail

def pairCovers (σ : Equiv.Perm (Fin m)) (x : Request m) : Finset (Finset (Fin m)) :=
  match edgeIndex σ x.1,edgeIndex σ x.2 with
  | some i,some j => if i=j then ∅ else containing {i,j}
  | _,_ => ∅

theorem pairCovers_card (σ : Equiv.Perm (Fin m)) (x : Request m) :
    (pairCovers σ x).card≤(m-2).choose 3 := by
  unfold pairCovers
  split
  next i j _ _ =>
    by_cases same:i=j
    · simp [same]
    · simp [same,count_containing,card_insert_of_notMem]
  next => simp

/-- Each disagreement is witnessed by a discovered matching edge or by a query
joining two distinct marked matching edges. The bound counts five-edge switches. -/
theorem count_changed (σ : Equiv.Perm (Fin m)) (A : Strategy (Request m) q)
    (sw : Finset (Fin m)→Request m→ℝ) (agree : ∀S∈fiveMarks m, Agreement σ S (sw S)) :
    ((fiveMarks m).filter (fun S=>eval A (sw S)≠eval A (base σ))).card ≤
      (discoveries σ A ∅).card*(m-1).choose 4 + q*(m-2).choose 3 := by
  classical
  let D:=discoveries σ A ∅
  let L:=(history A (base σ)).toFinset
  have cover : (fiveMarks m).filter (fun S=>eval A (sw S)≠eval A (base σ)) ⊆
      (D.biUnion (fun i=>containing {i})) ∪ (L.biUnion (pairCovers σ)) := by
    intro S hS
    obtain ⟨valid,change⟩:=mem_filter.mp hS
    have diff : ∃x∈history A (base σ),sw S x≠base σ x := by
      by_contra! all
      exact change (eval_eq_of_history A _ _ all)
    obtain ⟨x,hx,dx⟩:=diff
    have bad:=mt (agree S valid x) dx
    obtain ⟨ne,marks⟩:=not_or.mp bad
    obtain ⟨⟨i,hi,ei⟩,j,hj,ej⟩:=Classical.not_not.mp marks
    by_cases eq:i=j
    · subst j
      apply mem_union_left
      exact mem_biUnion.mpr ⟨i,found_in_history σ A ∅ hx (matched_ticket ne ei ej),
        mem_filter.mpr ⟨valid,by simpa using hi⟩⟩
    · apply mem_union_right
      apply mem_biUnion.mpr
      exact ⟨x,List.mem_toFinset.mpr hx,by
        simp only [pairCovers,ei,ej,if_neg eq,containing,mem_filter]
        exact ⟨valid,by simpa [Finset.insert_subset_iff] using And.intro hi hj⟩⟩
  have one (i : Fin m) : (containing {i}).card=(m-1).choose 4:=by simp [count_containing]
  have left : (D.biUnion (fun i=>containing {i})).card≤D.card*(m-1).choose 4 :=
    card_biUnion_le.trans (by simp [one])
  have right : (L.biUnion (pairCovers σ)).card≤q*(m-2).choose 3 := calc
    _≤_:=card_biUnion_le
    _≤∑_x∈L,(m-2).choose 3:=sum_le_sum fun x _=>pairCovers_card σ x
    _=L.card*(m-2).choose 3:=by simp
    _≤_:=Nat.mul_le_mul_right _ ((List.toFinset_card_le _).trans (history_length A _).le)
  exact (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add left right))

end ResistanceQuery
