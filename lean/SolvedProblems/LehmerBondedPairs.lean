module

public import SolvedProblems.LehmerPairs
public import SolvedProblems.LehmerWindows

@[expose] public section
namespace Lehmer
open Finset

def pairBonds {n} (m : ℕ) (i j : Fin n) :=
  (m.testBit 0=true → i.val=0) ∧ (m.testBit 1=true → j.val=i.val+1) ∧
  (m.testBit 2=true → j.val+1=n)

instance {n m} {i j : Fin n} : Decidable (pairBonds m i j) := by unfold pairBonds; infer_instance

theorem pair_bonds {n} (m : ℕ) (i j : Fin n) :
    bonds m ![i,j] ↔ pairBonds m i j := by
  constructor
  · intro h
    have h0 := h (0:Fin 3); have h1 := h (1:Fin 3); have h2 := h (2:Fin 3)
    simp [pad,-Nat.testBit_zero] at h0 h1 h2
    exact ⟨h0,h1,fun e => by have := h2 e; omega⟩
  · rintro ⟨h0,h1,h2⟩ t
    fin_cases t <;> simp [pad,-Nat.testBit_zero] <;> first | exact h0 | exact h1 | intro e; have := h2 e; omega

def pairEntry {n} (p : Code 2) (m : ℕ) (c : Code n) (i j : Fin n) : ℕ :=
  if i<j ∧ pairBonds m i j ∧ pairShape p (decode c i) (decode c j) then 1 else 0

theorem pair_entries {n} (p : Code 2) (m : ℕ) (c : Code n) :
    occurrences p m c = ∑ i : Fin n, ∑ j : Fin n, pairEntry p m c i j := by
  unfold occurrences
  rw [card_filter,← Equiv.sum_comp (finTwoArrowEquiv (Fin n)).symm (fun J => if occurrence p m c J then 1 else 0),
    Fintype.sum_prod_type]
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b _
  change (if occurrence p m c ![a,b] then 1 else 0)=_
  have increasing : (∀ i j : Fin 2, i<j → ![a,b] i < ![a,b] j) ↔ a<b := by
    constructor
    · intro h; exact h 0 1 (by decide)
    · intro lt i j; fin_cases i <;> fin_cases j <;> simp [lt]
  have pick (i : Fin 2) : decode c (![a,b] i) = ![decode c a,decode c b] i := by fin_cases i <;> rfl
  simp only [occurrence,pairEntry,increasing,pair_bonds,pick,pairShape]
  split <;> simp_all

theorem left_anchor {n} (p : Code 2) (c : Code (n+1)) : occurrences p 1 c = headPair p c.1 := by
  rw [pair_entries,Fin.sum_univ_succ,Fin.sum_univ_succ]
  have later (i : Fin n) (j : Fin (n+1)) : pairEntry p 1 c i.succ j=0 := by
    simp [pairEntry,pairBonds,Fin.val_succ]
  simp only [later,sum_const_zero,add_zero]
  have h1 : Nat.testBit 1 1=false := by decide
  have h2 : Nat.testBit 1 2=false := by decide
  simp [pairEntry,pairBonds,decode,Fin.succ_pos,h1,h2,-Finset.sum_boole]
  exact Equiv.sum_comp (permutation c.2) (fun i => if pairShape p c.1 (c.1.succAbove i) then 1 else 0)

theorem anchored_pairs (p : Code 2) : homomesic (k := 2) p 1 := by
  intro n a b
  cases n with
  | zero => have : a=b := Subsingleton.elim (α := Unit) a b; rw [this]
  | succ n =>
    unfold score
    have h (c : Code (n+1)) (t : ℕ) : occurrences p 1 (rotate t c) = headPair p (c.1+tick n t) :=
      left_anchor p (rotate t c)
    simp only [h]
    exact digit_total _ _ _

def firstBond (p : Code 2) (m n : ℕ) (d : Fin (n+2)) (e : Fin (n+1)) : ℕ :=
  if (m.testBit 2=true → n=0) ∧ pairShape p d (d.succAbove e) then 1 else 0

theorem bonded_step {n} (p : Code 2) (m : ℕ) (hm : m.testBit 1=true) (c : Code (n+2)) :
    occurrences p m c = firstBond p m n c.1 c.2.1 +
    if m.testBit 0 then 0 else occurrences p m c.2 := by
  rw [pair_entries,Fin.sum_univ_succ]
  congr 1
  · rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
    have later (i : Fin n) : pairEntry p m c 0 i.succ.succ=0 := by
      simp [pairEntry,pairBonds,hm,Fin.val_succ]
    simp only [later,sum_const_zero,add_zero]
    have val1 : decode c (1:Fin (n+2)) = c.1.succAbove c.2.1 := rfl
    simp [pairEntry,pairBonds,hm,firstBond,val1,show decode c 0=c.1 from rfl]
  · by_cases e : m.testBit 0
    · simp [e,pairEntry,pairBonds,Fin.val_succ]
    · simp only [e,ite_false,pair_entries]
      apply sum_congr rfl; intro i _
      rw [Fin.sum_univ_succ]
      simp only [pairEntry,Fin.not_lt_zero,false_and,ite_false,zero_add,Fin.succ_lt_succ_iff,
        decode,Fin.cases_succ,omit_invariance]
      apply sum_congr rfl; intro j _
      simp [pairBonds,e,Fin.val_succ,Nat.add_assoc]

theorem bonded_pairs (p : Code 2) (m : ℕ) (bond : m.testBit 1=true) : homomesic (k := 2) p m := by
  suffices ∀ n, balanced (n := n) (fun c => occurrences p m c) from this
  intro n
  induction n with
  | zero =>
    intro a b; have : a=b := Subsingleton.elim (α := Unit) a b; rw [this]
  | succ n ih =>
    cases n with
    | zero =>
      intro a b; have : a=b := Subsingleton.elim (α := Fin 1 × Unit) a b; rw [this]
    | succ n =>
      have one := balanced_pair (firstBond p m n)
      by_cases e : m.testBit 0
      · simpa only [balanced,bonded_step p m bond,e,ite_true,add_zero] using one
      · have both := balanced_add one (balanced_tail ih)
        simpa only [balanced,bonded_step p m bond,e,Bool.false_eq_true,ite_false] using both

end Lehmer
