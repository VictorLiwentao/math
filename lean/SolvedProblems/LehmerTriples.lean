module

public import SolvedProblems.LehmerBondedPairs

@[expose] public section
namespace Lehmer
open Finset

def tripleShape {n} (p : Code 3) (a b c : Fin n) :=
  ∀ i j : Fin 3, decode p i < decode p j ↔ ![a,b,c] i < ![a,b,c] j
instance {n m} {a b c : Fin n} : Decidable (tripleShape m a b c) := by unfold tripleShape; infer_instance

def tripleBonds {n} (m : ℕ) (i j k : Fin n) :=
  (m.testBit 0=true → i.val=0) ∧ (m.testBit 1=true → j.val=i.val+1) ∧
  (m.testBit 2=true → k.val=j.val+1) ∧ (m.testBit 3=true → k.val+1=n)
instance {n m} {i j k : Fin n} : Decidable (tripleBonds m i j k) := by unfold tripleBonds; infer_instance

theorem triple_bonds {n} (m : ℕ) (i j k : Fin n) :
    bonds m ![i,j,k] ↔ tripleBonds m i j k := by
  constructor
  · intro h
    have h0 := h (0:Fin 4); have h1 := h (1:Fin 4); have h2 := h (2:Fin 4); have h3 := h (3:Fin 4)
    simp [pad,-Nat.testBit_zero] at h0 h1 h2 h3
    exact ⟨h0,h1,h2,fun e => by have := h3 e; omega⟩
  · rintro ⟨h0,h1,h2,h3⟩ t
    fin_cases t <;> simp [pad,-Nat.testBit_zero] <;> first | exact h0 | exact h1 | exact h2 | intro e; have := h3 e; omega

def tripleEntry {n} (p : Code 3) (m : ℕ) (c : Code n) (i j k : Fin n) : ℕ :=
  if i<j ∧ j<k ∧ tripleBonds m i j k ∧ tripleShape p (decode c i) (decode c j) (decode c k) then 1 else 0

theorem sum_triples {n} (f : (Fin 3→Fin n)→ℕ) :
    (∑ J,f J) = ∑ i,∑ j,∑ k, f ![i,j,k] := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin 3 => Fin n)) f,Fintype.sum_prod_type]
  apply sum_congr rfl; intro i _
  change (∑ w, f (Fin.cons i w)) = _
  rw [← Equiv.sum_comp (finTwoArrowEquiv (Fin n)).symm (fun w => f (Fin.cons i w)),Fintype.sum_prod_type]
  rfl

theorem triple_entries {n} (p : Code 3) (m : ℕ) (c : Code n) :
    occurrences p m c = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,tripleEntry p m c i j k := by
  unfold occurrences
  rw [card_filter,sum_triples]
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b _
  apply sum_congr rfl; intro d _
  have increasing : (∀ i j : Fin 3, i<j → ![a,b,d] i < ![a,b,d] j) ↔ a<b ∧ b<d := by
    constructor
    · intro h; exact ⟨h 0 1 (by decide),h 1 2 (by decide)⟩
    · rintro ⟨ab,bd⟩ i j
      fin_cases i <;> fin_cases j <;> simp [ab,bd,ab.trans bd]
  have pick (i : Fin 3) : decode c (![a,b,d] i) = ![decode c a,decode c b,decode c d] i := by fin_cases i <;> rfl
  change (if occurrence p m c ![a,b,d] then 1 else 0) = _
  have eq : occurrence p m c ![a,b,d] ↔ a<b ∧ b<d ∧ tripleBonds m a b d ∧ tripleShape p (decode c a) (decode c b) (decode c d) := by
    simp only [occurrence,increasing,triple_bonds,pick,tripleShape,and_assoc]
  by_cases h : occurrence p m c ![a,b,d]
  · simp [h,tripleEntry,eq.mp h]
  · rw [if_neg h]
    symm
    exact if_neg (fun e => h (eq.mpr e))

theorem omit3 {n} (p : Code 3) (r : Fin (n+1)) (a b c : Fin n) :
    tripleShape p (r.succAbove a) (r.succAbove b) (r.succAbove c) ↔ tripleShape p a b c := by
  have pick (i : Fin 3) : ![r.succAbove a,r.succAbove b,r.succAbove c] i = r.succAbove (![a,b,c] i) := by
    fin_cases i <;> rfl
  simp only [tripleShape,pick,(Fin.strictMono_succAbove r).lt_iff_lt]

def frontTriple (p : Code 3) (m n : ℕ) (d : Fin (n+3)) (e : Fin (n+2)) : ℕ :=
  if m.testBit 2 && n != 0 then 0 else
    ∑ v : Fin (n+1), if tripleShape p d (d.succAbove e) (d.succAbove (e.succAbove v)) then 1 else 0

theorem first_two {k} (f : Fin (k+2)→ℕ) :
    (∑ i,f i) = f 0 + (f 1 + ∑ j : Fin k, f j.succ.succ) := by
  rw [Fin.sum_univ_succ]
  congr 1
  exact Fin.sum_univ_succ (fun j : Fin (k+1) => f j.succ)

theorem triple_front {n} (p : Code 3) (m : ℕ) (bond : m.testBit 1=true) (aligned : m.testBit 2=m.testBit 3)
    (c : Code (n+3)) :
    (∑ j : Fin (n+3), ∑ k : Fin (n+3),tripleEntry p m c 0 j k) =
    frontTriple p m n c.1 c.2.1 := by
  rw [first_two (fun j : Fin (n+3) => ∑ k : Fin (n+3), tripleEntry p m c 0 j k)]
  have beyond (i : Fin (n+1)) (k : Fin (n+3)) : tripleEntry p m c 0 i.succ.succ k=0 := by
    simp [tripleEntry,tripleBonds,bond,Fin.val_succ]
  have same (k : Fin (n+3)) : tripleEntry p m c 0 0 k=0 := by simp [tripleEntry]
  simp only [same,beyond,sum_const_zero,add_zero,zero_add]
  rw [first_two (fun k : Fin (n+3) => tripleEntry p m c 0 1 k)]
  change tripleEntry p m c 0 1 0 + (tripleEntry p m c 0 1 1 + _) = _
  have z : tripleEntry p m c 0 1 0=0 := by simp [tripleEntry]
  have o : tripleEntry p m c 0 1 1=0 := by simp [tripleEntry]
  rw [z,o,zero_add,zero_add]
  let F (v : Fin (n+1)) : ℕ := if tripleShape p c.1 (c.1.succAbove c.2.1)
      (c.1.succAbove (c.2.1.succAbove v)) then 1 else 0
  have front (j : Fin (n+1)) : tripleEntry p m c 0 1 j.succ.succ =
      (if m.testBit 2 && n != 0 then 0 else F (decode c.2.2 j)) := by
    have ij : (1 : Fin (n+3))<j.succ.succ := by change 1<j.val+1+1; omega
    have d0 : decode c 0=c.1 := rfl
    have d1 : decode c 1=c.1.succAbove c.2.1 := rfl
    have d2 : decode c j.succ.succ=c.1.succAbove (c.2.1.succAbove (decode c.2.2 j)) := rfl
    have z1 : (0 : Fin (n+3)) < 1 := Fin.one_pos'
    unfold tripleEntry
    simp only [d0,d1,d2,ij,z1,true_and]
    have layout : tripleBonds m (0 : Fin (n+3)) 1 j.succ.succ ↔
        ¬(m.testBit 2 && n != 0) = true := by
      by_cases a : m.testBit 2 = true
      · have b := aligned.symm.trans a
        simp [tripleBonds,a,b,Fin.val_succ]
        constructor
        · rintro ⟨z,h⟩; subst j; simpa using h.symm
        · intro z; have hj : j=0 := Fin.ext (by have := j.isLt; omega)
          exact ⟨hj,by have := j.isLt; omega⟩
      · have b : m.testBit 3=false := by rw [←aligned]; simpa using a
        simp [tripleBonds,a,b,Fin.val_succ]
    by_cases x : (m.testBit 2 && n != 0) = true
    · simp only [x,ite_true]; exact if_neg (fun e => layout.mp e.1 x)
    · rw [if_neg x]
      simp only [layout.mpr x,true_and,F]
  simp_rw [front]
  by_cases h : m.testBit 2 && n != 0
  · simp [frontTriple,h]
  · simp only [h,ite_false,frontTriple]
    exact Equiv.sum_comp (permutation c.2.2) F

theorem triple_tail {n} (p : Code 3) (m : ℕ) (c : Code (n+1)) :
    (∑ i : Fin n, ∑ j : Fin (n+1), ∑ k : Fin (n+1),tripleEntry p m c i.succ j k) =
      if m.testBit 0 then 0 else occurrences p m c.2 := by
  by_cases e : m.testBit 0
  · simp [e,tripleEntry,tripleBonds,Fin.val_succ]
  · simp only [e,ite_false,triple_entries]
    apply sum_congr rfl; intro i _
    rw [Fin.sum_univ_succ]
    have early (k : Fin (n+1)) : tripleEntry p m c i.succ 0 k=0 := by simp [tripleEntry]
    simp only [early,sum_const_zero,zero_add]
    apply sum_congr rfl; intro j _
    rw [Fin.sum_univ_succ]
    have low : tripleEntry p m c i.succ j.succ 0=0 := by simp [tripleEntry]
    rw [low,zero_add]
    apply sum_congr rfl; intro k _
    simp [tripleEntry,tripleBonds,e,Fin.val_succ,decode,omit3,Nat.add_assoc]

theorem first_pair_triples (p : Code 3) (m : ℕ) (bond : m.testBit 1=true)
    (aligned : m.testBit 2=m.testBit 3) : homomesic (k := 3) p m := by
  suffices ∀ n, balanced (n := n) (fun c => occurrences p m c) from this
  intro n
  induction n with
  | zero => intro a b; have : a=b := Subsingleton.elim (α := Unit) a b; rw [this]
  | succ n ih =>
    cases n with
    | zero => intro a b; have : a=b := Subsingleton.elim (α := Fin 1 × Unit) a b; rw [this]
    | succ n =>
      cases n with
      | zero =>
        have zero (c : Code 2) : occurrences p m c=0 := by
          have no (i j k : Fin 2) : tripleEntry p m c i j k=0 := by
            by_cases h : i<j
            · have bad : ¬j<k := by omega
              simp [tripleEntry,bad]
            · simp [tripleEntry,h]
          simp [triple_entries,no]
        intro a b; simp [zero]
      | succ n =>
        have step (c : Code (n+3)) : occurrences p m c = frontTriple p m n c.1 c.2.1 +
            if m.testBit 0 then 0 else occurrences p m c.2 := by
          conv_lhs => rw [triple_entries,Fin.sum_univ_succ]
          rw [triple_front p m bond aligned,triple_tail]
        have one := balanced_pair (frontTriple p m n)
        by_cases e : m.testBit 0
        · simpa only [balanced,step,e,ite_true,add_zero] using one
        · have both := balanced_add one (balanced_tail ih)
          simpa only [balanced,step,e,Bool.false_eq_true,ite_false] using both

end Lehmer
