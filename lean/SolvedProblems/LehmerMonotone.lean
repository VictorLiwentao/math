module

public import SolvedProblems.LehmerTriples
public import SolvedProblems.LehmerParity

@[expose] public section
namespace Lehmer
open Finset
def shape (inc : Bool) : Code 3 := if inc then (0,0,0,()) else (2,1,0,())

theorem shape_up {n} (a b c : Fin n) :
    tripleShape (shape true) a b c ↔ a<b ∧ b<c := by
  have h : ∀ i j : Fin 3, decode (n := 3) (shape true) i < decode (shape true) j ↔ i<j := by decide
  simp only [tripleShape,h]
  constructor
  · intro g; exact ⟨(g 0 1).mp (by decide),(g 1 2).mp (by decide)⟩
  · rintro ⟨ab,bc⟩ i j
    fin_cases i <;> fin_cases j <;> simp [ab,bc,ab.trans bc] <;> omega

theorem shape_down {n} (a b c : Fin n) :
    tripleShape (shape false) a b c ↔ b<a ∧ c<b := by
  have h : ∀ i j : Fin 3, decode (n := 3) (shape false) i < decode (shape false) j ↔ j<i := by decide
  simp only [tripleShape,h]
  constructor
  · intro g; exact ⟨(g 1 0).mp (by decide),(g 2 1).mp (by decide)⟩
  · rintro ⟨ba,cb⟩ i j
    fin_cases i <;> fin_cases j <;> simp [ba,cb,cb.trans ba] <;> omega

theorem event_shape {n} (inc : Bool) (d : Fin (n+3)) (e : Fin (n+2)) (v : Fin (n+1)) :
    (if tripleShape (shape inc) d (d.succAbove e) (d.succAbove (e.succAbove v)) then 1 else 0) =
        event inc (d,e,v) := by
  cases inc
  · unfold event
    simp only [shape_down,(Fin.strictMono_succAbove d).lt_iff_lt,Fin.succAbove_lt_iff_castSucc_lt]
    rfl
  · unfold event
    simp only [shape_up,(Fin.strictMono_succAbove d).lt_iff_lt,Fin.lt_succAbove_iff_le_castSucc]
    rfl

theorem monotone_front {n} (inc : Bool) (m : ℕ) (h1 : m.testBit 1=true)
    (h2 : m.testBit 2=true) (h3 : m.testBit 3=false) (c : Code (n+3)) :
    (∑ j : Fin (n+3), ∑ k : Fin (n+3),tripleEntry (shape inc) m c 0 j k) = event inc (getTrip c) := by
  let p := shape inc
  rw [first_two (fun j : Fin (n+3) => ∑ k : Fin (n+3), tripleEntry (shape inc) m c 0 j k)]
  have beyond (i : Fin (n+1)) (k : Fin (n+3)) : tripleEntry (shape inc) m c 0 i.succ.succ k=0 := by
    simp [tripleEntry,tripleBonds,h1,Fin.val_succ]
  have same (k : Fin (n+3)) : tripleEntry (shape inc) m c 0 0 k=0 := by simp [tripleEntry]
  simp only [same,beyond,sum_const_zero,add_zero,zero_add]
  rw [first_two (fun k : Fin (n+3) => tripleEntry (shape inc) m c 0 1 k)]
  have low : tripleEntry (shape inc) m c 0 1 0=0 := by simp [tripleEntry]
  have rep : tripleEntry (shape inc) m c 0 1 1=0 := by simp [tripleEntry]
  rw [low,rep,zero_add,zero_add,Fin.sum_univ_succ]
  have far (i : Fin n) : tripleEntry (shape inc) m c 0 1 i.succ.succ.succ=0 := by
    simp [tripleEntry,tripleBonds,h2,Fin.val_succ]
  simp only [far,sum_const_zero,add_zero]
  have d0 : decode c 0=c.1 := rfl
  have d1 : decode c 1=c.1.succAbove c.2.1 := rfl
  have d2 : decode c (0 : Fin (n+1)).succ.succ=c.1.succAbove (c.2.1.succAbove c.2.2.1) := rfl
  have gap : (1:Fin (n+3)) < (0:Fin (n+1)).succ.succ := by change (1:ℕ)<2; decide
  have good : tripleBonds m (0 : Fin (n+3)) 1 (0:Fin (n+1)).succ.succ := by
    simp [tripleBonds,Fin.val_succ,h3]
  unfold tripleEntry
  simp only [Fin.one_pos',gap,good,true_and,d0,d1,d2, event_shape,getTrip]

theorem monotone_triples (inc : Bool) (m : ℕ) (h1 : m.testBit 1=true) (h2 : m.testBit 2=true)
    (h3 : m.testBit 3=false) : homomesic (k := 3) (shape inc) m := by
  suffices ∀ n, balanced (n := n) (fun c => occurrences (shape inc) m c) from this
  intro n
  induction n with
  | zero => intro a b; have : a=b := Subsingleton.elim (α := Unit) a b; rw [this]
  | succ n ih =>
    cases n with
    | zero => intro a b; have : a=b := Subsingleton.elim (α := Fin 1 × Unit) a b; rw [this]
    | succ n =>
      cases n with
      | zero =>
        have zero (c : Code 2) : occurrences (shape inc) m c=0 := by
          have no (i j k : Fin 2) : tripleEntry (shape inc) m c i j k=0 := by
            by_cases h : i<j
            · have bad : ¬j<k := by omega
              simp [tripleEntry,bad]
            · simp [tripleEntry,h]
          simp [triple_entries,no]
        intro a b; simp [zero]
      | succ n =>
        have step (c : Code (n+3)) : occurrences (shape inc) m c = event inc (getTrip c) +
            if m.testBit 0 then 0 else occurrences (shape inc) m c.2 := by
          conv_lhs => rw [triple_entries,Fin.sum_univ_succ]
          rw [monotone_front inc m h1 h2 h3,triple_tail]
        have one := balanced_monotone (n := n) inc
        by_cases e : m.testBit 0
        · simpa only [balanced,step,e,ite_true,add_zero] using one
        · have both := balanced_add one (balanced_tail ih)
          simpa only [balanced,step,e,Bool.false_eq_true,ite_false] using both
end Lehmer
