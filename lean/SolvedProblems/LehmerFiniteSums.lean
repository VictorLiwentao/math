module

public import SolvedProblems.LehmerTriples

@[expose] public section
namespace Lehmer
open Finset

/-- Sum by peeling off the first index, used for the bounded orbit checks. -/
def visit : (n : ℕ)→(Fin n→ℕ)→ℕ
  | 0,_ => 0
  | n+1,f => f 0 + visit n (fun i => f i.succ)

theorem sum_visit {n} (f : Fin n→ℕ) : (∑ i,f i) = visit n f := by
  induction n with
  | zero => simp [visit]
  | succ n ih => rw [Fin.sum_univ_succ,visit,ih]

def rel (a b x y : ℕ) : Bool := decide (a<b) == decide (x<y)

theorem pair_test {n} (p : Code 2) {a b : Fin n} (ne : a≠b) :
    pairShape p a b ↔ rel (decode p 0) (decode p 1) a b := by
  have dp : decode p 0≠decode p 1 := fun e => by
    have := decode_injective p e
    exact (by decide : (0:Fin 2)≠1) this
  have dval : (decode p 0).val≠(decode p 1).val := fun e => dp (Fin.ext e)
  have aval : a.val≠b.val := fun e => ne (Fin.ext e)
  constructor
  · intro h; have e := h 0 1; simpa [rel] using e
  · intro h i j
    simp [rel] at h
    change (decode p 0).val<(decode p 1).val ↔ a.val<b.val at h
    fin_cases i <;> fin_cases j <;> simp [-Fin.val_fin_lt,Fin.lt_def] <;> omega

theorem triple_test {n} (p : Code 3) {a b c : Fin n} (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    tripleShape p a b c ↔ (rel (decode p 0) (decode p 1) a b &&
      rel (decode p 0) (decode p 2) a c && rel (decode p 1) (decode p 2) b c) := by
  have distinct (i j : Fin 3) (h : i≠j) : (decode p i).val ≠ (decode p j).val :=
    fun e => h (decode_injective p (Fin.ext e))
  have h01 := distinct 0 1 (by decide)
  have h02 := distinct 0 2 (by decide)
  have h12 := distinct 1 2 (by decide)
  have n1 : a.val≠b.val := fun e => ab (Fin.ext e)
  have n2 : a.val≠c.val := fun e => ac (Fin.ext e)
  have n3 : b.val≠c.val := fun e => bc (Fin.ext e)
  simp only [rel,Bool.and_eq_true,beq_iff_eq,decide_eq_decide]
  constructor
  · intro h; exact ⟨⟨h 0 1,h 0 2⟩,h 1 2⟩
  · rintro ⟨⟨u,v⟩,w⟩ i j
    fin_cases i <;> fin_cases j <;> simp [-Fin.val_fin_lt,Fin.lt_def] <;> omega

def scan2 {n} (p : Code 2) (m : ℕ) (c : Code n) : ℕ :=
  visit n fun i => visit n fun j =>
    if i<j ∧ pairBonds m i j ∧ rel (decode p 0) (decode p 1) (decode c i) (decode c j) then 1 else 0

def scan3 {n} (p : Code 3) (m : ℕ) (c : Code n) : ℕ :=
  visit n fun i => visit n fun j => if i<j then visit n fun k =>
    if j<k ∧ tripleBonds m i j k ∧ (rel (decode p 0) (decode p 1) (decode c i) (decode c j) &&
      rel (decode p 0) (decode p 2) (decode c i) (decode c k) &&
      rel (decode p 1) (decode p 2) (decode c j) (decode c k)) then 1 else 0
    else 0

theorem scan_pair {n} (p : Code 2) (m : ℕ) (c : Code n) :
    occurrences p m c = scan2 p m c := by
  rw [pair_entries]; unfold scan2
  simp_rw [← sum_visit]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  by_cases h : i<j
  · have ne := (decode_injective c).ne h.ne
    simp only [pairEntry,pair_test p ne]
  · simp [pairEntry,h]

theorem scan_triple {n} (p : Code 3) (m : ℕ) (c : Code n) :
    occurrences p m c = scan3 p m c := by
  rw [triple_entries]; unfold scan3
  simp_rw [← sum_visit]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  by_cases h : i<j
  · rw [if_pos h]
    apply sum_congr rfl; intro k _
    by_cases l : j<k
    · have h1 := (decode_injective c).ne h.ne
      have h2 := (decode_injective c).ne (h.trans l).ne
      have h3 := (decode_injective c).ne l.ne
      simp only [tripleEntry,h,true_and,triple_test p h1 h2 h3]
    · simp [tripleEntry,l]
  · simp [tripleEntry,h]

def orbitScan {n} (f : Code n→ℕ) (c : Code n) := visit (period n) (fun i => f (rotate i c))

theorem score_pair {n} (p : Code 2) (m : ℕ) (c : Code n) :
    score p m c = orbitScan (fun d => scan2 p m d) c := by
  unfold score orbitScan
  rw [← Fin.sum_univ_eq_sum_range,← sum_visit]
  simp only [scan_pair]

theorem score_triple {n} (p : Code 3) (m : ℕ) (c : Code n) :
    score p m c = orbitScan (fun d => scan3 p m d) c := by
  unfold score orbitScan
  rw [← Fin.sum_univ_eq_sum_range,← sum_visit]
  simp only [scan_triple]
end Lehmer
