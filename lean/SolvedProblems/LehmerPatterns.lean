module

public import SolvedProblems.LehmerCodes
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section
namespace Lehmer
open Finset

def pad {k n} (J : Fin k→Fin n) (t : ℕ) := if h : t<k then (J ⟨t,h⟩).val+1 else n+1

def bonds {k n} (mask : ℕ) (J : Fin k→Fin n) :=
  ∀ t : Fin (k+1), mask.testBit t.val = true →
    pad J t.val = (if t.val=0 then 0 else pad J (t.val-1))+1

/-- Literal position-vincular occurrences, including both endpoint anchors. -/
def occurrence {k n} (p : Code k) (mask : ℕ) (c : Code n) (J : Fin k→Fin n) :=
  (∀ i j, i<j → J i<J j) ∧ bonds mask J ∧
    ∀ i j, (decode p i < decode p j) ↔ (decode c (J i) < decode c (J j))

instance {k n} (p : Code k) (mask : ℕ) (c : Code n) (J : Fin k→Fin n) :
    Decidable (occurrence p mask c J) := by unfold occurrence bonds; infer_instance

def occurrences {k n} (p : Code k) (mask : ℕ) (c : Code n) :=
  (univ.filter (occurrence p mask c)).card

theorem bonds_id {k} (mask : ℕ) : bonds mask (id : Fin k→Fin k) := by
  intro t _
  have p (a : ℕ) (ha : a≤k) : pad (id : Fin k→Fin k) a=a+1 := by
    unfold pad
    split <;> simp_all [id] <;> omega
  have ht := t.isLt
  rw [p _ (by omega)]
  by_cases z : t.val=0
  · simp [z]
  · rw [if_neg z,p (t.val-1) (by omega)]; omega

theorem same_order {k} (a b : Equiv.Perm (Fin k))
    (h : ∀ i j, (a i < a j ↔ b i < b j)) : a=b := by
  have mono : StrictMono (fun i => b (a.symm i)) := by
    intro i j hij; apply (h _ _).mp; simpa
  have id := mono.eq_id
  apply Equiv.ext
  intro i
  simpa using (congrFun id (a i)).symm

theorem full_length {k} (p c : Code k) (mask : ℕ) :
    occurrences p mask c = if c=p then 1 else 0 := by
  have hz (J : Fin k→Fin k) : occurrence p mask c J ↔ J=id ∧ c=p := by
    constructor
    · rintro ⟨mon,_,orders⟩
      have he : J=id := (show StrictMono J from mon).eq_id
      refine ⟨he,?_⟩
      subst J
      have ep := same_order (permutation p) (permutation c) orders
      exact (decode_codes (congrArg DFunLike.coe ep)).symm
    · rintro ⟨rfl,rfl⟩
      exact ⟨fun _ _ h => h,bonds_id _,fun _ _ => Iff.rfl⟩
  unfold occurrences
  by_cases e : c=p
  · have set : univ.filter (occurrence p mask c) = {id} := by
      ext J
      rw [mem_filter,mem_singleton]
      exact ⟨fun h => ((hz J).mp h.2).1,fun h => ⟨mem_univ _,(hz J).mpr ⟨h,e⟩⟩⟩
    rw [set]; simp [e]
  · have set : univ.filter (occurrence p mask c) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro J h
      exact e (((hz J).mp (mem_filter.mp h).2).2)
    rw [set]; simp [e]

def period (n : ℕ) : ℕ := Nat.rec 1 (fun i previous => Nat.lcm (i+1) previous) n

theorem period_pos (n : ℕ) : 0<period n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.lcm_pos (by omega) ih

/-- Totals over the least common multiple of all the Lehmer radices. -/
def score {k n} (p : Code k) (mask : ℕ) (c : Code n) :=
  ∑ t∈range (period n), occurrences p mask (rotate t c)

def homomesic {k} (p : Code k) (mask : ℕ) := ∀ n (a b : Code n), score p mask a = score p mask b

theorem no_long_pattern {k} (p : Code (k+4)) (mask : ℕ) : ¬homomesic p mask := by
  intro h
  have same := h (k+4) p (twist k p)
  have empty : score p mask (twist k p)=0 := by
    simp [score,full_length,twist_disjoint]
  have pos : 0 < score p mask p := by
    apply sum_pos' (fun i _ => Nat.zero_le _)
    use 0,mem_range.mpr (period_pos _)
    simp [rotate_zero,full_length]
  omega

end Lehmer
