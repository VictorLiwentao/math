module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace EmpiricalEntropy
open Multiset

def code (T : Multiset ℕ) := (T.map (fun t => t^t)).prod

def entropy {N : ℕ} (P : Nat.Partition N) : ℝ :=
  (P.parts.map (fun t : ℕ => -((t:ℝ)/N)*Real.log ((t:ℝ)/N))).sum

theorem code_pos (T : Multiset ℕ) : 0<code T := by
  induction T using Multiset.induction with
  | empty => simp [code]
  | cons t T ih =>
    rw [show code (t::ₘT)=t^t*code T by simp [code]]
    exact Nat.mul_pos (by cases t with | zero => decide | succ _ => positivity) ih

theorem code_cons (t : ℕ) (T : Multiset ℕ) : code (t::ₘT)=t^t*code T := by simp [code]

theorem entropy_sums (T : Multiset ℕ) {N : ℕ} (hn : 0<N) (pos : ∀ t∈T, 0<t) :
    (T.map (fun t : ℕ => -((t:ℝ)/N)*Real.log ((t:ℝ)/N))).sum =
    (T.sum:ℝ)/N * Real.log N - Real.log (code T)/N := by
  induction T using Multiset.induction with
  | empty => simp [code]
  | cons t T ih =>
    have tp := pos t (mem_cons_self ..)
    have t0 : (t:ℝ)≠0 := by exact_mod_cast tp.ne'
    have n0 : (N:ℝ)≠0 := by exact_mod_cast hn.ne'
    have c0 : (code T:ℝ)≠0 := by exact_mod_cast (code_pos T).ne'
    simp only [Multiset.map_cons,sum_cons,code_cons,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
    rw [ih (fun a ha => pos a (mem_cons_of_mem ha)),Real.log_div t0 n0,
      Real.log_mul (pow_ne_zero t t0) c0,Real.log_pow]
    ring

theorem entropy_formula {N : ℕ} (hn : 0<N) (P : Nat.Partition N) :
    entropy P = Real.log N-Real.log (code P.parts)/N := by
  unfold entropy
  rw [entropy_sums _ hn (fun _ h => P.parts_pos h),P.parts_sum,div_self (by exact_mod_cast hn.ne'),one_mul]

theorem entropy_eq_iff {N : ℕ} (hn : 0<N) (P Q : Nat.Partition N) :
    entropy P=entropy Q ↔ code P.parts=code Q.parts := by
  rw [entropy_formula hn P,entropy_formula hn Q]
  have n0 : (N:ℝ)≠0 := by exact_mod_cast hn.ne'
  constructor
  · intro h
    have e : Real.log (code P.parts)=Real.log (code Q.parts) :=
      (div_left_inj' n0).mp (by linarith)
    have cp : (0:ℝ)<code P.parts := by exact_mod_cast code_pos P.parts
    have cq : (0:ℝ)<code Q.parts := by exact_mod_cast code_pos Q.parts
    exact_mod_cast Real.log_injOn_pos cp cq e
  · intro e; rw [e]

def exponent (T : Multiset ℕ) (p : ℕ) := (T.map fun t => t*t.factorization p).sum

theorem code_exponent (T : Multiset ℕ) (p : ℕ) : (code T).factorization p=exponent T p := by
  induction T using Multiset.induction with
  | empty => simp [code,exponent]
  | cons t T ih =>
    have tp : t^t≠0 := by cases t with | zero => decide | succ _ => positivity
    rw [code_cons,Nat.factorization_mul tp (code_pos T).ne',Nat.factorization_pow]
    simp [exponent,Finsupp.add_apply,ih]

theorem prime_parts_read {T : Multiset ℕ} (prime : ∀ t∈T, t.Prime) (p : ℕ) :
    exponent T p = p*T.count p := by
  induction T using Multiset.induction with
  | empty => simp [exponent]
  | cons t T ih =>
    have q := prime t (mem_cons_self ..)
    have rest := ih (fun a ha => prime a (mem_cons_of_mem ha))
    rw [show exponent (t::ₘT) p = t*t.factorization p + exponent T p by simp [exponent]]
    by_cases eq : t=p
    · subst t; simp [q.factorization,rest,Nat.mul_add,add_comm]
    · have z : t.factorization p=0 := by
        by_contra! ne; exact eq (q.eq_of_factorization_pos ne)
      simp [z,rest,Multiset.count_cons,eq,Ne.symm eq]

def padded (N : ℕ) (T : Multiset ℕ) := T + Multiset.replicate (N-T.sum) 1

theorem padded_code (N : ℕ) (T : Multiset ℕ) : code (padded N T)=code T := by
  simp [padded,code]

theorem prime_code_injective {T U : Multiset ℕ} (pt : ∀ t∈T,t.Prime) (pu : ∀ t∈U,t.Prime)
    (eq : code T=code U) : T=U := by
  ext p
  have e := congrArg (fun n : ℕ => n.factorization p) eq
  simp only [code_exponent,prime_parts_read pt,prime_parts_read pu] at e
  by_cases pos : p=0
  · subst p
    have a : 0∉T := fun h => Nat.not_prime_zero (pt _ h)
    have b : 0∉U := fun h => Nat.not_prime_zero (pu _ h)
    simp [Multiset.count_eq_zero.mpr a,Multiset.count_eq_zero.mpr b]
  · exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero pos) e

/-- The cumulative count of prime partitions embeds in the exact entropy
spectrum by padding each with ones to sample size N. -/
theorem prime_padding (N : ℕ) (hn : 0<N) :
    ∃ f : {T : Multiset ℕ // T.sum≤N ∧ ∀ t∈T,t.Prime} → Nat.Partition N,
      (∀ T, (f T).parts=padded N T.val) ∧ Function.Injective (entropy ∘ f) := by
  let f (T : {T : Multiset ℕ // T.sum≤N ∧ ∀ t∈T,t.Prime}) : Nat.Partition N :=
    ⟨padded N T.val,by
      intro i hi
      rcases Multiset.mem_add.mp hi with hi|hi
      · exact (T.property.2 i hi).pos
      · have := Multiset.eq_of_mem_replicate hi; omega,
      by simp [padded,Nat.add_sub_of_le T.property.1]⟩
  refine ⟨f,fun _ => rfl,?_⟩
  intro A B eq
  apply Subtype.ext
  apply prime_code_injective A.property.2 B.property.2
  have same := (entropy_eq_iff hn (f A) (f B)).1 eq
  simpa only [f,padded_code] using same

end EmpiricalEntropy
