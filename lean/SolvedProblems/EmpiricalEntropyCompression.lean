module

public import SolvedProblems.EmpiricalEntropyCode

@[expose] public section
noncomputable section
namespace EmpiricalEntropy
open Multiset

def HasLarge (k t : ℕ) := ∃ p, k<p ∧ p.Prime ∧ p∣t

theorem large_unique {k t p q : ℕ} (ht : 0<t) (small : t≤k^2)
    (hp : k<p) (hq : k<q) (pp : p.Prime) (pq : q.Prime) (dp : p∣t) (dq : q∣t) : p=q := by
  by_contra ne
  have bound := Nat.le_of_dvd ht (Nat.Prime.dvd_mul_of_dvd_ne ne pp pq dp dq)
  nlinarith [Nat.mul_lt_mul_of_lt_of_le hp hq.le (show 0<q by omega)]

theorem large_simple {k t p : ℕ} (ht : 0<t) (small : t≤k^2)
    (hp : k<p) (pp : p.Prime) (d : p∣t) : t.factorization p=1 := by
  have lo := pp.factorization_pos_of_dvd ht.ne' d
  by_contra ne
  have dvd := (pp.pow_dvd_iff_le_factorization ht.ne').2 (show 2≤t.factorization p by omega)
  have bound := Nat.le_of_dvd ht dvd
  nlinarith [Nat.pow_lt_pow_left hp (by decide : 2≠0)]

/-- Contribution to the prime partition after discarding the large parts. -/
noncomputable def primeRow (k t : ℕ) : Multiset ℕ := by
  classical
  exact if h : HasLarge k t then replicate (t/h.choose) h.choose else 0

theorem row_prime (k t : ℕ) (p : ℕ) (mem : p∈primeRow k t) : p.Prime := by
  classical
  unfold primeRow at mem
  split at mem
  next h => exact (eq_of_mem_replicate mem) ▸ h.choose_spec.2.1
  next => simp at mem

theorem row_weight (k t : ℕ) : (primeRow k t).sum≤t := by
  classical
  unfold primeRow
  split
  next h => simp [Nat.div_mul_cancel h.choose_spec.2.2]
  next => simp

theorem row_exponent {k t p : ℕ} (ht : 0<t) (small : t≤k^2) (hp : k<p) (pp : p.Prime) :
    t*t.factorization p = p*(primeRow k t).count p := by
  classical
  by_cases d : p∣t
  · let h : HasLarge k t := ⟨p,hp,pp,d⟩
    have eq := large_unique ht small h.choose_spec.1 hp h.choose_spec.2.1 pp h.choose_spec.2.2 d
    simp [primeRow,h,eq,large_simple ht small hp pp d,Nat.mul_div_cancel' d]
  · rw [Nat.factorization_eq_zero_of_not_dvd d,mul_zero]
    unfold primeRow
    split
    next h =>
      have ne : p≠h.choose := fun e => d (e ▸ h.choose_spec.2.2)
      have absent : p∉replicate (t/h.choose) h.choose := fun m => ne (eq_of_mem_replicate m)
      simp [absent]
    next => simp

def compressed (k : ℕ) (T : Multiset ℕ) := (T.map (primeRow k)).sum

theorem compressed_prime (k : ℕ) (T : Multiset ℕ) (p : ℕ) (mem : p∈compressed k T) : p.Prime := by
  induction T using Multiset.induction with
  | empty => simp [compressed] at mem
  | cons t T ih =>
    rw [show compressed k (t::ₘT)=primeRow k t+compressed k T by simp [compressed]] at mem
    exact (mem_add.mp mem).elim (row_prime k t p) ih

theorem compressed_weight (k : ℕ) (T : Multiset ℕ) : (compressed k T).sum≤T.sum := by
  induction T using Multiset.induction with
  | empty => simp [compressed]
  | cons t T ih =>
    simpa [compressed] using Nat.add_le_add (row_weight k t) ih

theorem compressed_exponent {k p : ℕ} (hp : k<p) (pp : p.Prime) (T : Multiset ℕ)
    (bound : ∀ t∈T, 0<t ∧ t≤k^2) : exponent T p=p*(compressed k T).count p := by
  induction T using Multiset.induction with
  | empty => simp [compressed,exponent]
  | cons t T ih =>
    have b := bound t (mem_cons_self ..)
    have rest :=  ih (fun a ha => bound a (mem_cons_of_mem ha))
    have part := row_exponent b.1 b.2 hp pp
    simpa [compressed,exponent,Nat.mul_add] using congrArg₂ (·+·) part rest

theorem exponent_le_square (T : Multiset ℕ) (p : ℕ) : exponent T p≤T.sum^2 := by
  induction T using Multiset.induction with
  | empty => simp [exponent]
  | cons t T ih =>
    have base : t.factorization p ≤ t := by
      by_cases pp : p.Prime
      · have := Nat.mul_factorization_le (n:=t) (p:=p)
        have le := Nat.mul_le_mul_right (t.factorization p) pp.one_le
        omega
      · simp [Nat.factorization_eq_zero_of_not_prime t pp]
    rw [show exponent (t::ₘT) p=t*t.factorization p+exponent T p by simp [exponent],sum_cons]
    calc
      _ ≤ t^2+T.sum^2 := Nat.add_le_add (by simpa [pow_two] using Nat.mul_le_mul_left t base) ih
      _ ≤ _ := by nlinarith [Nat.zero_le (t*T.sum)]

def largeParts (k : ℕ) (T : Multiset ℕ) := T.filter (fun t => k^2<t)
def smallParts (k : ℕ) (T : Multiset ℕ) := T.filter (fun t => t≤k^2)

theorem split_parts (k : ℕ) (T : Multiset ℕ) : largeParts k T + smallParts k T=T := by
  simpa [largeParts,smallParts] using T.filter_add_not (fun t => k^2<t)

theorem large_card {k N : ℕ} (T : Multiset ℕ) (sum : T.sum≤N) (root : N≤k^3) (pos : 0<k) :
    (largeParts k T).card≤k := by
  have est (U : Multiset ℕ) (h : ∀ t∈U, k^2≤t) : k^2*U.card≤U.sum := by
    induction U using Multiset.induction with
    | empty => simp
    | cons t U ih =>
      have le := h t (mem_cons_self ..)
      have rest := ih (fun a ha => h a (mem_cons_of_mem ha))
      simpa only [card_cons,sum_cons,Nat.mul_add,Nat.mul_one,add_comm _ (k^2)] using Nat.add_le_add le rest
  have le := est (largeParts k T) (fun _ h => (mem_filter.mp h).2.le)
  have eq := congrArg Multiset.sum (split_parts k T)
  rw [sum_add] at eq
  have cap : k^2*(largeParts k T).card≤k^2*k := calc
    _ ≤ (largeParts k T).sum := le
    _ ≤ T.sum := eq ▸ Nat.le_add_right _ _
    _ ≤ k^3 := sum.trans root
    _ = _ := pow_succ _ _
  exact Nat.le_of_mul_le_mul_left cap (by positivity)

theorem exponent_add (T U : Multiset ℕ) (p : ℕ) : exponent (T+U) p=exponent T p+exponent U p := by simp [exponent]

/-- The three records reconstruct the integer entropy code: large parts,
small-prime exponents of the residue, and one bounded-weight prime partition. -/
theorem records_determine {k : ℕ} {T U : Multiset ℕ} (pt : ∀ t∈T,0<t) (pu : ∀ t∈U,0<t)
    (big : largeParts k T=largeParts k U)
    (low : ∀ p≤k, exponent (smallParts k T) p=exponent (smallParts k U) p)
    (high : compressed k (smallParts k T)=compressed k (smallParts k U)) :
    code T=code U := by
  have bound {P : Multiset ℕ} (pos : ∀ t∈P,0<t) : ∀ t∈smallParts k P,0<t ∧ t≤k^2 :=
    fun t h => ⟨pos t (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have eq : (code T).factorization=(code U).factorization := by
    ext p
    by_cases pp : p.Prime
    · rw [code_exponent,code_exponent,←split_parts k T,←split_parts k U,exponent_add,exponent_add]
      congr 1
      · rw [big]
      · by_cases le : p≤k
        · exact low p le
        · rw [compressed_exponent (by omega) pp _ (bound pt),compressed_exponent (by omega) pp _ (bound pu),high]
    · simp [Nat.factorization_eq_zero_of_not_prime _ pp]
  calc
    code T = (code T).factorization.prod (· ^ ·) := (Nat.prod_factorization_pow_eq_self (code_pos T).ne').symm
    _ = _ := eq ▸ Nat.prod_factorization_pow_eq_self (code_pos U).ne'

end EmpiricalEntropy
