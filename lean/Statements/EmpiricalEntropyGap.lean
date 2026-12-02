module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Algebra.Order.Floor.Semiring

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

namespace EmpiricalEntropy
open Multiset

/-- Prime partitions of any weight between zero and N, including the empty one. -/
abbrev PrimePart (N : ℕ) := Σ w : Fin (N+1), {P : Nat.Partition w.val // ∀ t∈P.parts,t.Prime}

noncomputable instance (N : ℕ) : Fintype (PrimePart N) := by
  classical
  dsimp [PrimePart]
  infer_instance

def Q (N : ℕ) := Fintype.card (PrimePart N)

noncomputable def spectrum (N : ℕ) : Finset ℝ := by
  classical
  exact Finset.univ.image (@entropy N)

def sigma (N : ℕ) := (spectrum N).card

theorem spectrum_mem (N : ℕ) (x : ℝ) : x∈spectrum N ↔ ∃ P : Nat.Partition N, entropy P=x := by
  classical
  simp [spectrum]

def asPrimePart (N : ℕ) (T : Multiset ℕ) (weight : T.sum≤N) (prime : ∀ t∈T,t.Prime) : PrimePart N :=
  ⟨⟨T.sum,by omega⟩,⟨⟨T,fun h => (prime _ h).pos,rfl⟩,prime⟩⟩

theorem primePart_ext {N : ℕ} {p q : PrimePart N} (h : p.2.val.parts=q.2.val.parts) : p=q := by
  obtain ⟨⟨a,ha⟩,⟨⟨P,pp,ps⟩,pr⟩⟩ := p
  obtain ⟨⟨b,hb⟩,⟨⟨T,tp,ts⟩,tr⟩⟩ := q
  change P=T at h; subst T
  obtain rfl := ps.symm.trans ts
  rfl

theorem prime_lower (N : ℕ) (hn : 0<N) : Q N ≤ sigma N := by
  classical
  obtain ⟨pad,_,inject⟩ := prime_padding N hn
  let old (p : PrimePart N) : {T : Multiset ℕ // T.sum≤N ∧ ∀ t∈T,t.Prime} :=
    ⟨p.2.val.parts,by rw [p.2.val.parts_sum]; exact Nat.le_of_lt_succ p.1.isLt,p.2.property⟩
  let f (p : PrimePart N) : spectrum N := ⟨entropy (pad (old p)),(spectrum_mem ..).2 ⟨_,rfl⟩⟩
  have inj : Function.Injective f := fun _ _ eq =>
    primePart_ext (congrArg Subtype.val (inject (congrArg Subtype.val eq)))
  simpa [Q,sigma] using Fintype.card_le_of_injective f inj

def readLarge {N : ℕ} : (k : ℕ) → (Fin k → Fin (N+1)) → Multiset ℕ
  | 0,_ => 0
  | k+1,f => (if f 0=0 then 0 else {((f 0).val)}) + readLarge k (fun i => f i.succ)

theorem read_empty (N k : ℕ) : readLarge k (fun _ => (0:Fin (N+1)))=0 := by
  induction k with
  | zero => rfl
  | succ k h => simp [readLarge,h]

theorem represent_large {N : ℕ} (k : ℕ) (T : Multiset ℕ) (h : T.card≤k)
    (bounds : ∀ t∈T, 0<t ∧ t≤N) : ∃ f : Fin k → Fin (N+1), readLarge k f=T := by
  induction k generalizing T with
  | zero =>
    have e := Multiset.card_eq_zero.mp (by omega : T.card=0)
    exact ⟨fun _ => 0,e.symm⟩
  | succ k ih =>
    induction T using Multiset.induction with
    | empty => exact ⟨fun _ => 0,read_empty ..⟩
    | cons t T _ =>
      have ts := bounds t (mem_cons_self ..)
      have hc : T.card≤k := by simpa using h
      obtain ⟨tail,htail⟩ := ih T hc (fun x hx => bounds x (mem_cons_of_mem hx))
      let x : Fin (N+1) := ⟨t,by omega⟩
      have nx : x≠0 := fun e => ts.1.ne' (congrArg Fin.val e)
      refine ⟨Fin.cons x tail,?_⟩
      simp [readLarge,Fin.cons_zero,Fin.cons_succ,nx,x,htail]

def Record (N k : ℕ) := (Fin k → Fin (N+1)) × (Fin (k+1) → Fin (N^2+1)) × PrimePart N

noncomputable instance (N k : ℕ) : Fintype (Record N k) := by classical unfold Record; infer_instance

theorem card_record (N k : ℕ) : Fintype.card (Record N k)=(N+1)^k*((N^2+1)^(k+1)*Q N) := by
  simp [Record,Q,Fintype.card_prod]

theorem record_upper (N k : ℕ) (hn : 0<N) (hk : 0<k) (root : N≤k^3) :
    sigma N≤(N+1)^k*((N^2+1)^(k+1)*Q N) := by
  classical
  let P (x : spectrum N) := ((spectrum_mem N x.val).1 x.property).choose
  have rep (x : spectrum N) : entropy (P x)=x.val := ((spectrum_mem ..).1 x.property).choose_spec
  let U (x : spectrum N) := (P x).parts
  have sum (x : spectrum N) : (U x).sum=N := (P x).parts_sum
  have pos (x : spectrum N) : ∀ t∈U x,0<t := fun _ h => (P x).parts_pos h
  have lrepr (x : spectrum N) := represent_large (N:=N) k (largeParts k (U x))
    (large_card _ (sum x).le root hk) (fun _ h => ⟨pos x _ (mem_filter.mp h).1,
        (P x).le_of_mem_parts (mem_filter.mp h).1⟩)
  let S (x : spectrum N) := smallParts k (U x)
  have wt (x : spectrum N) : (S x).sum≤N := by
    have h := congrArg Multiset.sum (split_parts k (U x))
    rw [sum_add,sum] at h
    change (smallParts k (U x)).sum≤N; omega
  let small (x : spectrum N) (i : Fin (k+1)) : Fin (N^2+1) :=
    ⟨exponent (S x) i,(exponent_le_square (S x) i).trans_lt
      (Nat.lt_succ_of_le (Nat.pow_le_pow_left (wt x) _))⟩
  let high (x : spectrum N) := asPrimePart N (compressed k (S x))
    ((compressed_weight ..).trans (wt x)) (compressed_prime k (S x))
  let f (x : spectrum N) : Record N k := ⟨(lrepr x).choose,small x,high x⟩
  have inj : Function.Injective f := by
    intro a b eq
    have big := congrArg (fun r : Record N k => readLarge k r.1) eq
    change readLarge k (lrepr a).choose=readLarge k (lrepr b).choose at big
    rw [(lrepr a).choose_spec,(lrepr b).choose_spec] at big
    have low (p : ℕ) (pk : p≤k) := congrArg (fun r : Record N k => (r.2.1 ⟨p,by omega⟩).val) eq
    have hp := congrArg (fun r : Record N k => r.2.2.2.val.parts) eq
    have codeEq := records_determine (pos a) (pos b) big low hp
    have e := (entropy_eq_iff hn (P a) (P b)).2 codeEq
    exact Subtype.ext ((rep a).symm.trans (e.trans (rep b)))
  simpa [sigma,card_record] using Fintype.card_le_of_injective f inj

end EmpiricalEntropy

namespace EmpiricalEntropy
open Filter Asymptotics

theorem positive_Q (N : ℕ) : 0<Q N := by
  let z := asPrimePart N 0 (by simp) (by simp)
  exact Fintype.card_pos_iff.mpr ⟨z⟩

/-- Explicit version of the unrestricted combinatorial encoding error in the
first theorem. Natural logs, all sample sizes at least two. -/
theorem log_gap (N : ℕ) (hn : 2≤N) :
    0 ≤ Real.log (sigma N)-Real.log (Q N) ∧
    Real.log (sigma N)-Real.log (Q N) ≤ 8 * (N:ℝ)^(1/3:ℝ) * Real.log (2*N) := by
  let y := (N:ℝ)^(1/3:ℝ)
  let k := ⌈y⌉₊
  let L := Real.log (2*N)
  have nr : (1:ℝ)≤N := by exact_mod_cast (by omega : 1≤N)
  have y1 : 1≤y := Real.one_le_rpow nr (by norm_num)
  have y3 : y^3=N := by
    dsimp [y]; rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity)]; norm_num
  have ky : y≤k := Nat.le_ceil _
  have kp : 0<k := by by_contra! le; rw [Nat.eq_zero_of_le_zero le] at ky; norm_num at ky; linarith
  have ku : (k:ℝ)<y+1 := Nat.ceil_lt_add_one (by linarith)
  have root : N≤k^3 := by
    exact_mod_cast (show (N:ℝ)≤(k:ℝ)^3 by rw [←y3]; exact pow_le_pow_left₀ (by linarith) ky 3)
  have qp : (0:ℝ)<Q N := by exact_mod_cast positive_Q N
  have lb := prime_lower N (by omega)
  have sg : (0:ℝ)<sigma N := qp.trans_le (by exact_mod_cast lb)
  refine ⟨sub_nonneg.mpr (Real.log_le_log qp (by exact_mod_cast lb)),?_⟩
  have le : (sigma N:ℝ)≤((N:ℝ)+1)^k * (((N:ℝ)^2+1)^(k+1)*(Q N:ℝ)) := by
    exact_mod_cast record_upper N k (by omega) kp root
  have log := Real.log_le_log sg le
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) qp.ne',
    Real.log_pow,Real.log_pow] at log
  have l0 : 0≤L := Real.log_nonneg (by nlinarith)
  have small : Real.log ((N:ℝ)+1) ≤ L := Real.log_le_log (by positivity) (by nlinarith)
  have big : Real.log ((N:ℝ)^2+1) ≤ 2*L := by
    calc
      _ ≤ Real.log (((2:ℝ)*N)^2) := Real.log_le_log (by positivity) (by nlinarith)
      _ = _ := by rw [Real.log_pow]; rfl
  change _ ≤ 8*y*L
  push_cast at log
  have ka : (k:ℝ)≤2*y := by linarith
  have kb : (k:ℝ)+1≤3*y := by linarith
  nlinarith [mul_le_mul_of_nonneg_left small (show 0≤(k:ℝ) by positivity),
    mul_le_mul_of_nonneg_left big (show 0≤(k:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_right ka l0,mul_le_mul_of_nonneg_right kb l0]

theorem log_gap_bigO :
    (fun N : ℕ => Real.log (sigma N)-Real.log (Q N)) =O[atTop]
      (fun N : ℕ => (N:ℝ)^(1/3:ℝ)*Real.log (2*N)) := by
  apply Asymptotics.IsBigO.of_bound (8:ℝ)
  filter_upwards [eventually_ge_atTop 2] with N hn
  have p := log_gap N hn
  rw [Real.norm_eq_abs,abs_of_nonneg p.1,Real.norm_eq_abs]
  exact p.2.trans (by rw [mul_assoc]; gcongr; exact le_abs_self _)

end EmpiricalEntropy
