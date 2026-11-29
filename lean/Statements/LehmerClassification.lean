module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Group.Equiv.TypeTags
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Nat.ModEq

@[expose] public section

section

namespace Lehmer
open Finset

/-- Zero-based ranks among the remaining entries, from left to right. -/
def Code : ℕ→Type
  | 0 => Unit
  | n+1 => Fin (n+1) × Code n

instance codeEq : (n : ℕ) → DecidableEq (Code n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n+1 => letI := codeEq n; inferInstanceAs (DecidableEq (Fin (n+1) × Code n))

instance codeFin : (n : ℕ) → Fintype (Code n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => letI := codeFin n; inferInstanceAs (Fintype (Fin (n+1) × Code n))

def decode : {n : ℕ} → Code n → Fin n→Fin n
  | 0,_ => Fin.elim0
  | n+1,c => Fin.cases c.1 (fun j => c.1.succAbove (decode c.2 j))

theorem tick_bound (n t : ℕ) : t%(n+1)<n+1 := Nat.mod_lt t (Nat.succ_pos n)

def tick (n t : ℕ) : Fin (n+1) := ⟨t%(n+1),tick_bound n t⟩

def rotate (t : ℕ) : {n : ℕ} → Code n→Code n
  | 0,c => c
  | n+1,c => (c.1+(tick n t), rotate t c.2)

theorem decode_injective {n} (c : Code n) : Function.Injective (decode c) := by
  induction n with
  | zero => exact Function.injective_of_subsingleton _
  | succ n ih =>
    intro i j h
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [decode,Fin.cases_zero,Fin.cases_succ] at h ⊢
    · exact False.elim (Fin.ne_succAbove _ _ h)
    · exact False.elim (Fin.succAbove_ne _ _ h)
    · exact congrArg Fin.succ (ih c.2 (Fin.succAbove_right_injective h))

theorem decode_bijective {n} (c : Code n) : Function.Bijective (decode c) :=
  ⟨decode_injective c,Finite.surjective_of_injective (decode_injective c)⟩

noncomputable def permutation {n} (c : Code n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (decode c) (decode_bijective c)

theorem decode_codes {n} : Function.Injective (@decode n) := by
  induction n with
  | zero => intro a b _; exact Subsingleton.elim (α := Unit) a b
  | succ n ih =>
    rintro ⟨a,c⟩ ⟨b,d⟩ h
    have ab := congrFun h 0
    change a=b at ab
    subst b
    congr 1
    apply ih; funext i
    exact Fin.succAbove_right_injective (congrFun h i.succ)

theorem code_card (n : ℕ) : Fintype.card (Code n)=n.factorial := by
  induction n with
  | zero => decide
  | succ n ih => change Fintype.card (Fin (n+1) × Code n)=_; simp [ih,Nat.factorial_succ]

theorem all_permutations {n} (p : Equiv.Perm (Fin n)) : ∃ c : Code n, permutation c=p := by
  have hin : Function.Injective (@permutation n) := fun _ _ e => decode_codes (congrArg DFunLike.coe e)
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hin,by simp [code_card,Fintype.card_perm]⟩ |>.2 p

@[simp] theorem rotate_zero {n} (c : Code n) : rotate 0 c=c := by
  induction n with
  | zero => rfl
  | succ n ih => rcases c with ⟨a,d⟩; change (a+tick n 0,rotate 0 d)=(a,d); rw [ih]; congr 1; exact add_zero a

/-- The rightmost radix-two digit is inverted, with every other digit
left unchanged. The radix-four digit prevents a rotation reaching the
original code. -/
def twist : (n : ℕ) → Code (n+4)→Code (n+4)
  | 0,c => (c.1,c.2.1,c.2.2.1+1,c.2.2.2)
  | n+1,c => (c.1,twist n c.2)

theorem twist_disjoint (n : ℕ) (c : Code (n+4)) (t : ℕ) : rotate t (twist n c)≠c := by
  induction n with
  | zero =>
    rintro h
    have e4 : c.1 + (tick 3 t) = c.1 := congrArg Prod.fst h
    have e2 : c.2.2.1+1+(tick 1 t) = c.2.2.1 := congrArg (fun w : Code 4 => w.2.2.1) h
    have f4 : (tick 3 t)=0 := add_left_cancel (e4.trans (add_zero c.1).symm)
    have f2 : (1:Fin 2)+(tick 1 t)=0 := add_left_cancel ((add_assoc _ _ _).symm.trans (e2.trans (add_zero c.2.2.1).symm))
    have a := congrArg Fin.val f4
    have b := congrArg Fin.val f2
    simp [Fin.val_add,tick] at a b
    omega
  | succ n ih => exact fun e => ih c.2 (congrArg Prod.snd e)

end Lehmer

end

section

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

end

section

namespace Lehmer
open Finset

theorem range_blocks (n : ℕ) (f : ℕ→ℕ) (h : ∀ t,f (t+n)=f t) (r : ℕ) :
    (∑ t∈range (n*r),f t) = r*(∑ t∈range n,f t) := by
  have step (j t : ℕ) : f (n*j+t)=f t := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ,show n*j+n+t=n*j+t+n by omega,h,ih]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ,Finset.sum_range_add,ih,Nat.succ_mul]
    simp only [step]

theorem rotation_period {n} (c : Code n) (t : ℕ) : rotate (t+period n) c = rotate t c := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    obtain ⟨r,hr⟩ : n+1 ∣ period (n+1) := Nat.dvd_lcm_left _ _
    obtain ⟨j,hj⟩ : period n ∣ period (n+1) := Nat.dvd_lcm_right _ _
    have hd : tick n (t+period (n+1))=tick n t := by
      apply Fin.ext
      simp [tick,hr,Nat.add_mod]
    have rep (l : ℕ) : rotate (t+period n*l) c.2 = rotate t c.2 := by
      induction l with
      | zero => simp
      | succ l ihl => rw [Nat.mul_succ, ← Nat.add_assoc,ih,ihl]
    change (c.1+_,rotate _ _)=(c.1+_,rotate _ _)
    rw [hd,hj,rep]

theorem digit_total {n} (v : Fin (n+1)→ℕ) (a b : Fin (n+1)) :
    (∑ t∈range (period (n+1)),v (a+tick n t)) =
    ∑ t∈range (period (n+1)),v (b+tick n t) := by
  obtain ⟨r,hr⟩ : n+1 ∣ period (n+1) := Nat.dvd_lcm_left _ _
  have cyc (c : Fin (n+1)) (t : ℕ) : v (c+tick n (t+(n+1)))=v (c+tick n t) := by
    have h : tick n (t+(n+1))=tick n t := by apply Fin.ext; simp [tick]
    rw [h]
  have full (c : Fin (n+1)) : (∑ t∈range (n+1),v (c+tick n t))=∑ i,v i := by
    rw [← Fin.sum_univ_eq_sum_range]
    have h (t : Fin (n+1)) : tick n t.val = t := Fin.ext (Nat.mod_eq_of_lt t.isLt)
    simp only [h]
    exact Equiv.sum_comp (Equiv.addLeft c) v
  rw [hr,range_blocks _ _ (cyc a),range_blocks _ _ (cyc b),full,full]

/-- A digit-local summand and a homomesic tail statistic have homomesic
sum, over the actual diagonal Lehmer rotation. -/
theorem additive_stat (F : (n : ℕ)→Code n→ℕ) (head : (n : ℕ)→Fin (n+1)→ℕ)
    (step : ∀ n (c : Code (n+1)), F (n+1) c = head n c.1 + F n c.2)
    (n : ℕ) (a b : Code n) :
    (∑ t∈range (period n), F n (rotate t a)) = ∑ t∈range (period n), F n (rotate t b) := by
  induction n with
  | zero => have : a=b := Subsingleton.elim (α := Unit) a b; rw [this]
  | succ n ih =>
    have split (c : Code (n+1)) (t : ℕ) : F (n+1) (rotate t c) =
        head n (c.1+tick n t)+F n (rotate t c.2) := step n (rotate t c)
    simp only [split,Finset.sum_add_distrib]
    rw [digit_total _ a.1 b.1]
    congr 1
    obtain ⟨r,hr⟩ : period n ∣ period (n+1) := Nat.dvd_lcm_right _ _
    rw [hr,range_blocks _ _ (fun i => congrArg (F n) (rotation_period a.2 i)),
      range_blocks _ _ (fun i => congrArg (F n) (rotation_period b.2 i)),ih]

end Lehmer

end

section

namespace Lehmer
open Finset

def pairShape {n} (p : Code 2) (a b : Fin n) :=
  ∀ i j : Fin 2, decode p i < decode p j ↔ ![a,b] i < ![a,b] j

instance {n} (p : Code 2) (a b : Fin n) : Decidable (pairShape p a b) := by
  unfold pairShape; infer_instance

def pairVal {n} (p : Code 2) (c : Code n) (i j : Fin n) : ℕ :=
  if i<j ∧ pairShape p (decode c i) (decode c j) then 1 else 0

def headPair {n} (p : Code 2) (d : Fin (n+1)) : ℕ :=
  ∑ x : Fin n, if pairShape p d (d.succAbove x) then 1 else 0

theorem pair_sum {n} (p : Code 2) (c : Code n) :
    occurrences p 0 c = ∑ i : Fin n, ∑ j : Fin n, pairVal p c i j := by
  unfold occurrences
  rw [card_filter,← Equiv.sum_comp (finTwoArrowEquiv (Fin n)).symm (fun J => if occurrence p 0 c J then 1 else 0),
      Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  change (if occurrence p 0 c ![a,b] then 1 else 0) = _
  have increasing : (∀ i j : Fin 2, i<j → ![a,b] i < ![a,b] j) ↔ a<b := by
    constructor
    · intro h; exact h 0 1 (by decide)
    · intro lt i j; fin_cases i <;> fin_cases j <;> simp [lt]
  have pick (i : Fin 2) : decode c (![a,b] i) = ![decode c a,decode c b] i := by fin_cases i <;> rfl
  simp only [occurrence,pairVal,bonds,Nat.zero_testBit,Bool.false_eq_true,false_implies,implies_true,and_true,
    true_and,increasing,pick,pairShape]
  split <;> simp_all

theorem omit_invariance {n} (p : Code 2) (d : Fin (n+1)) (a b : Fin n) :
    pairShape p (d.succAbove a) (d.succAbove b) ↔ pairShape p a b := by
  have pick (i : Fin 2) : ![d.succAbove a,d.succAbove b] i = d.succAbove (![a,b] i) := by
    fin_cases i <;> rfl
  simp only [pairShape,pick,(Fin.strictMono_succAbove d).lt_iff_lt]

theorem pair_step {n} (p : Code 2) (c : Code (n+1)) :
    occurrences p 0 c = headPair p c.1 + occurrences p 0 c.2 := by
  rw [pair_sum,pair_sum,Fin.sum_univ_succ]
  congr 1
  · rw [Fin.sum_univ_succ]
    simp only [pairVal,lt_irrefl,false_and,ite_false,zero_add,Fin.succ_pos,true_and,decode,Fin.cases_zero,Fin.cases_succ]
    exact Equiv.sum_comp (permutation c.2) (fun i => if pairShape p c.1 (c.1.succAbove i) then 1 else 0)
  · apply sum_congr rfl
    intro i _
    rw [Fin.sum_univ_succ]
    simp only [pairVal,Fin.not_lt_zero,false_and,ite_false,zero_add,Fin.succ_lt_succ_iff,decode,Fin.cases_succ,omit_invariance]

theorem classical_pairs (p : Code 2) : homomesic (k := 2) p 0 := by
  intro n a b
  exact additive_stat (fun _ c => occurrences p 0 c) (fun _ d => headPair p d) (fun _ c => pair_step p c) n a b

end Lehmer

end

section

namespace Lehmer
open Finset

def balanced {n} (f : Code n→ℕ) := ∀ a b : Code n,
  (∑ t∈range (period n),f (rotate t a)) = ∑ t∈range (period n),f (rotate t b)

theorem balanced_const {n} (k : ℕ) : balanced (n := n) (fun _ => k) := by intro a b; rfl

theorem balanced_add {n} {f g : Code n→ℕ} (hf : balanced (n := n) f) (hg : balanced (n := n) g) :
    balanced (n := n) (fun c => f c+g c) := by
  intro a b; simp only [sum_add_distrib,hf a b,hg a b]

theorem balanced_tail {n} {f : Code n→ℕ} (h : balanced (n := n) f) :
    balanced (n := n+1) (fun c => f c.2) := by
  intro a b
  change (∑ t∈range (period (n+1)),f (rotate t a.2)) = ∑ t∈range (period (n+1)),f (rotate t b.2)
  obtain ⟨r,hr⟩ : period n ∣ period (n+1) := Nat.dvd_lcm_right _ _
  rw [hr,range_blocks _ _ (fun t => congrArg f (rotation_period a.2 t)),
    range_blocks _ _ (fun t => congrArg f (rotation_period b.2 t)),h]

theorem shift_invariant (p : ℕ) (f : ℕ→ℕ) (h : ∀ t,f (t+p)=f t) (s : ℕ) :
    (∑ t∈range p,f (t+s)) = ∑ t∈range p,f t := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h1 := Finset.sum_range_succ (fun t => f (t+s)) p
    have h2 := Finset.sum_range_succ' (fun t => f (t+s)) p
    simp only [ih,Nat.zero_add] at h1 h2
    have last : f (p+s)=f s := Nat.add_comm p s ▸ h s
    have eq (t : ℕ) : t+1+s=t+(s+1) := by omega
    simp only [eq,last] at h1 h2
    omega

theorem tick_add (n a b : ℕ) : tick n (a+b)=tick n a + tick n b := by
  apply Fin.ext
  exact Nat.add_mod _ _ _

theorem phase_pair (n : ℕ) (a b : Code (n+2)) : ∃ t : ℕ,
    a.1+tick (n+1) t=b.1 ∧ a.2.1+tick n t=b.2.1 := by
  have co : (n+2).Coprime (n+1) := by
    change (n+1+1).Coprime (n+1)
    rw [Nat.coprime_self_add_left]; simp
  let d := b.1-a.1
  let e := b.2.1-a.2.1
  let t := Nat.chineseRemainder co d.val e.val
  have h₁ : tick (n+1) t.val = d := Fin.ext (t.2.1.trans (Nat.mod_eq_of_lt d.isLt))
  have h₂ : tick n t.val = e := Fin.ext (t.2.2.trans (Nat.mod_eq_of_lt e.isLt))
  refine ⟨t,?_,?_⟩
  · rw [h₁]; simp [d]
  · rw [h₂]; simp [e]

theorem balanced_pair {n} (v : Fin (n+2)→Fin (n+1)→ℕ) :
    balanced (n := n+2) (fun c => v c.1 c.2.1) := by
  intro a b
  let f (t : ℕ) := v (rotate t a).1 (rotate t a).2.1
  obtain ⟨j,h₁,h₂⟩ := phase_pair n a b
  have cyc (t : ℕ) : f (t+period (n+2))=f t := by simp [f,rotation_period]
  have eq (t : ℕ) : v (rotate t b).1 (rotate t b).2.1 = f (t+j) := by
    change v (b.1+_) (b.2.1+_) = v (a.1+tick _ (t+j)) (a.2.1+tick _ (t+j))
    rw [Nat.add_comm t j,tick_add,tick_add,← add_assoc,← add_assoc,h₁,h₂]
  simp only [eq]
  exact (shift_invariant _ f cyc j).symm

end Lehmer

end

section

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

end

section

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

end

section

namespace Lehmer
open Finset
abbrev Trip (n : ℕ) := Fin (n+3) × Fin (n+2) × Fin (n+1)

def shift {n} (t : ℕ) (u : Trip n) : Trip n :=
  (u.1+tick _ t,u.2.1+tick _ t,u.2.2+tick _ t)

def getTrip {n} (u : Code (n+3)) : Trip n := (u.1,u.2.1,u.2.2.1)

theorem get_rotate {n} (c : Code (n+3)) (t : ℕ) : getTrip (rotate t c) = shift t (getTrip c) := rfl

theorem shift_comp {n} (u : Trip n) (a b : ℕ) : shift (a+b) u=shift b (shift a u) := by
  simp [shift,tick_add,add_assoc]

theorem mod_of_eq {n} (a b d : Fin (n+1)) (h : a+d=b) :
    a.val+d.val ≡ b.val [MOD n+1] := by
  change _%(n+1)=b.val%(n+1)
  simpa [Fin.val_add,Nat.mod_eq_of_lt b.isLt] using congrArg Fin.val h

def parity {n} (u : Trip n) := (u.1.val+u.2.2.val)%2

theorem phase_trip {n} (a b : Trip n)
    (compat : 2∣n+1 → parity a=parity b) : ∃ t : ℕ, shift t a=b := by
  let d : Fin (n+3) := b.1-a.1
  let e : Fin (n+2) := b.2.1-a.2.1
  let f : Fin (n+1) := b.2.2-a.2.2
  let g := (n+3).gcd (n+1)
  have h₁ : a.1+d=b.1 := by simp [d]
  have h₂ : a.2.1+e=b.2.1 := by simp [e]
  have h₃ : a.2.2+f=b.2.2 := by simp [f]
  have ga : g∣n+3 := Nat.gcd_dvd_left _ _
  have gc : g∣n+1 := Nat.gcd_dvd_right _ _
  have g2 : g∣2 := by simpa using Nat.dvd_sub ga gc
  have gpos : 0<g := Nat.gcd_pos_of_pos_left _ (by omega)
  have same : d.val≡f.val [MOD (n+3).gcd (n+1)] := by
    change d.val≡f.val [MOD g]
    have le := Nat.le_of_dvd (by decide : 0<2) g2
    by_cases eq : g=1
    · simp [eq,Nat.modEq_one]
    have two : g=2 := by omega
    have od := (mod_of_eq a.1 b.1 d h₁).of_dvd ga
    have of' := (mod_of_eq a.2.2 b.2.2 f h₃).of_dvd gc
    have q := compat (by simpa [two] using gc)
    unfold Nat.ModEq at od of' ⊢
    unfold parity at q
    rw [two] at od of' ⊢
    omega
  let t := Nat.chineseRemainder' same
  let L := (n+3).lcm (n+1)
  have rel1 : (n+2).Coprime (n+3) := by change (n+2).Coprime (n+2+1); rw [Nat.coprime_self_add_right]; simp
  have rel2 : (n+2).Coprime (n+1) := by change (n+1+1).Coprime (n+1); rw [Nat.coprime_self_add_left]; simp
  have co : (n+2).Coprime L := Nat.Coprime.of_dvd_right (Nat.lcm_dvd_mul ..) (rel1.mul_right rel2)
  let z := Nat.chineseRemainder co e.val t.val
  have zd : z.val≡d.val [MOD n+3] := ((z.2.2).of_dvd (Nat.dvd_lcm_left _ _)).trans t.2.1
  have zf : z.val≡f.val [MOD n+1] := ((z.2.2).of_dvd (Nat.dvd_lcm_right _ _)).trans t.2.2
  have eqd : tick (n+2) z.val=d := Fin.ext (zd.trans (Nat.mod_eq_of_lt d.isLt))
  have eqe : tick (n+1) z.val=e := Fin.ext (z.2.1.trans (Nat.mod_eq_of_lt e.isLt))
  have eqf : tick n z.val=f := Fin.ext (zf.trans (Nat.mod_eq_of_lt f.isLt))
  exact ⟨z,by simp [shift,eqd,eqe,eqf,h₁,h₂,h₃]⟩

theorem same_parity_shift {n} (a : Trip n) (t : ℕ) (even : 2∣n+1) : parity (shift t a)=parity a := by
  have e3 : 2∣n+3 := by omega
  have v₁ := (mod_of_eq a.1 _ (tick (n+2) t) rfl).of_dvd e3
  have v₂ := (mod_of_eq a.2.2 _ (tick n t) rfl).of_dvd even
  have hd : t%(n+3)≡t [MOD 2] := (Nat.mod_modEq _ _).of_dvd e3
  have hf : t%(n+1)≡t [MOD 2] := (Nat.mod_modEq _ _).of_dvd even
  have arithmetic (a c A C x y t : ℕ) (ha : a+x≡A [MOD 2]) (hc : c+y≡C [MOD 2])
      (hx : x≡t [MOD 2]) (hy : y≡t [MOD 2]) : (A+C)%2=(a+c)%2 := by
    unfold Nat.ModEq at *; omega
  exact arithmetic _ _ _ _ _ _ _ v₁ v₂ hd hf

end Lehmer

end

section

namespace Lehmer
open Finset
def filler : (n : ℕ)→Code n
  | 0 => ()
  | n+1 => (0,filler n)

def tripSum {n} (f : Trip n→ℕ) (a : Trip n) := ∑ t∈range (period (n+3)), f (shift t a)

theorem shift_cyclic {n} (a : Trip n) (t : ℕ) : shift (t+period (n+3)) a=shift t a := by
  let c : Code (n+3) := (a.1,a.2.1,a.2.2,filler n)
  exact congrArg (getTrip (n := n)) (rotation_period c t)

theorem score_on_class {n} (f : Trip n→ℕ) (a b : Trip n)
    (same : 2∣n+1 → parity a=parity b) : tripSum f a=tripSum f b := by
  obtain ⟨j,h⟩ := phase_trip a b same
  subst b
  unfold tripSum
  simp only [← shift_comp]
  simp_rw [Nat.add_comm j]
  exact (shift_invariant _ (fun t => f (shift t a)) (fun t => congrArg f (shift_cyclic a t)) j).symm

def slide {n} (t : ℕ) : Trip n ≃ Trip n :=
  (Equiv.addRight (tick (n+2) t)).prodCongr
    ((Equiv.addRight (tick (n+1) t)).prodCongr (Equiv.addRight (tick n t)))

abbrev Fiber {n} (a : Trip n) := {u : Trip n // parity u=parity a}

theorem fiber_total {n} (f : Trip n→ℕ) (a : Trip n) (even : 2∣n+1) :
    Fintype.card (Fiber a)*tripSum f a = period (n+3)*(∑ v : Fiber a, f v.val) := by
  have stable (t : ℕ) : (∑ u : Fiber a, f (shift t u.val))=∑ u : Fiber a, f u.val := by
    let E : Fiber a ≃ Fiber a := Equiv.subtypeEquiv (slide t) (fun u => by
      change parity u=parity a ↔ parity (shift t u)=parity a
      rw [same_parity_shift _ _ even])
    exact Equiv.sum_comp E (fun u => f u.val)
  calc
    _ = ∑ u : Fiber a, tripSum f u.val := by
      have same (u : Fiber a) := score_on_class f u.val a (fun _ => u.2)
      simp [same]
    _ = ∑ t∈range (period (n+3)), ∑ u : Fiber a, f (shift t u.val) := by unfold tripSum; rw [Finset.sum_comm]
    _ = _ := by simp [stable]

/-- A parity-switching bijection preserving the event equates the two
possible orbital averages; this also handles the coprime case. -/
theorem balanced_trip {n} (f : Trip n→ℕ)
    (switch : 2∣n+1 → ∃ T : Trip n ≃ Trip n,
        (∀ u, parity (T u)≠parity u) ∧ (∀ u, f (T u)=f u)) :
    balanced (n := n+3) (fun c => f (getTrip c)) := by
  intro c d
  let a := getTrip c
  let b := getTrip d
  change tripSum f a=tripSum f b
  by_cases e : 2∣n+1
  · by_cases eq : parity a=parity b
    · exact score_on_class f a b (fun _ => eq)
    obtain ⟨T,flip,pres⟩ := switch e
    let E : Fiber a≃Fiber b := Equiv.subtypeEquiv T (fun u => by
      have h := flip u
      unfold parity at eq h ⊢
      omega)
    have card := Fintype.card_congr E
    have event : (∑ u : Fiber a, f u.val)=∑ u : Fiber b, f u.val := by
      rw [← Equiv.sum_comp E (fun u => f u.val)]
      exact sum_congr rfl (fun i _ => (pres i.val).symm)
    have h := fiber_total f a e
    rw [event,← fiber_total f b e,← card] at h
    letI : Nonempty (Fiber a) := ⟨a,rfl⟩
    exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos h
  · exact score_on_class f a b (fun eq => False.elim (e eq))

end Lehmer

end

section

namespace Lehmer

/-- Exchange 0 with 1, 2 with 3, and so on in an even-size radix. -/
def adjacentSwap {m : ℕ} (even : 2∣m) (i : Fin m) : Fin m :=
  ⟨if i.val%2=0 then i.val+1 else i.val-1,by have := i.isLt; split <;> omega⟩

theorem swap_invol {m} (h : 2∣m) (i : Fin m) : adjacentSwap h (adjacentSwap h i)=i := by
  apply Fin.ext; simp only [adjacentSwap]
  split <;> split <;> omega

theorem swap_parity {m} (h : 2∣m) (i : Fin m) :
    (adjacentSwap h i).val%2 ≠ i.val%2 := by
  simp only [adjacentSwap]; split <;> omega

def toggle {n} (even : 2∣n+1) (a : Trip n) : Trip n :=
  if a.2.1.val%2=1 then (adjacentSwap (by omega : 2∣n+3) a.1,a.2.1,a.2.2)
  else (a.1,a.2.1,adjacentSwap even a.2.2)

theorem toggle_invol {n} (even : 2∣n+1) (a : Trip n) : toggle even (toggle even a)=a := by
  by_cases b : a.2.1.val%2=1 <;> simp [toggle,b,swap_invol]

theorem toggle_parity {n} (even : 2∣n+1) (a : Trip n) : parity (toggle even a)≠parity a := by
  have hi := swap_parity (by omega : 2∣n+3) a.1
  have hj := swap_parity even a.2.2
  by_cases b : a.2.1.val%2=1 <;> simp only [toggle,b,ite_true,ite_false,parity] <;> omega

def rising {n} (a : Trip n) := a.1.val≤a.2.1.val ∧ a.2.1.val≤a.2.2.val
def falling {n} (a : Trip n) := a.2.1.val<a.1.val ∧ a.2.2.val<a.2.1.val

theorem toggle_slopes {n} (even : 2∣n+1) (a : Trip n) :
    (rising (toggle even a) ↔ rising a) ∧ (falling (toggle even a) ↔ falling a) := by
  by_cases e : a.2.1.val%2=1 <;> simp only [toggle,e,ite_true,ite_false,rising,falling,adjacentSwap] <;>
    split <;> omega

def event (inc : Bool) {n} (a : Trip n) : ℕ :=
  if inc then (if a.1.val≤a.2.1.val ∧ a.2.1.val≤a.2.2.val then 1 else 0)
  else if a.2.1.val<a.1.val ∧ a.2.2.val<a.2.1.val then 1 else 0

theorem balanced_monotone {n} (inc : Bool) : balanced (n := n+3) (fun c => event inc (getTrip c)) := by
  apply balanced_trip
  intro even
  let e : Trip n ≃ Trip n := ⟨toggle even,toggle even,toggle_invol even,toggle_invol even⟩
  refine ⟨e,toggle_parity even,?_⟩
  intro x
  change event inc (toggle even x) = _
  have ⟨hr,hf⟩ := toggle_slopes even x
  unfold rising at hr
  unfold falling at hf
  cases inc <;> simp only [event,hr,hf]

end Lehmer

end

section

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

end

section

namespace Lehmer
open Finset

theorem singleton (p : Code 1) (m : ℕ) : homomesic (k := 1) p m := by
  intro n a b
  have eq (w v : Code n) (J : Fin 1→Fin n) : occurrence p m w J ↔ occurrence p m v J := by
    have h (z : Code n) (i j : Fin 1) :
        decode p i < decode p j ↔ decode z (J i) < decode z (J j) := by
      obtain rfl : i=j := Subsingleton.elim _ _
      simp
    simp [occurrence,h]
  apply sum_congr rfl; intro t _
  unfold occurrences
  congr 1; ext J
  simpa only [mem_filter,mem_univ,true_and] using eq (rotate t a) (rotate t b) J

theorem positive_pair (p : Code 2) {m : ℕ} (h : m∈([0,1,2,3,6,7]:List ℕ)) : homomesic (k := 2) p m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact classical_pairs p
  · exact anchored_pairs p
  all_goals apply bonded_pairs p <;> decide

theorem positive_triple (p : Code 3) {m : ℕ}
    (h : m∈([2,3,14,15]:List ℕ) ∨
       (m∈([6,7]:List ℕ) ∧ (p=(0,0,0,()) ∨ p=(2,1,0,())))) : homomesic (k := 3) p m := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|⟨hm,hp⟩
  · rcases h with rfl|rfl|rfl|rfl <;> apply first_pair_triples p <;> decide
  · rcases hp with rfl|rfl
    · rcases hm with rfl|rfl <;> apply monotone_triples true <;> decide
    · rcases hm with rfl|rfl <;> apply monotone_triples false <;> decide

end Lehmer

end

section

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

end

section

namespace Lehmer

/-- The explicit one-line words in a rotation period, in time order. -/
def orbitWords {n} (c : Code n) : List (List ℕ) :=
  List.ofFn fun i : Fin (period n) => List.ofFn fun j => (decode (rotate i c) j).val

def wordPair {n : ℕ} (p : Code 2) (m : ℕ) (w : List ℕ) : ℕ :=
  visit n fun i => visit n fun j =>
    if i<j ∧ pairBonds m i j ∧ rel (decode p 0) (decode p 1) w[i.val]! w[j.val]! then 1 else 0

def wordTriple {n : ℕ} (p : Code 3) (m : ℕ) (w : List ℕ) : ℕ :=
  visit n fun i => visit n fun j => if i<j then visit n fun k =>
    if j<k ∧ tripleBonds m i j k ∧ (rel (decode p 0) (decode p 1) w[i.val]! w[j.val]! &&
      rel (decode p 0) (decode p 2) w[i.val]! w[k.val]! &&
      rel (decode p 1) (decode p 2) w[j.val]! w[k.val]!) then 1 else 0
    else 0

theorem at_literal {n} (w : Fin n → ℕ) (i : Fin n) : (List.ofFn w)[i.val]! = (w i) := by
  have h : i.val<(List.ofFn w).length := by simpa using i.isLt
  simp [h]

theorem score_on_words_pair {n} (p : Code 2) (m : ℕ) (c : Code n) :
    score p m c = ((orbitWords c).map (wordPair (n := n) p m)).sum := by
  rw [score_pair]
  unfold orbitWords orbitScan
  rw [List.map_ofFn,List.sum_ofFn,←sum_visit]
  congr 1; funext i
  simp only [Function.comp_apply,scan2,wordPair,at_literal]

theorem score_on_words_triple {n} (p : Code 3) (m : ℕ) (c : Code n) :
    score p m c = ((orbitWords c).map (wordTriple (n := n) p m)).sum := by
  rw [score_triple]
  unfold orbitWords orbitScan
  rw [List.map_ofFn,List.sum_ofFn,←sum_visit]
  congr 1; funext i
  simp only [Function.comp_apply,scan3,wordTriple,at_literal]

end Lehmer

end

section

namespace Lehmer
open Finset

def zeroCode : (n : ℕ)→Code n
  | 0 => ()
  | n+1 => (0,zeroCode n)

def word000000 : List (List ℕ) := [
  [0,1,2,3,4,5],
  [1,2,3,4,5,0],
  [2,3,4,5,0,1],
  [3,4,5,0,2,1],
  [4,5,0,2,1,3],
  [5,0,2,4,3,1],
  [0,2,4,1,3,5],
  [1,3,5,2,4,0],
  [2,4,0,5,1,3],
  [3,5,1,0,4,2],
  [4,0,3,2,1,5],
  [5,1,4,3,2,0],
  [0,3,1,2,4,5],
  [1,4,2,3,5,0],
  [2,5,3,4,0,1],
  [3,0,5,1,4,2],
  [4,1,0,3,2,5],
  [5,2,1,4,3,0],
  [0,4,3,1,2,5],
  [1,5,4,2,3,0],
  [2,0,1,5,3,4],
  [3,1,2,0,5,4],
  [4,2,3,1,0,5],
  [5,3,4,2,1,0],
  [0,5,1,2,3,4],
  [1,0,3,4,5,2],
  [2,1,4,5,0,3],
  [3,2,5,0,4,1],
  [4,3,0,2,1,5],
  [5,4,1,3,2,0],
  [0,1,4,2,3,5],
  [1,2,5,3,4,0],
  [2,3,0,5,1,4],
  [3,4,1,0,5,2],
  [4,5,2,1,0,3],
  [5,0,4,3,2,1],
  [0,2,1,3,4,5],
  [1,3,2,4,5,0],
  [2,4,3,5,0,1],
  [3,5,4,0,2,1],
  [4,0,1,3,2,5],
  [5,1,2,4,3,0],
  [0,3,4,1,2,5],
  [1,4,5,2,3,0],
  [2,5,0,4,1,3],
  [3,0,2,1,5,4],
  [4,1,3,2,0,5],
  [5,2,4,3,1,0],
  [0,4,1,2,3,5],
  [1,5,2,3,4,0],
  [2,0,4,5,1,3],
  [3,1,5,0,4,2],
  [4,2,0,3,1,5],
  [5,3,1,4,2,0],
  [0,5,3,1,2,4],
  [1,0,5,3,4,2],
  [2,1,0,5,3,4],
  [3,2,1,0,5,4],
  [4,3,2,1,0,5],
  [5,4,3,2,1,0]]

theorem orbit_word000000 : orbitWords (n := 6) (zeroCode 6) = word000000 := by decide

def word000100 : List (List ℕ) := [
  [0,1,2,4,3,5],
  [1,2,3,5,4,0],
  [2,3,4,0,1,5],
  [3,4,5,1,2,0],
  [4,5,0,3,1,2],
  [5,0,2,1,4,3],
  [0,2,4,3,1,5],
  [1,3,5,4,2,0],
  [2,4,0,1,3,5],
  [3,5,1,2,4,0],
  [4,0,3,5,1,2],
  [5,1,4,0,3,2],
  [0,3,1,4,2,5],
  [1,4,2,5,3,0],
  [2,5,3,0,1,4],
  [3,0,5,2,4,1],
  [4,1,0,5,2,3],
  [5,2,1,0,4,3],
  [0,4,3,2,1,5],
  [1,5,4,3,2,0],
  [2,0,1,3,4,5],
  [3,1,2,4,5,0],
  [4,2,3,5,0,1],
  [5,3,4,0,2,1],
  [0,5,1,3,2,4],
  [1,0,3,5,4,2],
  [2,1,4,0,3,5],
  [3,2,5,1,4,0],
  [4,3,0,5,1,2],
  [5,4,1,0,3,2],
  [0,1,4,3,2,5],
  [1,2,5,4,3,0],
  [2,3,0,1,4,5],
  [3,4,1,2,5,0],
  [4,5,2,3,0,1],
  [5,0,4,1,3,2],
  [0,2,1,4,3,5],
  [1,3,2,5,4,0],
  [2,4,3,0,1,5],
  [3,5,4,1,2,0],
  [4,0,1,5,2,3],
  [5,1,2,0,4,3],
  [0,3,4,2,1,5],
  [1,4,5,3,2,0],
  [2,5,0,1,3,4],
  [3,0,2,4,5,1],
  [4,1,3,5,0,2],
  [5,2,4,0,3,1],
  [0,4,1,3,2,5],
  [1,5,2,4,3,0],
  [2,0,4,1,3,5],
  [3,1,5,2,4,0],
  [4,2,0,5,1,3],
  [5,3,1,0,4,2],
  [0,5,3,2,1,4],
  [1,0,5,4,3,2],
  [2,1,0,3,4,5],
  [3,2,1,4,5,0],
  [4,3,2,5,0,1],
  [5,4,3,0,2,1]]

theorem orbit_word000100 : orbitWords (n := 6) (0,0,0,1,0,0,()) = word000100 := by decide

def word0000 : List (List ℕ) := [
  [0,1,2,3],
  [1,2,3,0],
  [2,3,0,1],
  [3,0,2,1],
  [0,2,1,3],
  [1,3,2,0],
  [2,0,1,3],
  [3,1,2,0],
  [0,3,1,2],
  [1,0,3,2],
  [2,1,0,3],
  [3,2,1,0]]

theorem orbit_word0000 : orbitWords (n := 4) (zeroCode 4) = word0000 := by decide

def word0010 : List (List ℕ) := [
  [0,1,3,2],
  [1,2,0,3],
  [2,3,1,0],
  [3,0,1,2],
  [0,2,3,1],
  [1,3,0,2],
  [2,0,3,1],
  [3,1,0,2],
  [0,3,2,1],
  [1,0,2,3],
  [2,1,3,0],
  [3,2,0,1]]

theorem orbit_word0010 : orbitWords (n := 4) (0,0,1,0,()) = word0010 := by decide

def word00000 : List (List ℕ) := [
  [0,1,2,3,4],
  [1,2,3,4,0],
  [2,3,4,0,1],
  [3,4,0,2,1],
  [4,0,2,1,3],
  [0,2,4,3,1],
  [1,3,0,2,4],
  [2,4,1,3,0],
  [3,0,4,1,2],
  [4,1,0,3,2],
  [0,3,2,1,4],
  [1,4,3,2,0],
  [2,0,1,3,4],
  [3,1,2,4,0],
  [4,2,3,0,1],
  [0,4,1,3,2],
  [1,0,3,2,4],
  [2,1,4,3,0],
  [3,2,0,1,4],
  [4,3,1,2,0],
  [0,1,4,2,3],
  [1,2,0,4,3],
  [2,3,1,0,4],
  [3,4,2,1,0],
  [4,0,1,2,3],
  [0,2,3,4,1],
  [1,3,4,0,2],
  [2,4,0,3,1],
  [3,0,2,1,4],
  [4,1,3,2,0],
  [0,3,1,2,4],
  [1,4,2,3,0],
  [2,0,4,1,3],
  [3,1,0,4,2],
  [4,2,1,0,3],
  [0,4,3,2,1],
  [1,0,2,3,4],
  [2,1,3,4,0],
  [3,2,4,0,1],
  [4,3,0,2,1],
  [0,1,3,2,4],
  [1,2,4,3,0],
  [2,3,0,1,4],
  [3,4,1,2,0],
  [4,0,3,1,2],
  [0,2,1,4,3],
  [1,3,2,0,4],
  [2,4,3,1,0],
  [3,0,1,2,4],
  [4,1,2,3,0],
  [0,3,4,1,2],
  [1,4,0,3,2],
  [2,0,3,1,4],
  [3,1,4,2,0],
  [4,2,0,1,3],
  [0,4,2,3,1],
  [1,0,4,2,3],
  [2,1,0,4,3],
  [3,2,1,0,4],
  [4,3,2,1,0]]

theorem orbit_word00000 : orbitWords (n := 5) (zeroCode 5) = word00000 := by decide

def word00010 : List (List ℕ) := [
  [0,1,2,4,3],
  [1,2,3,0,4],
  [2,3,4,1,0],
  [3,4,0,1,2],
  [4,0,2,3,1],
  [0,2,4,1,3],
  [1,3,0,4,2],
  [2,4,1,0,3],
  [3,0,4,2,1],
  [4,1,0,2,3],
  [0,3,2,4,1],
  [1,4,3,0,2],
  [2,0,1,4,3],
  [3,1,2,0,4],
  [4,2,3,1,0],
  [0,4,1,2,3],
  [1,0,3,4,2],
  [2,1,4,0,3],
  [3,2,0,4,1],
  [4,3,1,0,2],
  [0,1,4,3,2],
  [1,2,0,3,4],
  [2,3,1,4,0],
  [3,4,2,0,1],
  [4,0,1,3,2],
  [0,2,3,1,4],
  [1,3,4,2,0],
  [2,4,0,1,3],
  [3,0,2,4,1],
  [4,1,3,0,2],
  [0,3,1,4,2],
  [1,4,2,0,3],
  [2,0,4,3,1],
  [3,1,0,2,4],
  [4,2,1,3,0],
  [0,4,3,1,2],
  [1,0,2,4,3],
  [2,1,3,0,4],
  [3,2,4,1,0],
  [4,3,0,1,2],
  [0,1,3,4,2],
  [1,2,4,0,3],
  [2,3,0,4,1],
  [3,4,1,0,2],
  [4,0,3,2,1],
  [0,2,1,3,4],
  [1,3,2,4,0],
  [2,4,3,0,1],
  [3,0,1,4,2],
  [4,1,2,0,3],
  [0,3,4,2,1],
  [1,4,0,2,3],
  [2,0,3,4,1],
  [3,1,4,0,2],
  [4,2,0,3,1],
  [0,4,2,1,3],
  [1,0,4,3,2],
  [2,1,0,3,4],
  [3,2,1,4,0],
  [4,3,2,0,1]]

theorem orbit_word00010 : orbitWords (n := 5) (0,0,0,1,0,()) = word00010 := by decide

def word000010 : List (List ℕ) := [
  [0,1,2,3,5,4],
  [1,2,3,4,0,5],
  [2,3,4,5,1,0],
  [3,4,5,0,1,2],
  [4,5,0,2,3,1],
  [5,0,2,4,1,3],
  [0,2,4,1,5,3],
  [1,3,5,2,0,4],
  [2,4,0,5,3,1],
  [3,5,1,0,2,4],
  [4,0,3,2,5,1],
  [5,1,4,3,0,2],
  [0,3,1,2,5,4],
  [1,4,2,3,0,5],
  [2,5,3,4,1,0],
  [3,0,5,1,2,4],
  [4,1,0,3,5,2],
  [5,2,1,4,0,3],
  [0,4,3,1,5,2],
  [1,5,4,2,0,3],
  [2,0,1,5,4,3],
  [3,1,2,0,4,5],
  [4,2,3,1,5,0],
  [5,3,4,2,0,1],
  [0,5,1,2,4,3],
  [1,0,3,4,2,5],
  [2,1,4,5,3,0],
  [3,2,5,0,1,4],
  [4,3,0,2,5,1],
  [5,4,1,3,0,2],
  [0,1,4,2,5,3],
  [1,2,5,3,0,4],
  [2,3,0,5,4,1],
  [3,4,1,0,2,5],
  [4,5,2,1,3,0],
  [5,0,4,3,1,2],
  [0,2,1,3,5,4],
  [1,3,2,4,0,5],
  [2,4,3,5,1,0],
  [3,5,4,0,1,2],
  [4,0,1,3,5,2],
  [5,1,2,4,0,3],
  [0,3,4,1,5,2],
  [1,4,5,2,0,3],
  [2,5,0,4,3,1],
  [3,0,2,1,4,5],
  [4,1,3,2,5,0],
  [5,2,4,3,0,1],
  [0,4,1,2,5,3],
  [1,5,2,3,0,4],
  [2,0,4,5,3,1],
  [3,1,5,0,2,4],
  [4,2,0,3,5,1],
  [5,3,1,4,0,2],
  [0,5,3,1,4,2],
  [1,0,5,3,2,4],
  [2,1,0,5,4,3],
  [3,2,1,0,4,5],
  [4,3,2,1,5,0],
  [5,4,3,2,0,1]]

theorem orbit_word000010 : orbitWords (n := 6) (0,0,0,0,1,0,()) = word000010 := by decide

end Lehmer

end

section

namespace Lehmer
open Finset

/-- The masks that survive the obstruction tests in lengths two and three. -/
def pairMask (m : ℕ) := m∈([0,1,2,3,6,7] : List ℕ)

def increasingThree : Code 3 := (tick 2 0,tick 1 0,tick 0 0,())

def decreasingThree : Code 3 := (tick 2 2,tick 1 1,tick 0 0,())

def tripleMask (p : Code 3) (m : ℕ) := m∈([2,3,14,15]:List ℕ) ∨
  (m∈([6,7]:List ℕ) ∧ (p=increasingThree ∨ p=decreasingThree))

set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem fails200_4 : ¬homomesic (k := 2) ((0,0,())) 4 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordPair (n := 6) (0,0,()) 4)).sum
  have ne : count word000000≠count word000100 := by decide
  intro h
  apply ne
  have left := score_on_words_pair (n := 6) (0,0,()) 4 (zeroCode 6)
  have right := score_on_words_pair (n := 6) (0,0,()) 4 (0,0,0,1,0,0,())
  exact (congrArg count orbit_word000000).symm.trans
    (left.symm.trans ((h 6 _ _).trans (right.trans (congrArg count orbit_word000100))))

theorem fails200_5 : ¬homomesic (k := 2) ((0,0,())) 5 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordPair (n := 6) (0,0,()) 5)).sum
  have ne : count word000000≠count word000100 := by decide
  intro h
  apply ne
  have left := score_on_words_pair (n := 6) (0,0,()) 5 (zeroCode 6)
  have right := score_on_words_pair (n := 6) (0,0,()) 5 (0,0,0,1,0,0,())
  exact (congrArg count orbit_word000000).symm.trans
    (left.symm.trans ((h 6 _ _).trans (right.trans (congrArg count orbit_word000100))))

theorem fails210_4 : ¬homomesic (k := 2) ((1,0,())) 4 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordPair (n := 6) (1,0,()) 4)).sum
  have ne : count word000000≠count word000100 := by decide
  intro h
  apply ne
  have left := score_on_words_pair (n := 6) (1,0,()) 4 (zeroCode 6)
  have right := score_on_words_pair (n := 6) (1,0,()) 4 (0,0,0,1,0,0,())
  exact (congrArg count orbit_word000000).symm.trans
    (left.symm.trans ((h 6 _ _).trans (right.trans (congrArg count orbit_word000100))))

theorem fails210_5 : ¬homomesic (k := 2) ((1,0,())) 5 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordPair (n := 6) (1,0,()) 5)).sum
  have ne : count word000000≠count word000100 := by decide
  intro h
  apply ne
  have left := score_on_words_pair (n := 6) (1,0,()) 5 (zeroCode 6)
  have right := score_on_words_pair (n := 6) (1,0,()) 5 (0,0,0,1,0,0,())
  exact (congrArg count orbit_word000000).symm.trans
    (left.symm.trans ((h 6 _ _).trans (right.trans (congrArg count orbit_word000100))))

theorem pair_mask_necessary (p : Code 2) (m : Fin 8) (h : homomesic (k := 2) p m) : pairMask m := by
  rcases p with ⟨a,b,t⟩
  cases t
  fin_cases a <;> fin_cases b <;> fin_cases m
  · simp [pairMask]
  · simp [pairMask]
  · simp [pairMask]
  · simp [pairMask]
  · exact False.elim (fails200_4 h)
  · exact False.elim (fails200_5 h)
  · simp [pairMask]
  · simp [pairMask]
  · simp [pairMask]
  · simp [pairMask]
  · simp [pairMask]
  · simp [pairMask]
  · exact False.elim (fails210_4 h)
  · exact False.elim (fails210_5 h)
  · simp [pairMask]
  · simp [pairMask]

theorem fails3000_0 : ¬homomesic (k := 3) ((0,0,0,())) 0 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (0,0,0,()) 0)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (0,0,0,()) 0 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (0,0,0,()) 0 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3000_1 : ¬homomesic (k := 3) ((0,0,0,())) 1 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (0,0,0,()) 1)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (0,0,0,()) 1 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (0,0,0,()) 1 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3000_4 : ¬homomesic (k := 3) ((0,0,0,())) 4 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (0,0,0,()) 4)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (0,0,0,()) 4 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (0,0,0,()) 4 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3000_5 : ¬homomesic (k := 3) ((0,0,0,())) 5 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (0,0,0,()) 5)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (0,0,0,()) 5 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (0,0,0,()) 5 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3000_8 : ¬homomesic (k := 3) ((0,0,0,())) 8 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (0,0,0,()) 8)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (0,0,0,()) 8 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (0,0,0,()) 8 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3000_9 : ¬homomesic (k := 3) ((0,0,0,())) 9 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (0,0,0,()) 9)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (0,0,0,()) 9 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (0,0,0,()) 9 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3000_12 : ¬homomesic (k := 3) ((0,0,0,())) 12 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (0,0,0,()) 12)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (0,0,0,()) 12 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (0,0,0,()) 12 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3000_13 : ¬homomesic (k := 3) ((0,0,0,())) 13 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (0,0,0,()) 13)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (0,0,0,()) 13 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (0,0,0,()) 13 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3010_0 : ¬homomesic (k := 3) ((0,1,0,())) 0 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (0,1,0,()) 0)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (0,1,0,()) 0 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (0,1,0,()) 0 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3010_1 : ¬homomesic (k := 3) ((0,1,0,())) 1 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (0,1,0,()) 1)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (0,1,0,()) 1 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (0,1,0,()) 1 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3010_6 : ¬homomesic (k := 3) ((0,1,0,())) 6 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (0,1,0,()) 6)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (0,1,0,()) 6 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (0,1,0,()) 6 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3010_7 : ¬homomesic (k := 3) ((0,1,0,())) 7 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (0,1,0,()) 7)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (0,1,0,()) 7 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (0,1,0,()) 7 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3010_8 : ¬homomesic (k := 3) ((0,1,0,())) 8 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (0,1,0,()) 8)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (0,1,0,()) 8 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (0,1,0,()) 8 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3010_9 : ¬homomesic (k := 3) ((0,1,0,())) 9 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (0,1,0,()) 9)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (0,1,0,()) 9 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (0,1,0,()) 9 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3010_10 : ¬homomesic (k := 3) ((0,1,0,())) 10 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (0,1,0,()) 10)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (0,1,0,()) 10 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (0,1,0,()) 10 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3010_11 : ¬homomesic (k := 3) ((0,1,0,())) 11 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (0,1,0,()) 11)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (0,1,0,()) 11 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (0,1,0,()) 11 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3010_12 : ¬homomesic (k := 3) ((0,1,0,())) 12 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (0,1,0,()) 12)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (0,1,0,()) 12 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (0,1,0,()) 12 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3010_13 : ¬homomesic (k := 3) ((0,1,0,())) 13 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (0,1,0,()) 13)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (0,1,0,()) 13 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (0,1,0,()) 13 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3100_4 : ¬homomesic (k := 3) ((1,0,0,())) 4 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (1,0,0,()) 4)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (1,0,0,()) 4 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (1,0,0,()) 4 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3100_5 : ¬homomesic (k := 3) ((1,0,0,())) 5 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (1,0,0,()) 5)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (1,0,0,()) 5 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (1,0,0,()) 5 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3100_6 : ¬homomesic (k := 3) ((1,0,0,())) 6 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (1,0,0,()) 6)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (1,0,0,()) 6 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (1,0,0,()) 6 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3100_7 : ¬homomesic (k := 3) ((1,0,0,())) 7 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (1,0,0,()) 7)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (1,0,0,()) 7 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (1,0,0,()) 7 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3100_8 : ¬homomesic (k := 3) ((1,0,0,())) 8 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (1,0,0,()) 8)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (1,0,0,()) 8 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (1,0,0,()) 8 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3100_9 : ¬homomesic (k := 3) ((1,0,0,())) 9 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (1,0,0,()) 9)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (1,0,0,()) 9 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (1,0,0,()) 9 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3100_10 : ¬homomesic (k := 3) ((1,0,0,())) 10 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (1,0,0,()) 10)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (1,0,0,()) 10 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (1,0,0,()) 10 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3100_11 : ¬homomesic (k := 3) ((1,0,0,())) 11 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (1,0,0,()) 11)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (1,0,0,()) 11 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (1,0,0,()) 11 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3110_4 : ¬homomesic (k := 3) ((1,1,0,())) 4 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (1,1,0,()) 4)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (1,1,0,()) 4 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (1,1,0,()) 4 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3110_5 : ¬homomesic (k := 3) ((1,1,0,())) 5 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (1,1,0,()) 5)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (1,1,0,()) 5 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (1,1,0,()) 5 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3110_6 : ¬homomesic (k := 3) ((1,1,0,())) 6 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (1,1,0,()) 6)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (1,1,0,()) 6 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (1,1,0,()) 6 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3110_7 : ¬homomesic (k := 3) ((1,1,0,())) 7 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (1,1,0,()) 7)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (1,1,0,()) 7 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (1,1,0,()) 7 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3110_8 : ¬homomesic (k := 3) ((1,1,0,())) 8 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (1,1,0,()) 8)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (1,1,0,()) 8 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (1,1,0,()) 8 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3110_9 : ¬homomesic (k := 3) ((1,1,0,())) 9 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (1,1,0,()) 9)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (1,1,0,()) 9 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (1,1,0,()) 9 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3110_10 : ¬homomesic (k := 3) ((1,1,0,())) 10 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (1,1,0,()) 10)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (1,1,0,()) 10 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (1,1,0,()) 10 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3110_11 : ¬homomesic (k := 3) ((1,1,0,())) 11 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (1,1,0,()) 11)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (1,1,0,()) 11 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (1,1,0,()) 11 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3200_0 : ¬homomesic (k := 3) ((2,0,0,())) 0 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (2,0,0,()) 0)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (2,0,0,()) 0 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (2,0,0,()) 0 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3200_1 : ¬homomesic (k := 3) ((2,0,0,())) 1 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (2,0,0,()) 1)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (2,0,0,()) 1 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (2,0,0,()) 1 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3200_6 : ¬homomesic (k := 3) ((2,0,0,())) 6 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (2,0,0,()) 6)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (2,0,0,()) 6 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (2,0,0,()) 6 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3200_7 : ¬homomesic (k := 3) ((2,0,0,())) 7 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (2,0,0,()) 7)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (2,0,0,()) 7 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (2,0,0,()) 7 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3200_8 : ¬homomesic (k := 3) ((2,0,0,())) 8 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (2,0,0,()) 8)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (2,0,0,()) 8 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (2,0,0,()) 8 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3200_9 : ¬homomesic (k := 3) ((2,0,0,())) 9 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (2,0,0,()) 9)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (2,0,0,()) 9 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (2,0,0,()) 9 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3200_10 : ¬homomesic (k := 3) ((2,0,0,())) 10 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (2,0,0,()) 10)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (2,0,0,()) 10 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (2,0,0,()) 10 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3200_11 : ¬homomesic (k := 3) ((2,0,0,())) 11 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (2,0,0,()) 11)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (2,0,0,()) 11 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (2,0,0,()) 11 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3200_12 : ¬homomesic (k := 3) ((2,0,0,())) 12 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (2,0,0,()) 12)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (2,0,0,()) 12 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (2,0,0,()) 12 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3200_13 : ¬homomesic (k := 3) ((2,0,0,())) 13 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (2,0,0,()) 13)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (2,0,0,()) 13 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (2,0,0,()) 13 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3210_0 : ¬homomesic (k := 3) ((2,1,0,())) 0 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (2,1,0,()) 0)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (2,1,0,()) 0 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (2,1,0,()) 0 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3210_1 : ¬homomesic (k := 3) ((2,1,0,())) 1 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (2,1,0,()) 1)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (2,1,0,()) 1 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (2,1,0,()) 1 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3210_4 : ¬homomesic (k := 3) ((2,1,0,())) 4 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (2,1,0,()) 4)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (2,1,0,()) 4 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (2,1,0,()) 4 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3210_5 : ¬homomesic (k := 3) ((2,1,0,())) 5 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (2,1,0,()) 5)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (2,1,0,()) 5 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (2,1,0,()) 5 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3210_8 : ¬homomesic (k := 3) ((2,1,0,())) 8 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (2,1,0,()) 8)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (2,1,0,()) 8 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (2,1,0,()) 8 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3210_9 : ¬homomesic (k := 3) ((2,1,0,())) 9 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (2,1,0,()) 9)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (2,1,0,()) 9 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (2,1,0,()) 9 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3210_12 : ¬homomesic (k := 3) ((2,1,0,())) 12 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (2,1,0,()) 12)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (2,1,0,()) 12 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (2,1,0,()) 12 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3210_13 : ¬homomesic (k := 3) ((2,1,0,())) 13 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 4) (2,1,0,()) 13)).sum
  have ne : count word0000≠count word0010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 4) (2,1,0,()) 13 (zeroCode 4)
  have right := score_on_words_triple (n := 4) (2,1,0,()) 13 (0,0,1,0,())
  exact (congrArg count orbit_word0000).symm.trans
    (left.symm.trans ((h 4 _ _).trans (right.trans (congrArg count orbit_word0010))))

theorem fails3000_10 : ¬homomesic (k := 3) ((0,0,0,())) 10 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 5) (0,0,0,()) 10)).sum
  have ne : count word00000≠count word00010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 5) (0,0,0,()) 10 (zeroCode 5)
  have right := score_on_words_triple (n := 5) (0,0,0,()) 10 (0,0,0,1,0,())
  exact (congrArg count orbit_word00000).symm.trans
    (left.symm.trans ((h 5 _ _).trans (right.trans (congrArg count orbit_word00010))))

theorem fails3000_11 : ¬homomesic (k := 3) ((0,0,0,())) 11 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 5) (0,0,0,()) 11)).sum
  have ne : count word00000≠count word00010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 5) (0,0,0,()) 11 (zeroCode 5)
  have right := score_on_words_triple (n := 5) (0,0,0,()) 11 (0,0,0,1,0,())
  exact (congrArg count orbit_word00000).symm.trans
    (left.symm.trans ((h 5 _ _).trans (right.trans (congrArg count orbit_word00010))))

theorem fails3210_10 : ¬homomesic (k := 3) ((2,1,0,())) 10 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 5) (2,1,0,()) 10)).sum
  have ne : count word00000≠count word00010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 5) (2,1,0,()) 10 (zeroCode 5)
  have right := score_on_words_triple (n := 5) (2,1,0,()) 10 (0,0,0,1,0,())
  exact (congrArg count orbit_word00000).symm.trans
    (left.symm.trans ((h 5 _ _).trans (right.trans (congrArg count orbit_word00010))))

theorem fails3210_11 : ¬homomesic (k := 3) ((2,1,0,())) 11 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 5) (2,1,0,()) 11)).sum
  have ne : count word00000≠count word00010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 5) (2,1,0,()) 11 (zeroCode 5)
  have right := score_on_words_triple (n := 5) (2,1,0,()) 11 (0,0,0,1,0,())
  exact (congrArg count orbit_word00000).symm.trans
    (left.symm.trans ((h 5 _ _).trans (right.trans (congrArg count orbit_word00010))))

theorem fails3010_4 : ¬homomesic (k := 3) ((0,1,0,())) 4 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 6) (0,1,0,()) 4)).sum
  have ne : count word000000≠count word000010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 6) (0,1,0,()) 4 (zeroCode 6)
  have right := score_on_words_triple (n := 6) (0,1,0,()) 4 (0,0,0,0,1,0,())
  exact (congrArg count orbit_word000000).symm.trans
    (left.symm.trans ((h 6 _ _).trans (right.trans (congrArg count orbit_word000010))))

theorem fails3010_5 : ¬homomesic (k := 3) ((0,1,0,())) 5 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 6) (0,1,0,()) 5)).sum
  have ne : count word000000≠count word000010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 6) (0,1,0,()) 5 (zeroCode 6)
  have right := score_on_words_triple (n := 6) (0,1,0,()) 5 (0,0,0,0,1,0,())
  exact (congrArg count orbit_word000000).symm.trans
    (left.symm.trans ((h 6 _ _).trans (right.trans (congrArg count orbit_word000010))))

theorem fails3200_4 : ¬homomesic (k := 3) ((2,0,0,())) 4 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 6) (2,0,0,()) 4)).sum
  have ne : count word000000≠count word000010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 6) (2,0,0,()) 4 (zeroCode 6)
  have right := score_on_words_triple (n := 6) (2,0,0,()) 4 (0,0,0,0,1,0,())
  exact (congrArg count orbit_word000000).symm.trans
    (left.symm.trans ((h 6 _ _).trans (right.trans (congrArg count orbit_word000010))))

theorem fails3200_5 : ¬homomesic (k := 3) ((2,0,0,())) 5 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 6) (2,0,0,()) 5)).sum
  have ne : count word000000≠count word000010 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 6) (2,0,0,()) 5 (zeroCode 6)
  have right := score_on_words_triple (n := 6) (2,0,0,()) 5 (0,0,0,0,1,0,())
  exact (congrArg count orbit_word000000).symm.trans
    (left.symm.trans ((h 6 _ _).trans (right.trans (congrArg count orbit_word000010))))

theorem fails3100_0 : ¬homomesic (k := 3) ((1,0,0,())) 0 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 6) (1,0,0,()) 0)).sum
  have ne : count word000000≠count word000100 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 6) (1,0,0,()) 0 (zeroCode 6)
  have right := score_on_words_triple (n := 6) (1,0,0,()) 0 (0,0,0,1,0,0,())
  exact (congrArg count orbit_word000000).symm.trans
    (left.symm.trans ((h 6 _ _).trans (right.trans (congrArg count orbit_word000100))))

theorem fails3100_1 : ¬homomesic (k := 3) ((1,0,0,())) 1 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 6) (1,0,0,()) 1)).sum
  have ne : count word000000≠count word000100 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 6) (1,0,0,()) 1 (zeroCode 6)
  have right := score_on_words_triple (n := 6) (1,0,0,()) 1 (0,0,0,1,0,0,())
  exact (congrArg count orbit_word000000).symm.trans
    (left.symm.trans ((h 6 _ _).trans (right.trans (congrArg count orbit_word000100))))

theorem fails3100_12 : ¬homomesic (k := 3) ((1,0,0,())) 12 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 6) (1,0,0,()) 12)).sum
  have ne : count word000000≠count word000100 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 6) (1,0,0,()) 12 (zeroCode 6)
  have right := score_on_words_triple (n := 6) (1,0,0,()) 12 (0,0,0,1,0,0,())
  exact (congrArg count orbit_word000000).symm.trans
    (left.symm.trans ((h 6 _ _).trans (right.trans (congrArg count orbit_word000100))))

theorem fails3100_13 : ¬homomesic (k := 3) ((1,0,0,())) 13 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 6) (1,0,0,()) 13)).sum
  have ne : count word000000≠count word000100 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 6) (1,0,0,()) 13 (zeroCode 6)
  have right := score_on_words_triple (n := 6) (1,0,0,()) 13 (0,0,0,1,0,0,())
  exact (congrArg count orbit_word000000).symm.trans
    (left.symm.trans ((h 6 _ _).trans (right.trans (congrArg count orbit_word000100))))

theorem fails3110_0 : ¬homomesic (k := 3) ((1,1,0,())) 0 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 6) (1,1,0,()) 0)).sum
  have ne : count word000000≠count word000100 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 6) (1,1,0,()) 0 (zeroCode 6)
  have right := score_on_words_triple (n := 6) (1,1,0,()) 0 (0,0,0,1,0,0,())
  exact (congrArg count orbit_word000000).symm.trans
    (left.symm.trans ((h 6 _ _).trans (right.trans (congrArg count orbit_word000100))))

theorem fails3110_1 : ¬homomesic (k := 3) ((1,1,0,())) 1 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 6) (1,1,0,()) 1)).sum
  have ne : count word000000≠count word000100 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 6) (1,1,0,()) 1 (zeroCode 6)
  have right := score_on_words_triple (n := 6) (1,1,0,()) 1 (0,0,0,1,0,0,())
  exact (congrArg count orbit_word000000).symm.trans
    (left.symm.trans ((h 6 _ _).trans (right.trans (congrArg count orbit_word000100))))

theorem fails3110_12 : ¬homomesic (k := 3) ((1,1,0,())) 12 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 6) (1,1,0,()) 12)).sum
  have ne : count word000000≠count word000100 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 6) (1,1,0,()) 12 (zeroCode 6)
  have right := score_on_words_triple (n := 6) (1,1,0,()) 12 (0,0,0,1,0,0,())
  exact (congrArg count orbit_word000000).symm.trans
    (left.symm.trans ((h 6 _ _).trans (right.trans (congrArg count orbit_word000100))))

theorem fails3110_13 : ¬homomesic (k := 3) ((1,1,0,())) 13 := by
  let count := fun ws : List (List ℕ) => (ws.map (wordTriple (n := 6) (1,1,0,()) 13)).sum
  have ne : count word000000≠count word000100 := by decide
  intro h
  apply ne
  have left := score_on_words_triple (n := 6) (1,1,0,()) 13 (zeroCode 6)
  have right := score_on_words_triple (n := 6) (1,1,0,()) 13 (0,0,0,1,0,0,())
  exact (congrArg count orbit_word000000).symm.trans
    (left.symm.trans ((h 6 _ _).trans (right.trans (congrArg count orbit_word000100))))

theorem triple_mask_necessary (p : Code 3) (m : Fin 16) (h : homomesic (k := 3) p m) : tripleMask p m := by
  rcases p with ⟨a,b,c,t⟩
  cases t
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases m
  · exact False.elim (fails3000_0 h)
  · exact False.elim (fails3000_1 h)
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · exact False.elim (fails3000_4 h)
  · exact False.elim (fails3000_5 h)
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · exact False.elim (fails3000_8 h)
  · exact False.elim (fails3000_9 h)
  · exact False.elim (fails3000_10 h)
  · exact False.elim (fails3000_11 h)
  · exact False.elim (fails3000_12 h)
  · exact False.elim (fails3000_13 h)
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · exact False.elim (fails3010_0 h)
  · exact False.elim (fails3010_1 h)
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · exact False.elim (fails3010_4 h)
  · exact False.elim (fails3010_5 h)
  · exact False.elim (fails3010_6 h)
  · exact False.elim (fails3010_7 h)
  · exact False.elim (fails3010_8 h)
  · exact False.elim (fails3010_9 h)
  · exact False.elim (fails3010_10 h)
  · exact False.elim (fails3010_11 h)
  · exact False.elim (fails3010_12 h)
  · exact False.elim (fails3010_13 h)
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · exact False.elim (fails3100_0 h)
  · exact False.elim (fails3100_1 h)
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · exact False.elim (fails3100_4 h)
  · exact False.elim (fails3100_5 h)
  · exact False.elim (fails3100_6 h)
  · exact False.elim (fails3100_7 h)
  · exact False.elim (fails3100_8 h)
  · exact False.elim (fails3100_9 h)
  · exact False.elim (fails3100_10 h)
  · exact False.elim (fails3100_11 h)
  · exact False.elim (fails3100_12 h)
  · exact False.elim (fails3100_13 h)
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · exact False.elim (fails3110_0 h)
  · exact False.elim (fails3110_1 h)
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · exact False.elim (fails3110_4 h)
  · exact False.elim (fails3110_5 h)
  · exact False.elim (fails3110_6 h)
  · exact False.elim (fails3110_7 h)
  · exact False.elim (fails3110_8 h)
  · exact False.elim (fails3110_9 h)
  · exact False.elim (fails3110_10 h)
  · exact False.elim (fails3110_11 h)
  · exact False.elim (fails3110_12 h)
  · exact False.elim (fails3110_13 h)
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · exact False.elim (fails3200_0 h)
  · exact False.elim (fails3200_1 h)
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · exact False.elim (fails3200_4 h)
  · exact False.elim (fails3200_5 h)
  · exact False.elim (fails3200_6 h)
  · exact False.elim (fails3200_7 h)
  · exact False.elim (fails3200_8 h)
  · exact False.elim (fails3200_9 h)
  · exact False.elim (fails3200_10 h)
  · exact False.elim (fails3200_11 h)
  · exact False.elim (fails3200_12 h)
  · exact False.elim (fails3200_13 h)
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · exact False.elim (fails3210_0 h)
  · exact False.elim (fails3210_1 h)
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · exact False.elim (fails3210_4 h)
  · exact False.elim (fails3210_5 h)
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · exact False.elim (fails3210_8 h)
  · exact False.elim (fails3210_9 h)
  · exact False.elim (fails3210_10 h)
  · exact False.elim (fails3210_11 h)
  · exact False.elim (fails3210_12 h)
  · exact False.elim (fails3210_13 h)
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · simp [tripleMask] <;> first | exact Or.inl rfl | exact Or.inr rfl

end Lehmer

end

section

namespace Lehmer

theorem pairs_iff (p : Code 2) (m : Fin 8) :
    homomesic (k := 2) p m ↔ pairMask m :=
  ⟨pair_mask_necessary p m,positive_pair p⟩

theorem triples_iff (p : Code 3) (m : Fin 16) :
    homomesic (k := 3) p m ↔ tripleMask p m :=
  ⟨triple_mask_necessary p m,positive_triple p⟩

end Lehmer

end
