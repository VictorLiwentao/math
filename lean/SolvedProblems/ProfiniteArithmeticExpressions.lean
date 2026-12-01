module

public import SolvedProblems.ProfiniteTruthCodes

@[expose] public section
namespace ProfiniteGraph.Coding.Second
open Function
def exN (n : ℕ) (p : C) := neg (allN n (neg p))
def exS (n : ℕ) (p : C) := neg (allS n (neg p))
def disj (p q : C) := neg (conj (neg p) (neg q))
@[simp] theorem eval_exN (v S n p) : eval v S (exN n p) ↔ ∃a,eval (update v n a) S p := by
  classical
  simp only [exN,neg,eval,eval_allN,not_forall,not_not]
@[simp] theorem eval_exS (v S n p) : eval v S (exS n p) ↔ ∃A,eval v (update S n A) p := by
  classical
  simp only [exS,neg,eval,eval_allS,not_forall,not_not]
@[simp] theorem eval_disj (v S p q) : eval v S (disj p q) ↔ eval v S p ∨ eval v S q := by
  classical
  simp [disj,neg,conj,eval] <;> tauto
@[simp] theorem eval_conj (v S p q) : eval v S (conj p q) ↔ eval v S p ∧ eval v S q := Iff.rfl
@[simp] theorem eval_neg (v S p) : eval v S (neg p) ↔ ¬eval v S p := Iff.rfl

def eqc (a b : ℕ) := atom 0 a b 0
def addc (a b c : ℕ) := atom 1 a b c
def mulc (a b c : ℕ) := atom 2 a b c
def memc (a b : ℕ) := atom 3 a b 0
def zeroc (a : ℕ) := addc a a a
def onec (a : ℕ) := conj (neg (zeroc a)) (mulc a a a)
@[simp] theorem eval_eqc (v S a b) : eval v S (eqc a b) ↔ v a=v b := by simp [eqc,atomic]
@[simp] theorem eval_addc (v S a b c) : eval v S (addc a b c) ↔ v a+v b=v c := by simp [addc,atomic]
@[simp] theorem eval_mulc (v S a b c) : eval v S (mulc a b c) ↔ v a*v b=v c := by simp [mulc,atomic]
@[simp] theorem eval_memc (v S a b) : eval v S (memc a b) ↔ v a∈S b := by simp [memc,atomic]
@[simp] theorem eval_zeroc (v S a) : eval v S (zeroc a) ↔ v a=0 := by simp [zeroc]
@[simp] theorem eval_onec (v S a) : eval v S (onec a) ↔ v a=1 := by
  simp only [onec,eval_conj,eval_neg,eval_zeroc,eval_mulc]
  constructor
  · rintro ⟨ne,h⟩
    exact (mul_eq_right₀ ne).mp h
  · rintro e;simp [e]

def ltc (a b k : ℕ) := exN k (conj (neg (zeroc k)) (addc a k b))
theorem eval_ltc (v S a b k) (ha : a<k) (hb : b<k) : eval v S (ltc a b k) ↔ v a<v b := by
  simp only [ltc,eval_exN,eval_conj,eval_neg,eval_zeroc,eval_addc,update_self,
    update_of_ne (ne_of_lt ha),update_of_ne (ne_of_lt hb)]
  constructor
  · rintro ⟨x,ne,h⟩;omega
  · intro h;exact ⟨v b-v a,by omega,by omega⟩

def pairc (a b c k : ℕ) :=
  let low:=ltc a b k
  let f:=exN k (conj (mulc b b k) (addc k a c))
  let g:=exN k (exN (k+1) (conj (mulc a a k) (conj (addc k a (k+1)) (addc (k+1) b c))))
  disj (conj low f) (conj (neg low) g)

theorem eval_pairc (v S a b c k) (ha : a<k) (hb : b<k) (hc : c<k) :
    eval v S (pairc a b c k) ↔ Nat.pair (v a) (v b)=v c := by
  simp only [pairc,eval_disj,eval_conj,eval_neg,eval_exN,eval_ltc v S a b k ha hb,eval_mulc,eval_addc,
    update_self,update_of_ne (ne_of_lt ha),update_of_ne (ne_of_lt hb),update_of_ne (ne_of_lt hc),
    update_of_ne (ne_of_lt (Nat.lt_succ_of_lt ha)),update_of_ne (ne_of_lt (Nat.lt_succ_of_lt hb)),
    update_of_ne (ne_of_lt (Nat.lt_succ_of_lt hc)),update_of_ne (Nat.ne_of_lt (Nat.lt_succ_self k))]
  simp only [exists_eq_left',exists_and_left]
  by_cases h:v a<v b <;> simp [Nat.pair,h]

inductive Op | add | mul | pair
def Op.eval : Op→ℕ→ℕ→ℕ | .add=>Nat.add | .mul=>Nat.mul | .pair=>Nat.pair
def Op.code : Op→ℕ→ℕ→ℕ→ℕ→C | .add,a,b,c,_=>addc a b c | .mul,a,b,c,_=>mulc a b c | .pair,a,b,c,k=>pairc a b c k
theorem Op.correct (op : Op) (v S a b c k) (ha:a<k) (hb:b<k) (hc:c<k) :
    Second.eval v S (op.code a b c k) ↔ op.eval (v a) (v b)=v c := by
  cases op <;> first | exact eval_addc .. | exact eval_mulc .. | exact eval_pairc v S a b c k ha hb hc

inductive Expr
  | var (n : ℕ) | zero | one | bin (op : Op) (a b : Expr)
namespace Expr
def eval (v : ℕ→ℕ) : Expr→ℕ
  | .var i=>v i | .zero=>0 | .one=>1 | .bin op a b=>op.eval (eval v a) (eval v b)
def bound : Expr→ℕ
  | .var i=>i+1 | .zero | .one=>0 | .bin _ a b=>max a.bound b.bound
theorem stable (e : Expr) {k : ℕ} (h:e.bound≤k) (v : ℕ→ℕ) (a : ℕ) : e.eval (update v k a)=e.eval v := by
  induction e with
  | var i=>exact update_of_ne (Nat.ne_of_lt h) .. 
  | zero | one=>rfl
  | bin o x y ih jh=>simp [eval,ih ((le_max_left ..).trans h),jh ((le_max_right ..).trans h)]

def valueCode : Expr→ℕ→ℕ→C
  | .var i,t,_=>eqc i t
  | .zero,t,_=>zeroc t
  | .one,t,_=>onec t
  | .bin o a b,t,k=>exN k (exN (k+1) (conj (a.valueCode k (k+2))
      (conj (b.valueCode (k+1) (k+2)) (o.code k (k+1) t (k+2)))))

theorem value_correct (e : Expr) (v S t k) (h:e.bound≤k) (ht:t<k) :
    Second.eval v S (e.valueCode t k) ↔ e.eval v=v t := by
  induction e generalizing v t k with
  | var i=>exact eval_eqc .. 
  | zero=>exact (eval_zeroc ..).trans eq_comm
  | one=>exact (eval_onec ..).trans eq_comm
  | bin o a b ih jh=>
    have ha:= (le_max_left a.bound b.bound).trans h
    have hb:= (le_max_right a.bound b.bound).trans h
    simp only [valueCode,eval_exN,eval_conj,ih _ _ _ (by omega : a.bound≤k+2) (by omega : k<k+2),
      jh _ _ _ (by omega : b.bound≤k+2) (by omega : k+1<k+2),Op.correct _ _ _ _ _ _ _ (by omega : k<k+2)
      (by omega : k+1<k+2) (by omega : t<k+2),update_self,update_of_ne (Nat.ne_of_lt (Nat.lt_succ_self k)),
      update_of_ne (ne_of_lt ht),update_of_ne (ne_of_lt (Nat.lt_succ_of_lt ht)),
      stable a (Nat.le_succ_of_le ha),stable b (Nat.le_succ_of_le hb),stable a ha,stable b hb,eval]
    constructor
    · rintro ⟨_,_,rfl,rfl,H⟩;exact H
    · intro H;exact ⟨_,_,rfl,rfl,H⟩

end Expr
end ProfiniteGraph.Coding.Second
