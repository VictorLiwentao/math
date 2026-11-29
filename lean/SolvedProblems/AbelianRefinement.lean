module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.Order.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section
noncomputable section

namespace AbelianDensity

open Finset Real Filter Set
open scoped Classical Topology BigOperators

variable {A : Type*} [Fintype A] [Nonempty A]

def partition (v : A → ℝ) (t : ℝ) := ∑ a, exp (-t*v a)
def mean (v : A → ℝ) (t : ℝ) := (∑ a,v a*exp (-t*v a))/partition v t
def wordSum {m : ℕ} (v : A → ℝ) (w : Fin m → A) := ∑ j,v (w j)
def wordProb {m : ℕ} (p : A → ℝ) (w : Fin m → A) := ∏ j,p (w j)

theorem partition_pos (v : A → ℝ) (t : ℝ) : 0 < partition v t :=
  sum_pos (fun a _ => exp_pos _) univ_nonempty

theorem tilt_parameter (v : A → ℝ) (nn : ∀a,0≤v a) (z : A) (hz : v z=0)
    {B : ℝ} (b : 0<B) (u : B<mean v 0) : ∃ t : ℝ, 0<t ∧ mean v t=B := by
  have term a : Tendsto (fun t : ℝ => v a*exp (-t*v a)) atTop (𝓝 0) := by
    rcases eq_or_lt_of_le (nn a) with eq|pos
    · simp [←eq]
    · have T := (tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr pos)).mpr tendsto_id
      simpa [mul_comm (v a),neg_mul,mul_neg] using (tendsto_exp_atBot.comp T).const_mul (v a)
  have num : Tendsto (fun t : ℝ => ∑ a,v a*exp (-t*v a)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum univ (fun a _ => term a)
  have den t : 1 ≤ partition v t := by
    simpa only [partition,hz,mul_zero,exp_zero] using
      (single_le_sum (fun a _ => (exp_pos (-t*v a)).le) (mem_univ z))
  have bound t : mean v t ≤ ∑ a,v a*exp (-t*v a) :=
    div_le_self (sum_nonneg (fun a _ => mul_nonneg (nn a) (exp_pos _).le)) (den t)
  obtain ⟨t,zero,below⟩ := ((eventually_ge_atTop (0:ℝ)).and (num.eventually (gt_mem_nhds b))).exists
  have cont : Continuous (mean v) := by
    unfold mean partition
    exact (by fun_prop : Continuous (fun t => ∑ a,v a*exp (-t*v a))).div
      (by fun_prop) (fun t => (partition_pos v t).ne')
  obtain ⟨s,hs,eq⟩ := intermediate_value_Icc' zero cont.continuousOn (show B ∈ Icc (mean v t) (mean v 0) from
    ⟨(bound t).trans below.le,u.le⟩)
  exact ⟨s,lt_of_le_of_ne hs.1 (fun e => u.ne (eq ▸ congrArg (mean v) e).symm),eq⟩

theorem small_tilt (p a : A→ℝ) (norm : ∑ x,p x=1) (neg : ∑ x,p x*a x < 0) :
    ∃ t : ℝ, 0<t ∧ ∑ x,p x*exp (t*a x)<1 := by
  let M (t : ℝ) := ∑ x,p x*exp (t*a x)
  have der (x : A) : HasDerivAt (fun t : ℝ => p x*exp (t*a x)) (p x*a x) 0 := by
    simpa using ((((hasDerivAt_id (0:ℝ)).mul_const (a x)).exp).const_mul (p x))
  have total : HasDerivAt M (∑ x,p x*a x) 0 := HasDerivAt.fun_sum (fun x _ => der x)
  have lt := total.tendsto_slope_zero_right.eventually (gt_mem_nhds neg)
  have positive : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t := self_mem_nhdsWithin
  obtain ⟨t,pos,e⟩ := (positive.and lt).exists
  change 0<t at pos
  have M0 : M 0=1 := by simp [M,norm]
  simp only [zero_add,smul_eq_mul,M0] at e
  exact ⟨t,pos,by have h := neg_of_mul_neg_right e (inv_pos.mpr pos).le;linarith⟩

theorem word_total (p : A→ℝ) (m : ℕ) : ∑ w : Fin m→A,wordProb p w = (∑ a,p a)^m := by
  unfold wordProb
  rw [←Fintype.prod_sum (fun (_ : Fin m) a => p a)]
  simp

theorem word_mgf (p u : A→ℝ) (m : ℕ) (θ : ℝ) :
    (∑ w : Fin m→A, wordProb p w * exp (θ*wordSum u w)) = (∑ a,p a*exp (θ*u a))^m := by
  rw [←word_total (fun a => p a*exp (θ*u a))]
  apply sum_congr rfl
  intro w _
  simp [wordProb,wordSum,Finset.prod_mul_distrib,mul_sum,exp_sum]

theorem window_mass (p u v : A → ℝ) (nn : ∀a,0≤p a) (norm : ∑ a,p a=1)
    (neg_u : ∑ a,p a*u a<0) (neg_v : ∑ a,p a*v a<0) :
    ∀ᶠ m : ℕ in atTop, 1/2 ≤ ∑ w : Fin m→A,
      if wordSum u w < 0 ∧ wordSum v w < 0 then wordProb p w else 0 := by
  obtain ⟨t,ht,lt⟩ := small_tilt p u norm neg_u
  obtain ⟨s,hs,ls⟩ := small_tilt p v norm neg_v
  have lim (k : ℝ) (h : 0≤k) (hk : k<1) := tendsto_pow_atTop_nhds_zero_of_lt_one h hk
  have l1 := lim _ (sum_nonneg (fun a _ => mul_nonneg (nn a) (exp_pos _).le)) lt
  have l2 := lim _ (sum_nonneg (fun a _ => mul_nonneg (nn a) (exp_pos _).le)) ls
  filter_upwards [l1.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)),
    l2.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))] with m a b
  have pos (w : Fin m→A) : 0 ≤ wordProb p w := prod_nonneg fun _ _ => nn _
  let M := fun (c : ℝ) (y : A→ℝ) (w : Fin m→A) => wordProb p w * exp (c*wordSum y w)
  have mpos c y (w : Fin m→A) : 0 ≤ M c y w := mul_nonneg (pos w) (exp_pos _).le
  have each (w : Fin m→A) : wordProb p w ≤
      (if wordSum u w<0 ∧ wordSum v w<0 then wordProb p w else 0)+M t u w+M s v w := by
    by_cases yes : wordSum u w<0 ∧ wordSum v w<0
    · rw [if_pos yes];linarith [mpos t u w,mpos s v w]
    · simp only [yes,if_false,zero_add]
      push_neg at yes
      by_cases e : wordSum u w<0
      · have one := Real.one_le_exp (mul_nonneg hs.le (yes e))
        exact (le_mul_of_one_le_right (pos w) one).trans (le_add_of_nonneg_left (mpos t u w))
      · have one := Real.one_le_exp (mul_nonneg ht.le (le_of_not_gt e))
        exact (le_mul_of_one_le_right (pos w) one).trans (le_add_of_nonneg_right (mpos s v w))
  have sum := sum_le_sum (s:=univ) (fun w _ => each w)
  simp only [sum_add_distrib,word_total,norm,one_pow,M,word_mgf] at sum
  linarith

def fineWords (f : A→ℝ) (U : ℝ) (m : ℕ) := univ.filter (fun w : Fin m→A => wordSum f w ≤ m*U)

/-- Exponential separation for every large length, using an intermediate Gibbs cost
whose mean equals the allowed budget. -/
theorem rates (f g v : A→ℝ) (lo : ∀a,f a ≤ v a) (hi : ∀a,v a ≤ g a)
    (gap : ∃a, f a < v a ∧ v a < g a) (nn : ∀a,0≤v a) (z : A) (zero : v z=0)
    {B : ℝ} (pos : 0<B) (interior : B<mean v 0) :
    ∃ t U G F : ℝ, 0<t ∧ U<B ∧ G=exp (t*B)*partition g t ∧ 0<G ∧ G<F ∧
      ∀ᶠ m in atTop, (1/2)*F^m ≤ ((fineWords f U m).card:ℝ) := by
  obtain ⟨t,tp,μ⟩ := tilt_parameter v nn z zero pos interior
  obtain ⟨x,xf,xg⟩ := gap
  let Z := partition v t
  let p a := exp (-t*v a)/Z
  have zp : 0<Z := partition_pos .. 
  have pp a : 0 < p a := div_pos (exp_pos _) zp
  have norm : ∑ a,p a=1 := by simp only [p,←sum_div];exact div_self zp.ne'
  have value : ∑ a,p a*v a=B := by
    calc
      _ = (∑ a,v a*exp (-t*v a))/Z := by
        rw [sum_div]
        exact sum_congr rfl fun a _ => by dsimp [p];ring
      _ = B := μ
  have muFine : ∑ a,p a*f a < B := by
    rw [←value]
    exact sum_lt_sum (fun a _ => mul_le_mul_of_nonneg_left (lo a) (pp a).le)
      ⟨x,mem_univ x,mul_lt_mul_of_pos_left xf (pp x)⟩
  have zg : partition g t < Z := by
    exact sum_lt_sum (fun a _ => exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left (hi a) tp.le]))
      ⟨x,mem_univ x,exp_lt_exp.mpr (by nlinarith [mul_lt_mul_of_pos_left xg tp])⟩
  let U := ((∑ a,p a*f a)+B)/2
  let G := exp (t*B)*partition g t
  let V := exp (t*B)*Z
  have good : G<V := mul_lt_mul_of_pos_left zg (exp_pos _)
  have gp : 0<G := mul_pos (exp_pos _) (partition_pos ..)
  let F := (G+V)/2
  have fp : 0<F := by dsimp [F];linarith
  have Fv : F<V := by dsimp [F];linarith
  let b := log (F/Z)/t
  have bz : exp (t*b)*Z=F := by
    dsimp [b]
    rw [mul_div_cancel₀ _ tp.ne',exp_log (div_pos fp zp),div_mul_cancel₀ _ zp.ne']
  have small : b<B := by
    have yes : exp (t*b)*Z < exp (t*B)*Z := bz ▸ Fv
    exact (mul_lt_mul_iff_right₀ tp).mp (exp_lt_exp.mp ((mul_lt_mul_iff_left₀ zp).mp yes))
  have A1 : (∑ a,p a*(f a-U))<0 := by simp [mul_sub,sum_sub_distrib,←sum_mul,norm,U];linarith
  have A2 : (∑ a,p a*(b-v a))<0 := by simp [mul_sub,sum_sub_distrib,←sum_mul,norm,value];linarith
  refine ⟨t,U,G,F,tp,by dsimp [U];linarith,rfl,gp,by dsimp [F];linarith,?_⟩
  filter_upwards [window_mass p _ _ (fun a => (pp a).le) norm A1 A2] with m mass
  have bound (w : Fin m→A) :
      (if wordSum (fun a => f a-U) w<0 ∧ wordSum (fun a => b-v a) w<0 then wordProb p w else 0)*F^m ≤
        (if w∈fineWords f U m then (1:ℝ) else 0) := by
    split
    · rename_i h
      obtain ⟨fok,vok⟩ := h
      simp [wordSum,sum_sub_distrib] at fok vok
      have mem : w∈fineWords f U m := mem_filter.mpr ⟨mem_univ w,by dsimp [wordSum];linarith⟩
      rw [if_pos mem,←bz,mul_pow]
      have wp : wordProb p w = exp (-t*wordSum v w)/Z^m := by
        simp [wordProb,p,wordSum,prod_div_distrib,←exp_sum,←mul_sum]
      rw [wp]
      field_simp [zp.ne']
      rw [←exp_nat_mul,←exp_add,exp_le_one_iff]
      unfold wordSum
      nlinarith [mul_le_mul_of_nonneg_left vok.le tp.le]
    · simp only [zero_mul];split <;> norm_num
  have sum := sum_le_sum (s:=univ) (fun w _ => bound w)
  rw [←sum_mul] at sum
  exact (mul_le_mul_of_nonneg_right mass (pow_nonneg fp.le _)).trans (by simpa using sum)

theorem coarse_upper (g : A→ℝ) (m : ℕ) (c t : ℝ) (tp : 0 ≤ t) :
    ((univ.filter (fun w : Fin m→A => wordSum g w ≤ c)).card:ℝ) ≤ exp (t*c)*(partition g t)^m := by
  unfold partition
  rw [←word_total (fun a => exp (-t*g a)) m]
  rw [mul_sum]
  have h (w : Fin m→A) :
      (if wordSum g w ≤ c then (1:ℝ) else 0) ≤ exp (t*c)*wordProb (fun a => exp (-t*g a)) w := by
    simp only [wordProb,←exp_sum,←mul_sum,←exp_add]
    split
    · rename_i h
      apply Real.one_le_exp
      unfold wordSum at h
      nlinarith [mul_le_mul_of_nonneg_left h tp]
    · exact (exp_pos _).le
  simpa using sum_le_sum (s:=univ) (fun w _ => h w)

end AbelianDensity

namespace AbelianDensity

open Finset Real
open scoped Classical BigOperators

def number {Q : ℕ} : (k : ℕ) → (Fin k → Fin Q) → ℕ → ℕ
  | 0,_,tail => tail
  | k+1,w,tail => (w 0).val + Q*number k (fun j => w j.succ) tail

theorem number_range {Q : ℕ} (hQ : 0<Q) (k : ℕ) (w : Fin k→Fin Q) (tail : ℕ) :
    Q^k*tail ≤ number k w tail ∧ number k w tail < Q^k*(tail+1) := by
  induction k with
  | zero => simp [number]
  | succ k ih =>
    obtain ⟨lo,hi⟩ := ih (fun j => w j.succ)
    have hl := Nat.mul_le_mul_left Q lo
    have hu := Nat.mul_le_mul_left Q (Nat.succ_le_of_lt hi)
    have hw := (w 0).isLt
    simp only [number,pow_succ',Nat.mul_assoc]
    constructor <;> nlinarith

theorem number_inj {Q : ℕ} (hQ : 0<Q) (k tail : ℕ) :
    Function.Injective (fun w : Fin k→Fin Q => number k w tail) := by
  induction k with
  | zero => exact fun w v _ => Subsingleton.elim w v
  | succ k ih =>
    intro w v eq
    change (w 0).val + Q*_ = (v 0).val + Q*_ at eq
    have h := congrArg (fun a => a%Q) eq
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (w 0).isLt,Nat.mod_eq_of_lt (v 0).isLt] at h
    rw [h] at eq
    have tailEq := ih (Nat.eq_of_mul_eq_mul_left hQ (Nat.add_left_cancel eq))
    exact funext (Fin.cases (Fin.ext h) (fun j => congrFun tailEq j))

theorem number_surj {Q : ℕ} (hQ : 0<Q) (k x : ℕ) (hx : x<Q^k) :
    ∃ w : Fin k→Fin Q, number k w 0=x := by
  induction k generalizing x with
  | zero =>
    refine ⟨Fin.elim0,?_⟩
    simpa [number] using (show (0:ℕ)=x by simpa [eq_comm] using hx)
  | succ k ih =>
    have hdiv : x/Q<Q^k := (Nat.div_lt_iff_lt_mul hQ).mpr (by simpa [pow_succ] using hx)
    obtain ⟨w,hw⟩ := ih (x/Q) hdiv
    refine ⟨Fin.cons ⟨x%Q,Nat.mod_lt x hQ⟩ w,?_⟩
    simpa [number,hw] using Nat.mod_add_div x Q

theorem digit_step {q a : ℕ} (hq : 1<q) (ha : a<q) (x : ℕ) :
    (q.digits (a+q*x)).sum = a+(q.digits x).sum := by
  by_cases h : a≠0 ∨ x≠0
  · rw [Nat.digits_add q hq a x ha h,List.sum_cons]
  · push Not at h
    simp [h.1,h.2]

def splitDigit (q a : ℕ) := a%q+a/q

theorem digit_pair {q a : ℕ} (hq : 1<q) (ha : a<q*q) (x : ℕ) :
    (q.digits (a+(q*q)*x)).sum = splitDigit q a+(q.digits x).sum := by
  have e : a+(q*q)*x = a%q+q*(a/q+q*x) := by
    rw [Nat.mul_add,←Nat.add_assoc,Nat.mod_add_div]
    ring
  rw [e,digit_step hq (Nat.mod_lt _ (by omega)),digit_step hq ((Nat.div_lt_iff_lt_mul (by omega)).mpr ha)]
  simp [splitDigit,Nat.add_assoc]

theorem number_digits {Q : ℕ} (hq : 1<Q) (k : ℕ) (w : Fin k→Fin Q) (tail : ℕ) :
    (Q.digits (number k w tail)).sum = (∑j,(w j).val)+(Q.digits tail).sum := by
  induction k with
  | zero => simp [number]
  | succ k ih => rw [number,digit_step hq (w 0).isLt,ih,Fin.sum_univ_succ];omega

theorem number_pair {q : ℕ} (hq : 1<q) (k : ℕ) (w : Fin k→Fin (q*q)) (tail : ℕ) :
    (q.digits (number k w tail)).sum = (∑j,splitDigit q (w j).val)+(q.digits tail).sum := by
  induction k with
  | zero => simp [number]
  | succ k ih => rw [number,digit_pair hq (w 0).isLt,ih,Fin.sum_univ_succ];omega

def row {A : Type*} {n k : ℕ} (w : Fin (n*k)→A) (i : Fin n) (j : Fin k) := w (finProdFinEquiv (i,j))

theorem sum_row {A M : Type*} [AddCommMonoid M] {n k : ℕ} (f : A→M) (w : Fin (n*k)→A) :
    (∑i,∑j,f (row w i j))=∑ j,f (w j) := by
  simpa only [Fintype.sum_prod_type, row] using (finProdFinEquiv.sum_comp (fun j => f (w j)))

def marker {n : ℕ} (i : Fin n) : ℕ := if i.val=0 then 1 else 0
def vectorOf {n k Q : ℕ} (w : Fin (n*k)→Fin Q) (tail : Fin n→ℕ) (i : Fin n) :=
  number k (row w i) (tail i)

theorem vectorOf_inj {n k Q : ℕ} (hQ : 0<Q) (tail : Fin n→ℕ) :
    Function.Injective (fun w : Fin (n*k)→Fin Q => vectorOf w tail) := by
  intro w v e
  funext j
  obtain ⟨⟨i,a⟩,rfl⟩ := finProdFinEquiv.surjective j
  exact congrFun (number_inj hQ k (tail i) (congrFun e i)) a

theorem vectorOf_surj {n k Q : ℕ} (hQ : 0<Q) (x : Fin n→ℕ) (small : ∀i,x i<Q^k) :
    ∃ w : Fin (n*k)→Fin Q, vectorOf w (fun _ => 0)=x := by
  choose rows h using fun i => number_surj hQ k (x i) (small i)
  refine ⟨fun j => rows (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2,?_⟩
  funext i
  unfold vectorOf row
  simpa only [Equiv.symm_apply_apply] using h i

def raw {n : ℕ} (x : Fin n→ℕ) := ∑i,x i
def digitSum {n : ℕ} (q : ℕ) (x : Fin n→ℕ) := ∑i,(q.digits (x i)).sum

theorem vector_marker_range {n k Q : ℕ} (hn : 0<n) (hQ : 0<Q) (w : Fin (n*k)→Fin Q) :
    Q^k ≤ raw (vectorOf w marker) ∧ raw (vectorOf w marker) ≤ 2*n*Q^k := by
  let z : Fin n := ⟨0,hn⟩
  have low := (number_range hQ k (row w z) (marker z)).1
  have atz : Q^k ≤ vectorOf w marker z := by simpa [vectorOf,marker,z] using low
  have upper (i : Fin n) : vectorOf w marker i ≤ 2*Q^k := by
    have l := (number_range hQ k (row w i) (marker i)).2
    apply l.le.trans
    have hm : marker i ≤ 1 := by unfold marker;split <;> omega
    calc
      _ ≤ Q^k*2 := Nat.mul_le_mul_left _ (by omega)
      _ = _ := Nat.mul_comm ..
  refine ⟨atz.trans (single_le_sum (f:=vectorOf w marker) (fun _ _ => Nat.zero_le _) (mem_univ z)),?_⟩
  have sum := sum_le_sum (s:=univ) (fun i _ => upper i)
  simpa [raw,Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using sum

theorem vector_coarse {n k Q : ℕ} (hQ : 1<Q) (w : Fin (n*k)→Fin Q) :
    digitSum Q (vectorOf w (fun _ => 0)) = ∑j,(w j).val := by
  simp [digitSum,vectorOf,number_digits hQ,sum_row]

theorem vector_fine {n k q : ℕ} (hn : 0<n) (hq : 1<q) (w : Fin (n*k)→Fin (q*q)) :
    digitSum q (vectorOf w marker) = (∑j,splitDigit q (w j).val)+1 := by
  simp only [digitSum,vectorOf,number_pair hq,sum_add_distrib]
  rw [sum_row (fun a : Fin (q*q) => splitDigit q a.val) w]
  congr 1
  let z : Fin n := ⟨0,hn⟩
  have h (i : Fin n) : (q.digits (marker i)).sum = if i=z then 1 else 0 := by
    by_cases e : i=z
    · simp [e,marker,z,Nat.digits_of_lt q 1 (by decide) hq]
    · have ne : i.val≠0 := fun eq => e (Fin.ext eq)
      simp [e,marker,ne]
  simp [h]

end AbelianDensity

namespace AbelianDensity

open Finset
open scoped Classical

def leastMissing (s : Finset ℕ) := Nat.find (show ∃ j : ℕ,j∉s from s.finite_toSet.exists_notMem)

theorem missing (s : Finset ℕ) : leastMissing s ∉ s := by unfold leastMissing;exact Nat.find_spec (p:=fun j => j∉s) _
theorem before {s : Finset ℕ} {i : ℕ} (h : i<leastMissing s) : i∈s := by
  by_contra no
  unfold leastMissing at h
  exact (Nat.find_min (p:=fun j => j∉s) _ h) no

def resolved (seed : Finset ℕ) (e : ℕ→ℕ) : ℕ→Finset ℕ
  | 0 => seed
  | t+1 => let s := insert (e t) (resolved seed e t);insert (leastMissing s) s

def output (seed : Finset ℕ) (e : ℕ→ℕ) (t : ℕ) := leastMissing (insert (e t) (resolved seed e t))

theorem race_strict (seed : Finset ℕ) (e : ℕ→ℕ) : StrictMono (output seed e) := by
  apply strictMono_nat_of_lt_succ
  intro t
  by_contra! no
  have mem : output seed e (t+1) ∈ resolved seed e (t+1) := by
    rcases no.eq_or_lt with h|h
    · rw [h];exact mem_insert_self ..
    · exact mem_insert_of_mem (before h)
  exact missing _ (mem_insert_of_mem mem)

theorem resolved_subset (seed : Finset ℕ) (e : ℕ→ℕ) (t : ℕ) :
    resolved seed e t ⊆ seed ∪ ((range t).image e) ∪ ((range t).image (output seed e)) := by
  induction t with
  | zero => simp [resolved]
  | succ t ih =>
    intro x hx
    change x∈insert (output seed e t) (insert (e t) (resolved seed e t)) at hx
    rw [range_add_one,image_insert,image_insert]
    simpa only [mem_insert,mem_union] using (show
      ((x∈seed ∨ x=e t ∨ x∈(range t).image e) ∨ x=output seed e t ∨ x∈(range t).image (output seed e)) from by
      rcases mem_insert.mp hx with h|h
      · exact Or.inr (Or.inl h)
      rcases mem_insert.mp h with he|prev
      · exact Or.inl (Or.inr (Or.inl he))
      have H := ih prev
      simp only [mem_union] at H
      tauto)

def generated (seed : Finset ℕ) (e : ℕ→ℕ) (m : ℕ) :=
  (range m).filter (fun i => i∈Set.range (output seed e))

def firstBeyond (seed : Finset ℕ) (e : ℕ→ℕ) (m : ℕ) :=
  Nat.find (show ∃ t,m≤output seed e t from ⟨m,(race_strict seed e).id_le m⟩)

theorem beyond_le (seed : Finset ℕ) (e : ℕ→ℕ) (m : ℕ) :
    m ≤ output seed e (firstBeyond seed e m) := by unfold firstBeyond;exact Nat.find_spec (p:=fun t => m≤output seed e t) _

theorem below_beyond {seed : Finset ℕ} {e : ℕ→ℕ} {m s : ℕ} (h : s<firstBeyond seed e m) :
    output seed e s < m := by
  unfold firstBeyond at h
  exact lt_of_not_ge (Nat.find_min (p:=fun t => m≤output seed e t) _ h)

/-- With any finite initial history, processing one text point and generating the
least unresolved point at each subsequent step gives the half-coverage bound. -/
theorem greedy_half (seed : Finset ℕ) (e : ℕ→ℕ) (m : ℕ) :
    m ≤ seed.card+1+2*(generated seed e m).card := by
  let t := firstBeyond seed e m
  have cover : range m ⊆ insert (e t) (resolved seed e t) := by
    intro i hi
    exact before ((mem_range.mp hi).trans_le (beyond_le seed e m))
  have size : m ≤ 1+(seed.card+t+t) := by
    have ht := card_le_card (resolved_subset seed e t)
    have h0 := card_union_le seed ((range t).image e)
    have h1 := card_union_le (seed ∪ (range t).image e) ((range t).image (output seed e))
    have h2 := card_image_le (f:=e) (s:=range t)
    have h3 := card_image_le (f:=output seed e) (s:=range t)
    have ht2 := card_le_card cover
    have ht3 := card_insert_le (e t) (resolved seed e t)
    simp only [card_range] at *
    omega
  have prev : (range t).image (output seed e) ⊆ generated seed e m := by
    intro i hi
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (below_beyond (mem_range.mp hs)),s,rfl⟩
  have cnt := card_le_card prev
  rw [card_image_of_injective _ (race_strict seed e).injective,card_range] at cnt
  omega

theorem greedy_covers (seed : Finset ℕ) (e : ℕ→ℕ) {i : ℕ} (hi : i∉seed) (never : i∉Set.range e) :
    i∈Set.range (output seed e) := by
  let t := firstBeyond seed e i
  rcases (beyond_le seed e i).eq_or_lt with eq|lt
  · exact ⟨t,eq.symm⟩
  rcases mem_insert.mp (before lt) with seen|old
  · exact (never ⟨t,seen.symm⟩).elim
  have h := resolved_subset seed e t old
  simp only [mem_union,mem_image] at h
  rcases h with (hs|⟨s,_,hs⟩)|⟨s,_,hs⟩
  · exact (hi hs).elim
  · exact (never ⟨s,hs⟩).elim
  · exact ⟨s,hs⟩

end AbelianDensity

namespace AbelianDensity

open Finset Real Filter
open scoped Classical Topology BigOperators

def budget (q : ℕ) (κ : ℝ) (r : ℕ) := κ*log (1+(r:ℝ))/log 2
def member {n : ℕ} (q : ℕ) (κ : ℝ) (x : Fin n→ℕ) := (digitSum q x:ℝ) ≤ budget q κ (raw x)

def ball (n R : ℕ) : Finset (Fin n→ℕ) :=
  (univ.image (fun y : Fin n→Fin (R+1) => fun i => (y i).val)).filter (fun x => raw x ≤ R)

theorem mem_ball {n R : ℕ} {x : Fin n→ℕ} : x∈ball n R ↔ raw x ≤ R := by
  constructor
  · intro h;exact (mem_filter.mp h).2
  · intro h
    apply mem_filter.mpr
    have each i : x i ≤ raw x := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
    exact ⟨mem_image.mpr ⟨fun i => ⟨x i,by have := each i;omega⟩,mem_univ _,rfl⟩,h⟩

def points (n q : ℕ) (κ : ℝ) (R : ℕ) := (ball n R).filter (member q κ)
def count (n q : ℕ) (κ : ℝ) (R : ℕ) : ℝ := (points n q κ R).card

theorem mem_points {n q R : ℕ} {κ : ℝ} {x : Fin n→ℕ} :
    x∈points n q κ R ↔ raw x≤R ∧ member q κ x := by simp [points,mem_ball]

def fine (q : ℕ) (a : Fin (q*q)) : ℝ := splitDigit q a.val
def coarse (q : ℕ) (a : Fin (q*q)) : ℝ := a.val
def middle (q : ℕ) (a : Fin (q*q)) := (fine q a+coarse q a)/2
def perDigit (n q : ℕ) (κ : ℝ) := κ*log (q*q:ℕ)/((n:ℝ)*log 2)

theorem costs {q : ℕ} (hq : 1<q) :
    (∀a,fine q a ≤ middle q a) ∧ (∀a,middle q a ≤ coarse q a) ∧
    (∃a,fine q a < middle q a ∧ middle q a < coarse q a) ∧ (∀a,0≤middle q a) := by
  have leeach (a : Fin (q*q)) : fine q a ≤ coarse q a := by
    unfold fine coarse splitDigit
    exact_mod_cast (show a.val%q+a.val/q ≤ a.val by
      have hu := Nat.mod_add_div a.val q
      have ht := Nat.mul_le_mul_right (a.val/q) (show 1≤q by omega)
      omega)
  let x : Fin (q*q) := ⟨q,by nlinarith⟩
  have strict : fine q x < coarse q x := by
    simp [fine,coarse,splitDigit,x,Nat.div_self (by omega : 0<q)]
    exact_mod_cast hq
  refine ⟨fun a => ?_,fun a => ?_,⟨x,?_,?_⟩,fun a => ?_⟩
  · unfold middle;linarith [leeach a]
  · unfold middle;linarith [leeach a]
  · unfold middle;linarith
  · unfold middle;linarith
  · unfold middle fine coarse;positivity

theorem budget_interior {n q : ℕ} (hn : 0<n) {κ : ℝ} (hk : 1≤κ) (large : 16*κ^2≤q) :
    0<perDigit n q κ ∧ perDigit n q κ < mean (middle q) 0 := by
  have qr : (16:ℝ)≤q := by nlinarith [sq_nonneg (κ-1)]
  have hq : 1<q := by exact_mod_cast (show (1:ℝ)<q by linarith)
  have Qpos : 0<q*q := by positivity
  have Qlarge : 1<(q*q:ℕ) := by nlinarith
  have Qr : (0:ℝ)<(q*q:ℕ) := by exact_mod_cast Qpos
  have L := log_pos (by exact_mod_cast Qlarge : (1:ℝ)<(q*q:ℕ))
  have L2 := log_pos (by norm_num : (1:ℝ)<2)
  have nr : (1:ℝ)≤n := by exact_mod_cast hn
  have hlog := Real.log_le_log (by exact_mod_cast (show 0<q by omega) : (0:ℝ)<q)
    (by exact_mod_cast q.lt_two_pow_self.le : (q:ℝ)≤(2:ℝ)^q)
  rw [log_pow] at hlog
  have bUpper : perDigit n q κ ≤ 2*κ*q := by
    unfold perDigit
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      _ ≤ κ*(2*((q:ℝ)*log 2)) := by nlinarith [mul_le_mul_of_nonneg_left hlog (by linarith : 0≤κ)]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right nr (by positivity : 0≤2*κ*q*log 2)]
  have sm : (∑a : Fin (q*q),(a.val:ℝ))*2=(q*q:ℕ)*((q*q:ℕ)-1:ℝ) := by
    have h := Finset.sum_range_id_mul_two (q*q)
    rw [←Fin.sum_univ_eq_sum_range] at h
    have hr := congrArg (fun z : ℕ => (z:ℝ)) h
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum,Nat.cast_sub (show 1≤q*q by omega),Nat.cast_one] using hr
  have avg : ((q*q:ℕ)-1:ℝ)/4 ≤ mean (middle q) 0 := by
    have h := sum_le_sum (s:=univ) (fun (a : Fin (q*q)) _ =>
      show (a.val:ℝ)/2 ≤ middle q a by unfold middle coarse fine;linarith [Nat.cast_nonneg (α:=ℝ) (splitDigit q a.val)])
    simp only [←sum_div] at h
    simp [mean,partition]
    apply (le_div_iff₀ (by positivity)).mpr
    push_cast at sm ⊢
    nlinarith
  refine ⟨div_pos (mul_pos (by linarith) L) (by positivity),lt_of_lt_of_le ?_ avg⟩
  apply lt_of_le_of_lt bUpper
  push_cast
  have h16 : 16*κ ≤ q := by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (by linarith : 0≤κ)]
  nlinarith [mul_le_mul_of_nonneg_right h16 (by positivity : (0:ℝ)≤q)]

theorem perDigit_mul {n q : ℕ} (hn : 0<n) (κ : ℝ) (k : ℕ) :
    (n*k:ℕ)*perDigit n q κ=κ*log (((q*q:ℕ):ℝ)^k)/log 2 := by
  rw [Real.log_pow]
  unfold perDigit
  push_cast
  field_simp

theorem lower_count {n k q R : ℕ} (hn : 0<n) (hq : 1<q) {κ U : ℝ} (hk : 0≤κ)
    (room : 2*n*(q*q)^k ≤ R) (slack : (n*k:ℕ)*U+1 ≤ (n*k:ℕ)*perDigit n q κ) :
    ((fineWords (fine q) U (n*k)).card:ℝ) ≤ count n q κ R := by
  unfold count
  exact_mod_cast (show (fineWords (fine q) U (n*k)).card ≤ (points n q κ R).card from by
    apply card_le_card_of_injOn (fun w => vectorOf w marker)
    · intro w hw
      obtain ⟨lo,hi⟩ := vector_marker_range hn (show 0<q*q by positivity) w
      apply mem_points.mpr
      refine ⟨hi.trans room,?_⟩
      have fw := (mem_filter.mp hw).2
      have fcost : (digitSum q (vectorOf w marker):ℝ) ≤ (n*k:ℕ)*U+1 := by
        rw [vector_fine hn hq]
        push_cast
        simpa [wordSum,fine,Nat.cast_mul] using add_le_add_left fw (1:ℝ)
      have logle : log (((q*q:ℕ):ℝ)^k) ≤ log (1+(raw (vectorOf w marker):ℝ)) := by
        apply log_le_log (by positivity)
        exact_mod_cast (show (q*q)^k ≤ 1+raw (vectorOf w marker) by omega)
      apply fcost.trans (slack.trans _)
      rw [perDigit_mul hn]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left logle hk) (log_pos (by norm_num)).le
    · exact (vectorOf_inj (by positivity : 0<q*q) marker).injOn)

theorem upper_count {n k q R : ℕ} (hn : 0<n) (hq : 1<q) {κ t : ℝ} (hk : 0≤κ)
    (ht : 0≤t) (room : R<(q*q)^k) :
    count n (q*q) κ R ≤ (exp (t*perDigit n q κ)*partition (coarse q) t)^(n*k) := by
  have hQ : 1<q*q := by nlinarith
  let W := univ.filter (fun w : Fin (n*k)→Fin (q*q) => wordSum (coarse q) w ≤ (n*k:ℕ)*perDigit n q κ)
  have surj : Set.SurjOn (fun w : Fin (n*k)→Fin (q*q) => vectorOf (n:=n) (k:=k) w (fun _ => 0)) (↑W) (↑(points n (q*q) κ R)) := by
    intro x hx
    obtain ⟨len,mem⟩ := mem_points.mp hx
    obtain ⟨w,rfl⟩ := vectorOf_surj (by omega : 0<q*q) x (fun i => lt_of_le_of_lt
      (single_le_sum (f:=x) (fun _ _ => Nat.zero_le _) (mem_univ i)) (len.trans_lt room))
    refine ⟨w,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    unfold member at mem
    rw [vector_coarse hQ] at mem
    push_cast at mem
    apply mem.trans
    rw [perDigit_mul hn]
    unfold budget
    apply div_le_div_of_nonneg_right _ (log_pos (by norm_num)).le
    apply mul_le_mul_of_nonneg_left _ hk
    apply log_le_log (by positivity)
    exact_mod_cast (show 1+raw (vectorOf w (fun _ => 0))≤(q*q)^k by omega)
  letI : NeZero (q*q) := ⟨by omega⟩
  have upper := coarse_upper (coarse q) (n*k) ((n*k:ℕ)*perDigit n q κ) t ht
  have c : count n (q*q) κ R ≤ (W.card:ℝ) := by unfold count;exact_mod_cast card_le_card_of_surjOn _ surj
  refine c.trans (upper.trans_eq ?_)
  rw [mul_pow,←exp_nat_mul]
  congr 2
  ring

/-- A bound against the strictly smaller ball also controls prefixes ending inside a tie. -/
theorem power_saving {n q : ℕ} (hn : 0<n) {κ : ℝ} (hk : 1≤κ) (large : 16*κ^2≤q) :
    ∃ δ C : ℝ, 0<δ ∧ 0<C ∧ ∀ᶠ R : ℕ in atTop,
      count n (q*q) κ R*(R:ℝ)^δ ≤ C*count n q κ (R-1) := by
  have qr : (16:ℝ)≤q := by nlinarith [sq_nonneg (κ-1)]
  have hq : 1<q := by exact_mod_cast (show (1:ℝ)<q by linarith)
  have hQ : 1<q*q := by nlinarith
  letI : NeZero (q*q) := ⟨by omega⟩
  obtain ⟨lo,hi,gap,nn⟩ := costs hq
  have zero : middle q 0=0 := by simp [middle,fine,coarse,splitDigit]
  obtain ⟨b,interior⟩ := budget_interior hn hk large
  obtain ⟨t,U,G,F,ht,hU,Gdef,hG,gapF,event⟩ :=
    rates _ _ _ lo hi gap nn 0 zero b interior
  let Q : ℝ := (q*q:ℕ)
  have Q1 : 1<Q := by dsimp [Q];exact_mod_cast hQ
  have nR : (0:ℝ)<n := by exact_mod_cast hn
  have Fp := hG.trans gapF
  have ratio := (one_lt_div hG).mpr gapF
  let δ := (n:ℝ)*log (F/G)/log Q
  have dp : 0<δ := div_pos (mul_pos nR (log_pos ratio)) (log_pos Q1)
  have scale : Q^δ=(F/G)^n := by
    rw [rpow_def_of_pos (by linarith),←exp_log (pow_pos (div_pos Fp hG) n),log_pow]
    congr 1
    dsimp [δ]
    field_simp [(log_pos Q1).ne']
  let c := 2*n+1
  have pad : 2*n < (q*q)^c := by
    have e := (2*n).lt_two_pow_self
    exact e.trans_le ((Nat.pow_le_pow_left (by omega : 2≤q*q) _).trans
      (Nat.pow_le_pow_right (by omega) (show 2*n≤c by dsimp [c];omega)))
  obtain ⟨m0,hm⟩ := eventually_atTop.mp event
  obtain ⟨m1,hm1⟩ := exists_nat_ge (1/(perDigit n q κ-U))
  let cst := 2*F^(n*(c+1))
  refine ⟨δ,cst,dp,by dsimp [cst];positivity,?_⟩
  filter_upwards [eventually_ge_atTop ((q*q)^(max m0 m1+c))] with R hr
  have Rpos : 0<R := (pow_pos (by omega : 0<q*q) _).trans_le hr
  let k := Nat.log (q*q) R-c
  have logge := Nat.le_log_of_pow_le hQ hr
  have H : k+c=Nat.log (q*q) R := by dsimp [k];omega
  have klo : max m0 m1 ≤ k := by dsimp [k];omega
  have km : k≤n*k := by simpa only [one_mul] using Nat.mul_le_mul_right k (show 1≤n by omega)
  have sl : (n*k:ℕ)*U+1 ≤ (n*k:ℕ)*perDigit n q κ := by
    have d : 0<perDigit n q κ-U := sub_pos.mpr hU
    have H1 : (m1:ℝ)≤(n*k:ℕ) := by exact_mod_cast (le_max_right m0 m1).trans (klo.trans km)
    have e := (div_le_iff₀ d).mp (hm1.trans H1)
    linarith
  have small : 2*n*(q*q)^k ≤ R-1 := by
    have tmp := Nat.mul_lt_mul_of_pos_right pad (pow_pos (by omega : 0<q*q) k)
    rw [←pow_add,Nat.add_comm c k,H] at tmp
    have hh := Nat.pow_log_le_self (q*q) Rpos.ne'
    omega
  have lb := (hm _ ((le_max_left m0 m1).trans (klo.trans km))).trans
    (lower_count hn hq (by linarith : 0≤κ) small sl)
  let l := k+c+1
  have rUpper : R<(q*q)^l := by simpa [l,H] using Nat.lt_pow_succ_log_self hQ R
  have ub := upper_count hn hq (by linarith : 0≤κ) ht.le rUpper
  rw [←Gdef] at ub
  have Rr : (R:ℝ) ≤ Q^l := by dsimp [Q];exact_mod_cast rUpper.le
  have rup := rpow_le_rpow (by positivity : (0:ℝ)≤R) Rr dp.le
  rw [←rpow_natCast_mul (by linarith : 0≤Q),mul_comm (l:ℝ),rpow_mul_natCast (by linarith : 0≤Q),scale,
    ←pow_mul,div_pow] at rup
  calc
    _ ≤ G^(n*l)*(F^(n*l)/G^(n*l)) := mul_le_mul ub rup (rpow_nonneg (by positivity) _) (pow_nonneg hG.le _)
    _ = F^(n*k)*F^(n*(c+1)) := by
      rw [mul_div_cancel₀ _ (pow_ne_zero _ hG.ne'),←pow_add,←Nat.mul_add]
      congr 2
    _ ≤ cst*count n q κ (R-1) := by
      have mult := mul_le_mul_of_nonneg_right lb (pow_nonneg Fp.le (n*(c+1)))
      dsimp [cst];linarith

def prefixCount {n : ℕ} (q : ℕ) (κ : ℝ) (P : Finset (Fin n→ℕ)) : ℝ := (P.filter (member q κ)).card

theorem prefix_saving {n q : ℕ} (hn : 0<n) {κ : ℝ} (hk : 1≤κ) (large : 16*κ^2≤q) :
    ∃ δ C : ℝ, 0<δ ∧ 0<C ∧ ∀ᶠ R : ℕ in atTop, ∀ P : Finset (Fin n→ℕ),
      ball n (R-1) ⊆ P → P ⊆ ball n R →
      prefixCount (q*q) κ P*(R:ℝ)^δ ≤ C*prefixCount q κ P := by
  obtain ⟨δ,C,hd,hC,event⟩ := power_saving hn hk large
  refine ⟨δ,C,hd,hC,?_⟩
  filter_upwards [event] with R h P lower upper
  have lo : count n q κ (R-1)≤prefixCount q κ P := by
    apply Nat.cast_le.mpr
    exact card_le_card (filter_subset_filter _ lower)
  have hi : prefixCount (q*q) κ P≤count n (q*q) κ R := by
    apply Nat.cast_le.mpr
    exact card_le_card (filter_subset_filter _ upper)
  exact (mul_le_mul_of_nonneg_right hi (rpow_nonneg (by positivity) _)).trans
    (h.trans (mul_le_mul_of_nonneg_left lo hC.le))

theorem nested {n q : ℕ} (hq : 1<q) {κ : ℝ} {x : Fin n→ℕ} (h : member (q*q) κ x) :
    member q κ x := by
  have hQ : 1<q*q := by nlinarith
  let k := raw x+1
  obtain ⟨w,e⟩ := vectorOf_surj (k:=k) (by omega : 0<q*q) x (fun i => by
    have e1 : x i ≤ raw x := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
    have e2 := k.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by omega : 2≤q*q) k)
    exact e1.trans_lt ((Nat.lt_succ_self _).trans e2))
  clear_value k
  subst x
  unfold member at *
  apply le_trans _ h
  apply Nat.cast_le.mpr
  rw [vector_coarse hQ]
  simp only [digitSum,vectorOf,number_pair hq,Nat.digits_zero,List.sum_nil,add_zero]
  rw [sum_row (fun a : Fin (q*q) => splitDigit q a.val)]
  obtain ⟨lo,hi,_,_⟩ := costs hq
  exact sum_le_sum fun j _ => Nat.cast_le (α:=ℝ) |>.mp ((lo (w j)).trans (hi (w j)))

def chainBase (b : ℕ) : ℕ→ℕ
  | 0 => b
  | j+1 => chainBase b j*chainBase b j

theorem chain_ge (b j : ℕ) : b≤chainBase b j := by
  induction j with
  | zero => exact le_refl b
  | succ j ih => exact ih.trans (by change chainBase b j ≤ chainBase b j*chainBase b j;nlinarith [Nat.le_mul_self (chainBase b j)])

def compatible {n : ℕ} (b : ℕ) (κ : ℝ) (e : ℕ→Fin n→ℕ) (time index : ℕ) :=
  ∀ u<time,member (chainBase b index) κ (e u)

def deepest {n : ℕ} (b : ℕ) (κ : ℝ) (e : ℕ→Fin n→ℕ) (time : ℕ) :=
  if h : ∃ i, compatible b κ e time i ∧ ∀ j,compatible b κ e time j → j≤ i then Classical.choose h else 0

def coreCount {n : ℕ} (e : ℕ→Fin n→ℕ) (R : ℕ) : ℝ :=
  ((ball n R).filter (fun x => x∈Set.range e)).card

def positiveCore {n : ℕ} (q : ℕ) (κ : ℝ) (e : ℕ→Fin n→ℕ) :=
  (∀ t,member q κ (e t)) ∧ ∃ η : ℝ, 0<η ∧ ∀ᶠ R : ℕ in atTop, η*count n q κ R ≤ coreCount e R

theorem positive_count {n q R : ℕ} {κ : ℝ} : 0<count n q κ R := by
  have z : (fun _ : Fin n => 0)∈points n q κ R := by simp [mem_points,raw,digitSum,member,budget]
  unfold count
  exact_mod_cast card_pos.mpr ⟨_,z⟩

theorem witness {n q : ℕ} (hn : 0<n) {κ : ℝ} (hk : 1≤κ) (large : 16*κ^2≤q)
    (e : ℕ→Fin n→ℕ) (core : positiveCore q κ e) : ∃ t,¬member (q*q) κ (e t) := by
  by_contra! cover
  obtain ⟨_,η,hη,mass⟩ := core
  obtain ⟨δ,C,hd,hC,saving⟩ := power_saving hn hk large
  have scale : Tendsto (fun R : ℕ => (R:ℝ)^δ) atTop atTop := (tendsto_rpow_atTop hd).comp tendsto_natCast_atTop_atTop
  obtain ⟨R,lb,ub,big⟩ := (mass.and (saving.and (scale.eventually_gt_atTop (C/η)))).exists
  have super : coreCount e R≤count n (q*q) κ R := by
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    obtain ⟨xball,t,rfl⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨xball,cover t⟩
  have monot : count n q κ (R-1) ≤ count n q κ R := by
    apply Nat.cast_le.mpr
    exact card_le_card fun x hx => mem_points.mpr ⟨(mem_points.mp hx).1.trans (Nat.sub_le ..),(mem_points.mp hx).2⟩
  have hbig := (div_lt_iff₀ hη).mp big
  have lt := mul_lt_mul_of_pos_right hbig (positive_count (n:=n) (q:=q) (κ:=κ) (R:=R))
  have up := (mul_le_mul_of_nonneg_right (lb.trans super) (rpow_nonneg (by positivity) δ)).trans
    (ub.trans (mul_le_mul_of_nonneg_left monot hC.le))
  linarith

/-- The deepest compatible language eventually recovers the true index of each
positive-lower-density partial enumeration of the square-base dictionary chain. -/
theorem identifies {n b : ℕ} (hn : 0<n) {κ : ℝ} (hk : 1≤κ) (large : 16*κ^2≤b)
    (i : ℕ) (e : ℕ→Fin n→ℕ) (core : positiveCore (chainBase b i) κ e) :
    ∀ᶠ t : ℕ in atTop, deepest b κ e t=i := by
  have qr : (16:ℝ)≤b := by nlinarith [sq_nonneg (κ-1)]
  have hb : 1<b := by exact_mod_cast (show (1:ℝ)<b by linarith)
  obtain ⟨t,bad⟩ := witness hn hk (large.trans (by exact_mod_cast chain_ge b i)) e core
  filter_upwards [eventually_gt_atTop t] with s hs
  let valid := compatible b κ e s
  have incl {j : ℕ} (hj : valid (j+1)) : valid j := fun t ht => nested (hb.trans_le (chain_ge b j)) (hj t ht)
  have mono : Antitone valid := antitone_nat_of_succ_le (fun j => incl)
  have good : valid i := fun t _ => core.1 t
  have high j (ok : valid j) : j≤ i := by
    by_contra! hj
    exact bad ((mono (by omega : i+1≤j) ok) t hs)
  have h : ∃ j,valid j ∧ ∀ l,valid l → l≤j := ⟨i,good,high⟩
  unfold deepest
  rw [dif_pos h]
  have spec := Classical.choose_spec h
  exact le_antisymm (high _ spec.1) (spec.2 i good)

end AbelianDensity
