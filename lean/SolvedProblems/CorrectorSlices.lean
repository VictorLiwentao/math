module

public import SolvedProblems.CorrectorBlocks
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace Corrector
open Polynomial Finset
open scoped Polynomial
abbrev Cube n := Finset (Fin n)
def slice (n j : ℕ) := (univ : Finset (Fin n)).powersetCard j
def sign (b : Bool) : ℤ := if b then -1 else 1
def imbalance {n} (f : Cube n → Bool) (j : ℕ) := ∑ x ∈ slice n j, sign (f x)
def wapb {n} (f : Cube n → Bool) : Prop := ∀ j, |imbalance f j| ≤ 1
def dotSign {n} (x a : Cube n) : ℤ := ∏ i∈a, if i∈x then -1 else 1
def walsh {n} (f : Cube n → Bool) (a : Cube n) := ∑ x, sign (f x)*dotSign x a
def band {n} (f : Cube n → Bool) (h : ℕ) := ∑ a∈slice n h, walsh f a
def exactOrder {n} (f : Cube n → Bool) (k : ℕ) := (∀ h≤k, band f h = 0) ∧ band f (k+1) ≠ 0

theorem all_odd (b j : ℕ) (hj : j < 2^b) : ((2^b-1).choose j)%2=1 := by
  induction b generalizing j with
  | zero =>
    have : j=0 := by simpa using hj
    simp [this]
  | succ b ih =>
    have hp : 0 < 2^b := Nat.pow_pos (by decide)
    let n := 2^(b+1)-1
    have hn : n%2=1 ∧ n/2=2^b-1 := by dsimp [n]; rw [pow_succ]; omega
    have congr := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := j) (p := 2)
    have hj' : j/2<2^b := by rw [pow_succ] at hj; omega
    have hchoose : (1:ℕ).choose (j%2) = 1 := by rcases Nat.mod_two_eq_zero_or_one j with e|e <;> simp [e]
    change (n.choose j)%2=1
    change n.choose j % 2 = _ % 2 at congr
    simpa [hn.1,hn.2,hchoose,ih _ hj'] using congr

theorem choose_slice {n j} (odd : (n.choose j)%2=1) (d : ℤ) (sg : d=1 ∨ d= -1) :
    ∃ P : Finset (Cube n), P⊆slice n j ∧
      (∑ x ∈ slice n j, sign (decide (x ∉ P)))=d := by
  let S := slice n j
  have hcard : S.card = n.choose j := by simp [S,slice]
  let k := if d=1 then (S.card+1)/2 else S.card/2
  have ks : k≤S.card := by dsimp [k]; split <;> omega
  obtain ⟨P,ps,pc⟩ := Finset.exists_subset_card_eq ks
  refine ⟨P,ps,?_⟩
  have sum : (∑ x∈S, sign (decide (x∉P))) = (P.card:ℤ)-(S.card-P.card : ℕ) := by
    have eq x : sign (decide (x∉P)) = (if x∈P then (1:ℤ) else -1) := by by_cases h : x∈P <;> simp [sign,h]
    simp only [eq,Finset.sum_ite,Finset.sum_const,Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr ps,← Finset.sdiff_eq_filter]
    simp [Finset.card_sdiff_of_subset ps,sub_eq_add_neg]
  rw [sum,pc]
  rcases sg with rfl|rfl <;> simp [k] <;> omega

theorem realize {n} (d : Fin (n+1) → ℤ) (sg : ∀ j, d j=1 ∨ d j= -1)
    (odd : ∀ j≤n, (n.choose j)%2=1) :
    ∃ f : Cube n → Bool, wapb f ∧ ∀ j : Fin (n+1), imbalance f j = d j := by
  classical
  choose P sub sums using fun j : Fin (n+1) => choose_slice (odd _ (by omega : j.val≤n)) (d j) (sg j)
  let f (x : Cube n) := decide (x ∉ P ⟨x.card,by have := card_le_univ x; simp at this; omega⟩)
  have ok (j : Fin (n+1)) : imbalance f j=d j := by
    rw [← sums j]
    apply sum_congr rfl
    intro x hx
    have e := (Finset.mem_powersetCard.mp hx).2
    change sign (decide (x ∉ P ⟨x.card,_⟩)) = _
    have eq (hp : x.card<n+1) : (⟨x.card,hp⟩ : Fin (n+1))=j := Fin.ext e
    rw [eq]
  refine ⟨f,?_,ok⟩
  intro j
  by_cases hj : j≤n
  · have e := ok ⟨j,by omega⟩
    rcases sg ⟨j,by omega⟩ with t|t <;> simp_all
  · have es : slice n j=∅ := Finset.powersetCard_eq_empty.mpr (by simpa using (Nat.lt_of_not_ge hj))
    simp [imbalance,es]

noncomputable def transform {n} (f : Cube n → Bool) : ℤ[X] :=
  ∑ a, C (walsh f a)*X^a.card

theorem transform_coeff {n} (f : Cube n → Bool) (h : ℕ) :
    (transform f).coeff h = band f h := by
  classical
  simp only [transform,finsetSum_coeff,coeff_C_mul_X_pow,band]
  rw [← Finset.sum_filter]
  congr 1
  ext a
  simp [slice,eq_comm]

theorem characters {n} (x : Cube n) :
    (∑ a : Cube n, C (dotSign x a)*X^a.card : ℤ[X]) = (1-X)^x.card * (1+X)^(n-x.card) := by
  classical
  let h (i : Fin n) : ℤ := if i∈x then -1 else 1
  have term (a : Cube n) : (∏ i∈a, C (h i)*X : ℤ[X]) = C (dotSign x a)*X^a.card := by
    rw [Finset.prod_mul_distrib,Finset.prod_const]
    congr 1
    exact (map_prod (C : ℤ →+* ℤ[X]) _ _).symm
  rw [← Finset.sum_congr rfl (fun a _ => term a)]
  have expand := Fintype.prod_add (fun i => C (h i)*X : Fin n → ℤ[X]) (fun _ => 1)
  simp only [Finset.prod_const_one,mul_one] at expand
  rw [← expand]
  have on (i) : C (h i)*X+1 = (if i∈x then 1-X else 1+X : ℤ[X]) := by
    by_cases e : i∈x <;> simp [h,e] <;> ring
  simp_rw [on]
  simp [Finset.prod_ite,← Finset.sdiff_eq_filter,Finset.card_sdiff_of_subset (Finset.subset_univ x)]

theorem transform_sum {n} (f : Cube n → Bool) :
    transform f = ∑ j : Fin (n+1), C (imbalance f j)*(1-X)^j.val*(1+X)^(n-j.val) := by
  classical
  have start : transform f = ∑ x, C (sign (f x)) *((1-X)^x.card*(1+X)^(n-x.card)) := by
    simp only [transform,walsh,map_sum,Finset.sum_mul,map_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [← characters x,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [start]
  have filter (j : Fin (n+1)) : slice n j = univ.filter (fun x : Cube n => x.card=j.val) := by ext x; simp [slice]
  simp only [imbalance,filter,map_sum,Finset.sum_mul,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have hx : x.card ≤ n := by simpa using Finset.card_le_univ x
  let i : Fin (n+1) := ⟨x.card,by omega⟩
  rw [Finset.sum_eq_single i]
  · simp [i,mul_assoc]
  · intro b _ ne
    have nb : x.card≠b.val := fun eb => ne (Fin.ext eb.symm)
    simp [nb]
  · simp

theorem hom_expansion (w : List ℤ) (u v : ℤ[X]) :
    hom w u v = ∑ i : Fin w.length, C (w.get i)*u^i.val*v^(w.length-1-i.val) := by
  induction w with
  | nil => simp [hom]
  | cons a w ih =>
    change hom (a::w) u v = ∑ i : Fin (w.length+1), C ((a::w).get i)*u^i.val*v^((a::w).length-1-i.val)
    rw [Fin.sum_univ_succ]
    simp only [hom,ih,Fin.val_zero,pow_zero,mul_one,List.length_cons,Nat.add_sub_cancel,Nat.sub_zero,List.get_cons_zero]
    rw [Finset.mul_sum]
    congr 1
    apply sum_congr rfl
    intro j _
    have get : (a::w).get j.succ = w.get j := rfl
    simp only [Fin.val_succ,get,pow_succ]
    rw [show w.length-(j.val+1)=w.length-1-j.val by omega]
    ring

end Corrector
