module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
namespace BernoulliTypeMulticover
open Finset

/-- Potential is positive precisely while a right vertex still needs neighbors. -/
def deficit (k c : ℕ) : ℚ := if c<k then 2^(k-c) else 0

theorem deficit_nonneg (k c) : 0≤deficit k c := by unfold deficit;split <;> positivity

theorem deficit_halves (k c) : 2*deficit k (c+1) ≤ deficit k c := by
  unfold deficit
  by_cases hit : c+1<k
  · have old : c<k := by omega
    have e : k-c=(k-(c+1))+1 := by omega
    simp only [hit,old,ite_true,e,pow_succ]
    ring_nf
    rfl
  · simp only [hit,ite_false,mul_zero]
    split <;> positivity

variable {U V : Type} [DecidableEq U]

def need (rows : V → Finset U) (k : ℕ) (chosen : Finset U) (v : V) :=
  deficit k ((rows v) ∩ chosen).card

def potential (right : Finset V) (rows : V → Finset U) (k : ℕ) (chosen : Finset U) : ℚ :=
  ∑ v∈right, need rows k chosen v

def score (right : Finset V) (rows : V → Finset U) (k : ℕ) (chosen : Finset U) (u : U) : ℚ :=
  ∑ v∈right, if u∈rows v \ chosen then need rows k chosen v else 0

theorem local_drop (rows : V → Finset U) (k : ℕ) (chosen : Finset U) (u : U) (v : V) :
    2*need rows k (insert u chosen) v ≤ 2*need rows k chosen v -
    (if u∈rows v \ chosen then need rows k chosen v else 0) := by
  by_cases h : u∈rows v \ chosen
  · obtain ⟨inRow,new⟩ := mem_sdiff.mp h
    have sets : rows v ∩ insert u chosen = insert u (rows v ∩ chosen) := by
      ext a
      by_cases e : a=u <;> simp [e,inRow]
    have fresh : u∉rows v ∩ chosen := by simp [new]
    simp only [h,ite_true,need,sets,card_insert_of_notMem fresh]
    linarith [deficit_halves k ((rows v)∩chosen).card]
  · have sets : rows v ∩ insert u chosen=rows v ∩ chosen := by
      ext a
      by_cases e : a=u
      · subst a
        simp_all
      · simp [e]
    simp [h,need,sets]

theorem step_drop (right : Finset V) (rows : V → Finset U) (k : ℕ) (chosen : Finset U) (u : U) :
    2*potential right rows k (insert u chosen) ≤ 2*potential right rows k chosen-score right rows k chosen u := by
  simp only [potential,score,mul_sum,←sum_sub_distrib]
  exact sum_le_sum fun v _ => local_drop rows k chosen u v

theorem score_sum (left : Finset U) (right : Finset V) (rows : V → Finset U)
    (inside : ∀ v∈right,rows v ⊆ left) (k : ℕ) (chosen : Finset U) :
    ∑ u∈left,score right rows k chosen u =
    ∑ v∈right,((rows v \ chosen).card:ℚ)*need rows k chosen v := by
  unfold score
  rw [sum_comm]
  apply sum_congr rfl
  intro v hv
  have sub : rows v \ chosen ⊆ left := fun x h => inside _ hv (mem_sdiff.mp h).1
  rw [←sum_filter]
  have sets : left.filter (fun u => u∈rows v \ chosen) = rows v \ chosen := by ext x;simp only [mem_filter];exact and_iff_right_of_imp (sub (x:=x))
  rw [sets,sum_const,nsmul_eq_mul]

theorem score_bound (left : Finset U) (right : Finset V) (rows : V → Finset U)
    (inside : ∀ v∈right,rows v ⊆ left) (k r : ℕ) (degree : ∀ v∈right,k+r≤(rows v).card)
    (chosen : Finset U) : (r:ℚ)*potential right rows k chosen ≤ ∑ u∈left,score right rows k chosen u := by
  rw [score_sum left right rows inside,potential,mul_sum]
  apply sum_le_sum
  intro v hv
  by_cases active : ((rows v) ∩ chosen).card<k
  · have counts := card_sdiff_add_card_inter (rows v) chosen
    have d := degree v hv
    have enough : r≤((rows v) \ chosen).card := by omega
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast enough) (deficit_nonneg _ _)
  · simp [need,deficit,active]

/-- A greedy insertion decays the sum of deficits by the same factor at
every stage, even though elements are picked without replacement. -/
theorem choose_steps (left : Finset U) (nonempty : left.Nonempty) (right : Finset V) (rows : V → Finset U)
    (inside : ∀ v∈right,rows v ⊆ left) (k r : ℕ) (degree : ∀ v∈right,k+r≤(rows v).card)
    (radius : r≤left.card) (L : ℕ) :
    ∃ chosen ⊆ left, chosen.card≤L ∧ potential right rows k chosen ≤
      (1-(r:ℚ)/(2*left.card))^L * (right.card:ℚ)*2^k := by
  classical
  have pos : 0<(left.card:ℚ) := by exact_mod_cast card_pos.mpr nonempty
  have R : (r:ℚ)≤left.card := by exact_mod_cast radius
  have factor : 0≤1-(r:ℚ)/(2*left.card) := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  induction L with
  | zero =>
    refine ⟨∅,empty_subset _,by simp,?_⟩
    by_cases z : k=0
    · subst k;simp [potential,need,deficit]
    · simp [potential,need,deficit,Nat.zero_lt_of_ne_zero z]
  | succ L ih =>
    obtain ⟨s,hs,length,bound⟩ := ih
    obtain ⟨u,hu,great⟩ := left.exists_max_image (score right rows k s) nonempty
    refine ⟨insert u s,insert_subset hu hs,(card_insert_le _ _).trans (Nat.succ_le_succ length),?_⟩
    have scoremax : (r:ℚ)*potential right rows k s ≤ (left.card:ℚ)*score right rows k s u := by
      calc
        _ ≤ _ := score_bound left right rows inside k r degree s
        _ ≤ ∑ _x∈left, score right rows k s u := sum_le_sum (fun x hx => great x hx)
        _ = _ := by simp
    have data := step_drop right rows k s u
    have drop : potential right rows k (insert u s) ≤ (1-(r:ℚ)/(2*left.card))*potential right rows k s := by
      have ss : (r:ℚ)*potential right rows k s / left.card ≤ score right rows k s u :=
        (div_le_iff₀ pos).mpr (by simpa [mul_comm] using scoremax)
      linarith only [data,ss,show (r:ℚ)/(2*left.card)*potential right rows k s =
        ((r:ℚ)*potential right rows k s / left.card)/2 by ring]
    apply drop.trans
    convert mul_le_mul_of_nonneg_left bound factor using 1; ring

theorem decay_by_half (z : ℚ) (lo : 0≤z) (hi : z≤1) (t : ℕ) (enough : 1≤(t:ℚ)*z) :
    (1-z)^t≤1/2 := by
  have pos : 0≤1-z := sub_nonneg.mpr hi
  have tw : (2:ℚ)≤(1+z)^t := (by linarith : 2≤1+(t:ℚ)*z).trans (one_add_mul_le_pow (by linarith) t)
  have product : (1-z)^t*(1+z)^t ≤ 1 := by
    rw [←mul_pow]
    exact pow_le_one₀ (mul_nonneg pos (by linarith)) (by nlinarith [sq_nonneg z])
  linarith only [product,mul_le_mul_of_nonneg_left tw (pow_nonneg pos t)]

/-- With at most 2^m right vertices, r spare neighbors per row beyond the
target k, and t r ≥ 2|left|, a single set of at most t(m+k+1) selected vertices
has at least k different neighbors in every row. -/
theorem multicover (left : Finset U) (right : Finset V) (rows : V → Finset U)
    (inside : ∀ v∈right,rows v⊆left) (k r t m : ℕ) (degree : ∀ v∈right,k+r≤(rows v).card)
    (num : right.card≤2^m) (budget : 2*left.card≤t*r) :
    ∃ chosen ⊆ left, chosen.card≤t*(m+k+1) ∧ ∀ v∈right,k≤((rows v) ∩ chosen).card := by
  classical
  rcases right.eq_empty_or_nonempty with rfl|someRight
  · exact ⟨∅,empty_subset _,by simp,by simp⟩
  obtain ⟨v,hv⟩ := someRight
  have rad : r≤left.card := (Nat.le_add_left _ _).trans ((degree v hv).trans (card_le_card (inside v hv)))
  by_cases nonempty : left.Nonempty
  · let z : ℚ := (r:ℚ)/(2*left.card)
    have pos : 0<(left.card:ℚ) := by exact_mod_cast card_pos.mpr nonempty
    have lo : 0≤z := div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) pos.le)
    have hi : z≤1 := (div_le_iff₀ (by positivity)).mpr (by
      have : (r:ℚ)≤left.card := by exact_mod_cast rad
      linarith)
    have enough : 1≤(t:ℚ)*z := by
      dsimp [z];rw [←mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
      exact_mod_cast budget
    have half := decay_by_half z lo hi t enough
    obtain ⟨B,within,size,pot⟩ := choose_steps left nonempty right rows inside k r degree rad (t*(m+k+1))
    refine ⟨B,within,size,?_⟩
    have bound : potential right rows k B < 1 := by
      change _ ≤ (1-z)^(t*(m+k+1)) * (right.card:ℚ)*2^k at pot
      rw [pow_mul] at pot
      have powbound := pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr hi) t) half (m+k+1)
      have C : (right.card:ℚ)≤2^m := by exact_mod_cast num
      calc
        _ ≤ _ := pot
        _ ≤ ((1:ℚ)/2)^(m+k+1)*2^m*2^k := by gcongr
        _ < 1 := by rw [one_div, inv_pow, pow_add, pow_add];norm_num;field_simp;ring_nf;norm_num
    intro w hw
    by_contra! tooSmall
    have lower : (1:ℚ) ≤ need rows k B w := by
      simp only [need,deficit,tooSmall,ite_true]
      exact one_le_pow₀ (by norm_num)
    have included : need rows k B w ≤ potential right rows k B :=
      single_le_sum (fun i _ => deficit_nonneg _ _) hw
    linarith
  · have eq : left=∅ := not_nonempty_iff_eq_empty.mp nonempty
    have small := (degree v hv).trans (card_le_card (inside v hv))
    rw [eq,card_empty] at small
    have zero : k=0 := by omega
    exact ⟨∅,empty_subset _,by simp,by simp [zero]⟩

/-- The left set can be padded to any prescribed size between the greedy
budget and the original type-class size. -/
theorem multicover_exact (left : Finset U) (right : Finset V) (rows : V → Finset U)
    (inside : ∀ v∈right,rows v⊆left) (k r t m L : ℕ) (degree : ∀ v∈right,k+r≤(rows v).card)
    (num : right.card≤2^m) (budget : 2*left.card≤t*r) (small : t*(m+k+1)≤L) (large : L≤left.card) :
    ∃ chosen ⊆ left, chosen.card=L ∧ ∀ v∈right,k≤((rows v) ∩ chosen).card := by
  obtain ⟨B,sub,count,meets⟩ := multicover left right rows inside k r t m degree num budget
  obtain ⟨C,hBC,hCL,size⟩ := exists_subsuperset_card_eq sub (count.trans small) large
  exact ⟨C,hCL,size,fun v hv => (meets v hv).trans (card_le_card
    (fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).1,hBC (mem_inter.mp hx).2⟩))⟩

end BernoulliTypeMulticover
