module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section

section
namespace DiskSelection
abbrev Point := ℝ × ℝ
abbrev Dir := Fin 5
def vec (i : Dir) : Point := ![(3,0),(1,3),(-3,2),(-3,-2),(1,-3)] i
def dot (u v : Point) := u.1*v.1+u.2*v.2
def sz (v : Point) := max |v.1| |v.2|
def cross (i j : Dir) : Prop := j=i+2 ∨ j=i+3
instance (i j : Dir) : Decidable (cross i j) := inferInstanceAs (Decidable (_ ∨ _))
def near (R : ℝ) (i : Dir) (p : Point) := sz (p-R • vec i) ≤ R/1000
def hits (x p q : Point) : Prop := dot (p-x) (q-x) ≤ 0

theorem sz_nonneg (u : Point) : 0 ≤ sz u := (abs_nonneg u.1).trans (le_max_left ..)
theorem sz_neg (u : Point) : sz (-u) = sz u := by simp [sz]
theorem sz_add (u v : Point) : sz (u+v) ≤ sz u+sz v := by
  apply max_le <;> apply (abs_add_le ..).trans
  · exact add_le_add (le_max_left ..) (le_max_left ..)
  · exact add_le_add (le_max_right ..) (le_max_right ..)
theorem sz_sub (u v : Point) : sz (u-v) ≤ sz u+sz v := by
  simpa only [sub_eq_add_neg,sz_neg] using sz_add u (-v)
theorem sz_smul (t : ℝ) (u : Point) : sz (t • u)=|t| * sz u := by
  simp [sz,abs_mul,mul_max_of_nonneg,abs_nonneg,smul_eq_mul]
theorem dot_comm (u v : Point) : dot u v = dot v u := by unfold dot; ring
theorem dot_add_left (u v w : Point) : dot (u+v) w=dot u w+dot v w := by simp [dot]; ring
theorem dot_add_right (u v w : Point) : dot u (v+w)=dot u v+dot u w := by simp [dot]; ring
theorem dot_smul_left (t : ℝ) (u v : Point) : dot (t • u) v=t*dot u v := by simp [dot,smul_eq_mul];ring
theorem dot_smul_right (t : ℝ) (u v : Point) : dot u (t • v)=t*dot u v := by simp [dot,smul_eq_mul];ring
theorem dot_sub_left (u v w : Point) : dot (u-v) w=dot u w-dot v w := by simp [dot];ring
theorem dot_sub_right (u v w : Point) : dot u (v-w)=dot u v-dot u w := by simp [dot];ring
theorem dot_bound (u v : Point) {A B : ℝ} (a : sz u ≤ A) (b : sz v ≤ B) : |dot u v|≤2*A*B := by
  have t := (abs_add_le (u.1*v.1) (u.2*v.2))
  rw [abs_mul,abs_mul] at t
  have h₁ := mul_le_mul ((le_max_left ..).trans a) ((le_max_left ..).trans b) (abs_nonneg v.1) ((sz_nonneg u).trans a)
  have h₂ := mul_le_mul ((le_max_right ..).trans a) ((le_max_right ..).trans b) (abs_nonneg v.2) ((sz_nonneg u).trans a)
  unfold dot; linarith
theorem dot_self (x : Point) : sz x ^ 2 ≤ dot x x := by
  unfold sz dot; rcases le_total |x.1| |x.2| with h|h
  · rw [max_eq_right h,sq_abs]; nlinarith [sq_nonneg x.1]
  · rw [max_eq_left h,sq_abs]; nlinarith [sq_nonneg x.2]
theorem vec_bound (i : Dir) : sz (vec i)≤3 := by fin_cases i <;> norm_num [vec,sz]
theorem aligned {i j : Dir} (h : ¬cross i j) : 1≤dot (vec i) (vec j) := by
  fin_cases i <;> fin_cases j <;> norm_num [cross,vec,dot,Fin.reduceFinMk] at *
theorem back_dirs (x : Point) : ∃ a b : Dir, a≠b ∧ dot x (vec a)≤ -sz x/3 ∧ dot x (vec b)≤ -sz x/3 := by
  rcases x with ⟨u,v⟩
  by_cases up : 0≤u <;> by_cases vp : 0≤v
  · by_cases sm : v≤u
    · exact ⟨2,3,by decide,by simp [dot,vec,sz,abs_of_nonneg up,abs_of_nonneg vp,max_eq_left sm];linarith,
        by simp [dot,vec,sz,abs_of_nonneg up,abs_of_nonneg vp,max_eq_left sm];linarith⟩
    · exact ⟨3,4,by decide,by simp [dot,vec,sz,abs_of_nonneg up,abs_of_nonneg vp,max_eq_right (le_of_not_ge sm)];linarith,
        by simp [dot,vec,sz,abs_of_nonneg up,abs_of_nonneg vp,max_eq_right (le_of_not_ge sm)];linarith⟩
  · by_cases sm : -v≤u
    · exact ⟨2,3,by decide,by simp [dot,vec,sz,abs_of_nonneg up,abs_of_neg (lt_of_not_ge vp),max_eq_left sm];linarith,
        by simp [dot,vec,sz,abs_of_nonneg up,abs_of_neg (lt_of_not_ge vp),max_eq_left sm];linarith⟩
    · exact ⟨2,1,by decide,by simp [dot,vec,sz,abs_of_nonneg up,abs_of_neg (lt_of_not_ge vp),max_eq_right (le_of_not_ge sm)];linarith,
        by simp [dot,vec,sz,abs_of_nonneg up,abs_of_neg (lt_of_not_ge vp),max_eq_right (le_of_not_ge sm)];linarith⟩
  · by_cases sm : v≤ -3*u
    · refine ⟨0,4,by decide,?_,?_⟩ <;> simp [dot,vec,sz,abs_of_neg (lt_of_not_ge up),abs_of_nonneg vp,max_def] <;> split <;> linarith
    · refine ⟨3,4,by decide,?_,?_⟩ <;> simp [dot,vec,sz,abs_of_neg (lt_of_not_ge up),abs_of_nonneg vp,max_def] <;> split <;> linarith
  · by_cases sm : -v≤ -3*u
    · refine ⟨0,1,by decide,?_,?_⟩ <;> simp [dot,vec,sz,abs_of_neg (lt_of_not_ge up),abs_of_neg (lt_of_not_ge vp),max_def] <;> split <;> linarith
    · refine ⟨2,1,by decide,?_,?_⟩ <;> simp [dot,vec,sz,abs_of_neg (lt_of_not_ge up),abs_of_neg (lt_of_not_ge vp),max_def] <;> split <;> linarith

theorem near_size {R : ℝ} {i : Dir} {p : Point} (rp : 0<R) (h : near R i p) : sz p ≤ 4*R := by
  have v := sz_add (p-R • vec i) (R • vec i)
  rw [sub_add_cancel,sz_smul,abs_of_pos rp] at v
  linarith [show sz (p-R • vec i)≤R/1000 from h,mul_le_mul_of_nonneg_left (vec_bound i) rp.le]

theorem small_miss {R S : ℝ} {i j : Dir} {p q x : Point} (rp : 0<R) (sp : 0<S)
    (a : near R i p) (b : near S j q) (lo : 1000*R≤sz x) (lo' : 1000*S≤sz x) : ¬hits x p q := by
  have xp : 0<sz x := by linarith
  have ap : sz p≤sz x/100 := by linarith [near_size rp a]
  have bp : sz q≤sz x/100 := by linarith [near_size sp b]
  have pq := (abs_le.mp (dot_bound p q ap bp)).1
  have px := (abs_le.mp (dot_bound p x ap le_rfl)).2
  have xq := (abs_le.mp (dot_bound x q le_rfl bp)).2
  unfold hits; rw [dot_sub_left,dot_sub_right,dot_sub_right]
  nlinarith [dot_self x,sq_pos_of_pos xp]

theorem outer_error {R : ℝ} {i : Dir} {p x : Point} (a : near R i p) (hi : 1000*sz x≤R) :
    sz (p-x-R • vec i)≤R/500 := by
  rw [sub_right_comm]
  linarith [sz_sub (p-R • vec i) x,show sz (p-R • vec i)≤R/1000 from a]

theorem large_miss {R S : ℝ} {i j : Dir} {p q x : Point} (rp : 0<R) (sp : 0<S)
    (a : near R i p) (b : near S j q) (hi : 1000*sz x≤R) (hi' : 1000*sz x≤S) (good : ¬cross i j) : ¬hits x p q := by
  let e := p-x-R • vec i
  let f := q-x-S • vec j
  have E : sz e≤R/500 := outer_error a hi
  have F : sz f≤S/500 := outer_error b hi'
  have A := (abs_le.mp (dot_bound (vec i) f (vec_bound i) F)).1
  have B := (abs_le.mp (dot_bound e (vec j) E (vec_bound j))).1
  have C := (abs_le.mp (dot_bound e f E F)).1
  have D := mul_le_mul_of_nonneg_left (aligned good) (mul_nonneg rp.le sp.le)
  have L : p-x=R • vec i+e := by dsimp [e]; abel
  have M : q-x=S • vec j+f := by dsimp [f]; abel
  unfold hits; rw [L,M,dot_add_left,dot_add_right,dot_add_right,dot_smul_left,dot_smul_left,dot_smul_right,dot_smul_right]
  nlinarith [mul_le_mul_of_nonneg_left A rp.le,mul_le_mul_of_nonneg_left B sp.le,mul_pos rp sp]

theorem mixed_miss {R S : ℝ} {i j : Dir} {p q x : Point} (rp : 0<R) (sp : 0<S)
    (a : near R i p) (b : near S j q) (lo : 1000*R≤sz x) (hi : 1000*sz x≤S)
    (good : dot x (vec j)≤ -sz x/3) : ¬hits x p q := by
  let f := q-x-S • vec j
  have M : q-x=S • vec j+f := by dsimp [f]; abel
  have F : sz f≤S/500 := outer_error b hi
  have ap : sz p≤sz x/100 := by linarith [near_size rp a]
  have A := (abs_le.mp (dot_bound p (vec j) ap (vec_bound j))).1
  have B := (abs_le.mp (dot_bound (p-x) f ((sz_sub p x).trans (add_le_add ap (le_refl (sz x)))) F)).1
  unfold hits; rw [M,dot_add_right,dot_smul_right,dot_sub_left]
  nlinarith [mul_le_mul_of_nonneg_left A sp.le,mul_le_mul_of_nonneg_left good sp.le,
    mul_pos sp (show 0<sz x by linarith)]
end DiskSelection
end

section
namespace DiskSelection
open Finset
abbrev Layer := Fin 100
abbrev Label := Layer × Dir
def radius (k : Layer) : ℝ := 1000*1000000^(k:ℕ)
theorem radius_lb (k : Layer) : 1000≤radius k := by
  have h : (1:ℝ) ≤ 1000000^(k:ℕ) := one_le_pow₀ (by norm_num)
  unfold radius;linarith
theorem radius_pos (k : Layer) : 0<radius k := by linarith [radius_lb k]
theorem separated {k l : Layer} (lt : k<l) : 1000000*radius k≤radius l := by
  have h := pow_le_pow_right₀ (show (1:ℝ)≤1000000 by norm_num) (show (k:ℕ)+1≤(l:ℕ) from lt)
  rw [pow_succ] at h
  unfold radius;linarith

inductive Band | small | large | middle deriving DecidableEq
def band (x : Point) (k : Layer) : Band :=
  if 1000*radius k≤sz x then .small else if 1000*sz x≤radius k then .large else .middle
theorem is_small {x : Point} {k : Layer} (h : band x k=.small) : 1000*radius k≤sz x := by
  unfold band at h; split_ifs at h <;> simp_all
theorem is_large {x : Point} {k : Layer} (h : band x k=.large) : 1000*sz x≤radius k := by
  unfold band at h; split_ifs at h <;> simp_all
theorem is_middle {x : Point} {k : Layer} (h : band x k=.middle) : sz x<1000*radius k ∧ radius k<1000*sz x := by
  unfold band at h; split_ifs at h <;> simp_all
theorem middle_unique {x : Point} {k l : Layer} (a : band x k=.middle) (b : band x l=.middle) : k=l := by
  rcases lt_trichotomy k l with h|h|h
  · linarith [(is_middle a).1,(is_middle b).2,separated h]
  · exact h
  · linarith [(is_middle b).1,(is_middle a).2,separated h]

def permitted (c d : Band) (a b i j : Dir) : Prop :=
  match c,d with
  | .small,.small => False
  | .large,.large => cross i j
  | .small,.large => j≠a ∧ j≠b
  | .large,.small => i≠a ∧ i≠b
  | _,_ => True
instance (c d : Band) (a b i j : Dir) : Decidable (permitted c d a b i j) := by
  cases c <;> cases d <;> unfold permitted <;> infer_instance

def weight (c d : Band) : ℝ := if c=d then 1 else 0
def allowance (x : Point) (a b : Dir) (i j : Label) : ℝ :=
  if permitted (band x i.1) (band x j.1) a b i.2 j.2 then 1 else 0

theorem hits_allowed {x p q : Point} {i j : Label} {a b : Dir}
    (pa : dot x (vec a)≤ -sz x/3) (pb : dot x (vec b)≤ -sz x/3)
    (np : near (radius i.1) i.2 p) (nq : near (radius j.1) j.2 q) (disk : hits x p q) :
    permitted (band x i.1) (band x j.1) a b i.2 j.2 := by
  have ri := radius_pos i.1
  have rj := radius_pos j.1
  have rev : hits x q p := by unfold hits; rw [dot_comm]; exact disk
  cases c : band x i.1 <;> cases d : band x j.1 <;> simp only [permitted]
  · exact small_miss ri rj np nq (is_small c) (is_small d) disk
  · constructor <;> intro eq
    · exact mixed_miss ri rj np nq (is_small c) (is_large d) (eq ▸ pa) disk
    · exact mixed_miss ri rj np nq (is_small c) (is_large d) (eq ▸ pb) disk
  · constructor <;> intro eq
    · exact mixed_miss rj ri nq np (is_small d) (is_large c) (eq ▸ pa) rev
    · exact mixed_miss rj ri nq np (is_small d) (is_large c) (eq ▸ pb) rev
  · by_contra h; exact large_miss ri rj np nq (is_large c) (is_large d) h disk

theorem dir_cross (i : Dir) : ∑ j : Dir,(if cross i j then (1:ℝ) else 0)=2 := by
  have card : ∀ l : Dir,(univ.filter (cross l)).card=2 := by decide
  simp [card]
theorem dir_except {a b : Dir} (ne : a≠b) : ∑ i : Dir,(if i≠a ∧ i≠b then (1:ℝ) else 0)=3 := by
  have point (i : Dir) : (if i≠a ∧ i≠b then (1:ℝ) else 0)=
      1-(if i=a then 1 else 0)-(if i=b then 1 else 0) := by
    by_cases ia : i=a <;> by_cases ib : i=b <;> simp_all
  simp_rw [point]; simp [Finset.sum_sub_distrib]; norm_num

def pairBound (c d : Band) : ℝ := 10*weight c .large*weight d .large+
  15*weight c .small*weight d .large+15*weight c .large*weight d .small+25*(weight c .middle+weight d .middle)
theorem layer_bound (c d : Band) {a b : Dir} (ne : a≠b) :
    (∑ i : Dir,∑ j : Dir,if permitted c d a b i j then (1:ℝ) else 0) ≤ pairBound c d := by
  have col (i : Dir) : (∑ _ : Dir,if i≠a ∧ i≠b then (1:ℝ) else 0) = 5*(if i≠a ∧ i≠b then 1 else 0) := by
    by_cases h : i≠a ∧ i≠b <;> simp [h]
  cases c <;> cases d <;> simp only [permitted,dir_cross,dir_except ne,col,←Finset.mul_sum]
  all_goals simp [pairBound,weight,dir_except ne] <;> norm_num
def population (x : Point) (c : Band) : ℝ := ∑ k : Layer,weight (band x k) c
theorem split_total (x : Point) : population x .large+population x .small+population x .middle=100 := by
  unfold population
  rw [←sum_add_distrib,←sum_add_distrib]
  have eq (k) : weight (band x k) .large+weight (band x k) .small+weight (band x k) .middle=1 := by
    cases band x k <;> norm_num [weight]
  simp [eq]
theorem pop_nonneg (x : Point) (c : Band) : 0≤population x c := by
  apply sum_nonneg; intro k _; unfold weight;split <;> norm_num
theorem middle_count (x : Point) : population x .middle≤1 := by
  by_cases h : ∃ k, band x k=.middle
  · obtain ⟨k,hk⟩ := h
    have e (j : Layer) : weight (band x j) .middle=(if j=k then 1 else 0) := by
      have iff : band x j=.middle ↔ j=k := ⟨fun a => middle_unique a hk,fun e => e ▸ hk⟩
      simp [weight,iff]
    simp [population,e]
  · push_neg at h; simp [population,weight,h]

theorem sum_layer_bound (x : Point) : ∑ k : Layer,∑ l : Layer,pairBound (band x k) (band x l) ≤117500 := by
  let h := population x .large
  let s := population x .small
  let m := population x .middle
  have total : h+s+m=100 := split_total x
  have mb : m≤1 := middle_count x
  have pos : 0≤h := pop_nonneg x _
  have mp : 0≤m := pop_nonneg x _
  have expand : (∑ k : Layer,∑ l : Layer,pairBound (band x k) (band x l))=10*h^2+30*h*s+5000*m := by
    dsimp [h,s,m,population,pairBound]
    simp only [mul_add,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    ring
  rw [expand]; nlinarith [sq_nonneg (h-75),mul_nonneg pos mp,congrArg (fun y : ℝ => 30*h*y) total]

theorem total_allowance (x : Point) {a b : Dir} (ne : a≠b) : (∑ i : Label,∑ j : Label,allowance x a b i j)≤117500 := by
  simp_rw [Fintype.sum_prod_type]
  calc
    _ = ∑ k : Layer,∑ l : Layer,∑ i : Dir,∑ j : Dir,allowance x a b (k,i) (l,j) := by
      apply sum_congr rfl; intro k _; rw [Finset.sum_comm]
    _ ≤ ∑ k : Layer,∑ l : Layer,pairBound (band x k) (band x l) :=
      sum_le_sum (fun k _ => sum_le_sum (fun l _ => layer_bound _ _ ne))
    _ ≤ _ := sum_layer_bound x

end DiskSelection
end

section
namespace DiskSelection
open Set Finset MeasureTheory Filter
open scoped ContDiff ENNReal
def center (i : Label) : Point := radius i.1 • vec i.2
def bump (c : ℝ) : ContDiffBump c := ⟨1/2,1,by norm_num,by norm_num⟩
def piece (i : Label) (p : Point) := (bump (center i).1).normed volume p.1 * (bump (center i).2).normed volume p.2
def component (i : Label) : Measure Point := volume.withDensity (fun p => ENNReal.ofReal (piece i p))
def mix : Measure Point := ENNReal.ofReal (1/500) • Measure.sum component
def density (p : Point) : ℝ := (1/500)*∑ i : Label,piece i p
def event (x : Point) := {pq : Point × Point | hits x pq.1 pq.2}
def depth (μ : Measure Point) (x : Point) := (μ.prod μ).real (event x)

theorem piece_nn (i : Label) (p : Point) : 0≤piece i p := mul_nonneg ((bump _).nonneg_normed _) ((bump _).nonneg_normed _)
theorem piece_smooth (i : Label) : ContDiff ℝ ∞ (piece i) :=
  (((bump _).contDiff_normed (μ:=volume)).comp contDiff_fst).mul (((bump _).contDiff_normed (μ:=volume)).comp contDiff_snd)
theorem close_nonzero {i : Label} {p : Point} (ne : piece i p≠0) : sz (p-center i)<1 := by
  have part (a t : ℝ) (nz : (bump a).normed volume t ≠ 0) : |t-a|<1 := by
    have mem : t ∈ Function.support ((bump a).normed volume) := nz
    rw [(bump a).support_normed_eq] at mem; exact mem
  exact max_lt (part _ _ (left_ne_zero_of_mul ne)) (part _ _ (right_ne_zero_of_mul ne))
theorem piece_compact (i : Label) : HasCompactSupport (piece i) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (center i) 1)
  intro p h
  exact (close_nonzero h).le
theorem piece_integral (i : Label) : ∫ p,piece i p = 1 := by
  simp [piece,Measure.volume_eq_prod,integral_prod_mul,ContDiffBump.integral_normed]
instance component_prob (i : Label) : IsProbabilityMeasure (component i) where
  measure_univ := by
    rw [component,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,←ofReal_integral_eq_lintegral_ofReal
      ((piece_smooth i).continuous.integrable_of_hasCompactSupport (piece_compact i)) (ae_of_all _ (piece_nn i)),
      piece_integral,ENNReal.ofReal_one]
instance mix_prob : IsProbabilityMeasure mix where
  measure_univ := by
    simp [mix,Measure.smul_apply,Measure.sum_apply_of_countable,tsum_fintype,Fintype.card_prod,smul_eq_mul]
    norm_num [one_div,ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<500),ENNReal.inv_mul_cancel]
theorem density_nn (p : Point) : 0≤density p := mul_nonneg (by norm_num) (sum_nonneg (fun i _ => piece_nn i p))
theorem density_smooth : ContDiff ℝ ∞ density := by
  unfold density; exact contDiff_const.mul (ContDiff.sum (fun i _ => piece_smooth i))
theorem den_eq : mix=volume.withDensity (fun p : Point => ENNReal.ofReal (density p)) := by
  ext S hs
  rw [mix,Measure.smul_apply,smul_eq_mul,Measure.sum_apply_of_countable,tsum_fintype,withDensity_apply _ hs]
  simp only [density,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤1/500),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => piece_nn i _)]
  have hm (i : Label) : Measurable (fun p => ENNReal.ofReal (piece i p)) := ENNReal.measurable_ofReal.comp (piece_smooth i).continuous.measurable
  rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ (fun i _ => hm i)),lintegral_finsetSum _ (fun i _ => hm i)]
  simp only [component,withDensity_apply _ hs]
theorem event_meas (x : Point) : MeasurableSet (event x) := by
  apply measurableSet_le _ measurable_const; unfold dot; fun_prop
theorem component_near (i : Label) : ∀ᵐ p ∂component i, near (radius i.1) i.2 p := by
  apply (ae_withDensity_iff (ENNReal.measurable_ofReal.comp (piece_smooth i).continuous.measurable)).2
  apply ae_of_all; intro p h
  have ne : piece i p≠0 := fun e => h (by simp [Function.comp_apply,e])
  exact (close_nonzero ne).le.trans (by linarith [radius_lb i.1])
theorem component_bound {x : Point} {a b : Dir}
    (pa : dot x (vec a)≤ -sz x/3) (pb : dot x (vec b)≤ -sz x/3) (i j : Label) :
    ((component i).prod (component j)).real (event x) ≤ allowance x a b i j := by
  unfold allowance;split
  · exact measureReal_le_one
  · rename_i forbid
    have no : ∀ᵐ z ∂(component i).prod (component j), z ∉ event x := by
      filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := component j)).ae (component_near i),
        (Measure.quasiMeasurePreserving_snd (μ := component i)).ae (component_near j)] with z hp hq
      intro yes; exact forbid (hits_allowed pa pb hp hq yes)
    have zero : ((component i).prod (component j)) (event x)=0 := by simpa using ae_iff.mp no
    simp [measureReal_def,zero]

theorem mixture_depth (x : Point) : depth mix x=
    (1/500:ℝ)^2*∑ i : Label,∑ j : Label,((component i).prod (component j)).real (event x) := by
  unfold depth mix
  rw [Measure.prod_smul_left,Measure.prod_smul_right,Measure.prod_sum]
  simp only [measureReal_ennreal_smul_apply,ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤1/500)]
  rw [measureReal_def,Measure.sum_apply_of_countable,tsum_fintype,ENNReal.toReal_sum (fun i _ => measure_ne_top _ _),Fintype.sum_prod_type]
  simp only [measureReal_def,pow_two,mul_assoc]
theorem uniform_smooth_bound (x : Point) : depth mix x≤47/100 := by
  obtain ⟨a,b,ne,pa,pb⟩ := back_dirs x
  have h := (sum_le_sum (fun i _ => sum_le_sum (fun j _ => component_bound pa pb i j))).trans (total_allowance x ne)
  rw [mixture_depth]; linarith
/-- A smooth probability measure whose diameter-disk depth is uniformly below one half. -/
theorem smooth_counterexample :
    ∃ (μ : Measure Point) (f : Point→ℝ),IsProbabilityMeasure μ ∧ ContDiff ℝ ∞ f ∧
    (∀ p,0≤f p) ∧ μ=volume.withDensity (fun p => ENNReal.ofReal (f p)) ∧
    (⨆ x : Point,(μ.prod μ).real {z : Point×Point | (z.1.1-x.1)*(z.2.1-x.1)+(z.1.2-x.2)*(z.2.2-x.2)≤0})<1/2 := by
  refine ⟨mix,density,inferInstance,density_smooth,density_nn,den_eq,?_⟩
  exact (ciSup_le (fun x => uniform_smooth_bound x)).trans_lt (by norm_num)

end DiskSelection
end

section
namespace DiskSelection
open Set Filter Finset
open scoped Topology
abbrev Config := Label → Point
def det (p q : Point) := p.1*q.2 - p.2*q.1
def area (p q r : Point) := det (q-p) (r-p)
def circleDet (p q r t : Point) :=
  dot (q-p) (q-p)*det (r-p) (t-p) - dot (r-p) (r-p)*det (q-p) (t-p) + dot (t-p) (t-p)*det (q-p) (r-p)

theorem nonzero_dense (F : Config → ℝ) (an : ∀ s,AnalyticAt ℝ F s) (ex : ∃ w,F w≠0) :
    Dense {s | F s≠0} := by
  apply dense_iff_inter_open.mpr
  intro U op ne
  obtain ⟨x,hx⟩ := ne
  by_contra no
  have zero : F =ᶠ[𝓝 x] 0 := by
    filter_upwards [op.mem_nhds hx] with y hy
    by_contra nz
    exact no ⟨y,hy,nz⟩
  have un : AnalyticOnNhd ℝ F Set.univ := fun s _ => an s
  obtain ⟨w,hw⟩ := ex
  exact hw (un.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ x) zero (mem_univ w))

abbrev Tests := (Fin 2 ↪ Label) ⊕ ((Fin 3 ↪ Label) ⊕ (Fin 4 ↪ Label))
def test : Tests → Config → ℝ
  | .inl e, f => (f (e 0)).1-(f (e 1)).1
  | .inr (.inl e), f => area (f (e 0)) (f (e 1)) (f (e 2))
  | .inr (.inr e), f => circleDet (f (e 0)) (f (e 1)) (f (e 2)) (f (e 3))
@[local fun_prop] theorem analytic_coord1 (i : Label) (s : Config) :
    AnalyticAt ℝ (fun s : Config => (s i).1) s :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.proj i : Config →L[ℝ] Point)).analyticAt s
@[local fun_prop] theorem analytic_coord2 (i : Label) (s : Config) :
    AnalyticAt ℝ (fun s : Config => (s i).2) s :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.proj i : Config →L[ℝ] Point)).analyticAt s

theorem test_analytic (t : Tests) (s : Config) : AnalyticAt ℝ (test t) s := by
  rcases t with e|⟨e|e⟩ <;> unfold test <;> simp only [area,det,dot,circleDet,Prod.fst_sub,Prod.snd_sub] <;> fun_prop
theorem test_witness (t : Tests) : ∃ s,test t s≠0 := by
  rcases t with e|⟨e|e⟩
  · let model : Fin 2 → Point := ![(0,0),(1,0)]
    refine ⟨Function.extend (e : Fin 2 → Label) model (fun _ => 0),?_⟩
    norm_num [test,e.injective.extend_apply,model]
  · let model : Fin 3 → Point := ![(0,0),(1,0),(0,1)]
    refine ⟨Function.extend (e : Fin 3 → Label) model (fun _ => 0),?_⟩
    norm_num [test,e.injective.extend_apply,model,area,det]
  · let model : Fin 4 → Point := ![(0,0),(1,0),(0,1),(2,2)]
    refine ⟨Function.extend (e : Fin 4 → Label) model (fun _ => 0),?_⟩
    norm_num [test,e.injective.extend_apply,model,circleDet,dot,det]
theorem general_witness : ∃ s : Config,(∀ i,near (radius i.1) i.2 (s i)) ∧ ∀ t,test t s≠0 := by
  classical
  have op (t : Tests) : IsOpen {s | test t s≠0} :=
    isOpen_ne_fun (continuous_iff_continuousAt.mpr fun s => (test_analytic t s).continuousAt) continuous_const
  have dense : Dense (⋂ t : Tests,{s | test t s≠0}) :=
    dense_iInter_of_isOpen op (fun t => nonzero_dense _ (test_analytic t) (test_witness t))
  let U := ⋂ i : Label,{s : Config | sz (s i-center i)<1}
  have uopen : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_lt _ continuous_const
    unfold sz; fun_prop
  have c : center∈U := by simp [U,sz]
  obtain ⟨s,hs,ht⟩ := dense_iff_inter_open.mp dense U uopen ⟨center,c⟩
  refine ⟨s,fun i => ?_,fun t => Set.mem_iInter.mp ht t⟩
  exact (Set.mem_iInter.mp hs i).le.trans (by linarith [radius_lb i.1])

def rank (i : Label) := (Fintype.equivFin Label i).val
open scoped Classical in
def orderedHits (s : Config) (x : Point) : Finset (Label × Label) :=
  Finset.univ.filter (fun ij => hits x (s ij.1) (s ij.2))
open scoped Classical in
def unorderedHits (s : Config) (x : Point) : Finset (Label × Label) :=
  Finset.univ.filter (fun ij => rank ij.1 < rank ij.2 ∧ hits x (s ij.1) (s ij.2))

theorem ordered_bound {s : Config} (hn : ∀ i,near (radius i.1) i.2 (s i)) (x : Point) :
    (orderedHits s x).card≤117500 := by
  classical
  obtain ⟨a,b,ne,pa,pb⟩ := back_dirs x
  have pointwise (i j : Label) : (if hits x (s i) (s j) then (1:ℝ) else 0)≤ allowance x a b i j := by
    by_cases h : hits x (s i) (s j)
    · simp [allowance,h,hits_allowed pa pb (hn i) (hn j) h]
    · simp [allowance,h]; split <;> norm_num
  have aux := (sum_le_sum (fun i _ => sum_le_sum (fun j _ => pointwise i j))).trans (total_allowance x ne)
  have eq : ((orderedHits s x).card:ℝ)=∑ i : Label, ∑ j : Label,if hits x (s i) (s j) then (1:ℝ) else 0 := by
    rw [orderedHits,Finset.natCast_card_filter,Fintype.sum_prod_type]
  exact_mod_cast eq.trans_le aux

set_option maxRecDepth 10000 in
theorem unordered_bound (s : Config) (x : Point) :
    2*(unorderedHits s x).card≤(orderedHits s x).card := by
  classical
  let u := unorderedHits s x
  let v := u.image Prod.swap
  have memU (ij : Label × Label) : ij∈u ↔ rank ij.1<rank ij.2 ∧ hits x (s ij.1) (s ij.2) := by simp [u,unorderedHits]
  have memV (ij : Label × Label) : ij∈v ↔ ∃ kl∈u,Prod.swap kl=ij := Finset.mem_image
  have memO (ij : Label × Label) : ij∈orderedHits s x ↔ hits x (s ij.1) (s ij.2) := by simp [orderedHits]
  have dis : Disjoint u v := by
    apply Finset.disjoint_left.mpr
    intro ij hi hj
    obtain ⟨kl,hk,rfl⟩ := (memV ij).mp hj
    have h₁ := ((memU _).mp hi).1
    have h₂ := ((memU _).mp hk).1
    exact (lt_asymm h₁ h₂)
  have sub : u∪v ⊆ orderedHits s x := by
    intro ij hi
    apply (memO ij).mpr
    rcases Finset.mem_union.mp hi with h|h
    · exact ((memU _).mp h).2
    · obtain ⟨kl,hk,rfl⟩ := (memV ij).mp h
      have h := ((memU _).mp hk).2
      exact (dot_comm _ _).trans_le h
  have card := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis,show v.card=u.card from Finset.card_image_of_injective u (Equiv.prodComm Label Label).injective] at card
  simpa [two_mul,u] using card

/-- Five hundred distinct points, no collinear triple or cocircular quadruple,
and every query belongs to strictly less than half of the unordered-pair disks. -/
theorem finite_counterexample :
    ∃ s : Config,Function.Injective s ∧ (∀ e : Fin 3 ↪ Label,area (s (e 0)) (s (e 1)) (s (e 2))≠0) ∧
    (∀ e : Fin 4 ↪ Label,circleDet (s (e 0)) (s (e 1)) (s (e 2)) (s (e 3))≠0) ∧
    ∀ x : Point,2*(unorderedHits s x).card<(Fintype.card Label).choose 2 := by
  classical
  obtain ⟨s,hn,ht⟩ := general_witness
  refine ⟨s,?_,fun e => ht (.inr (.inl e)),fun e => ht (.inr (.inr e)),fun x => ?_⟩
  · intro i j eq
    by_contra ne
    let e : Fin 2 ↪ Label := ⟨![i,j],by
      intro a b h
      fin_cases a <;> fin_cases b <;> simp_all⟩
    exact (ht (.inl e)) (by change (s i).1-(s j).1=0; rw [eq,sub_self])
  · exact ((unordered_bound s x).trans (ordered_bound hn x)).trans_lt (by norm_num [Fintype.card_prod,Nat.choose_two_right])
end DiskSelection
end

section
namespace DiskSelection
/-- The dot-product event agrees pointwise with the closed Euclidean disk
whose center is the midpoint and whose radius is half the endpoint distance. -/
theorem hits_iff_closed_disk (x p q : Point) : hits x p q ↔
    (x.1-(p.1+q.1)/2)^2+(x.2-(p.2+q.2)/2)^2 ≤ ((p.1-q.1)^2+(p.2-q.2)^2)/4 := by
  unfold hits dot
  simp only [Prod.fst_sub,Prod.snd_sub]
  constructor <;> intro h <;> nlinarith

theorem area_zero_of_line {p q r n : Point} (nn : n≠0) (pq : dot n p = dot n q)
    (pr : dot n p = dot n r) : area p q r=0 := by
  unfold area det
  simp only [Prod.fst_sub,Prod.snd_sub]
  unfold dot at pq pr
  by_cases h : n.1=0
  · have hn : n.2≠0 := fun e => nn (Prod.ext h e)
    apply (mul_eq_zero.mp (show n.2*((q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1))=0 by
      linear_combination (r.1-p.1)*pq - (q.1-p.1)*pr)).resolve_left hn
  · apply (mul_eq_zero.mp (show n.1*((q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1))=0 by
      linear_combination (q.2-p.2)*pr - (r.2-p.2)*pq)).resolve_left h
theorem circleDet_zero_of_circle {p q r t c : Point}
    (hq : dot (q-c) (q-c)=dot (p-c) (p-c))
    (hr : dot (r-c) (r-c)=dot (p-c) (p-c))
    (ht : dot (t-c) (t-c)=dot (p-c) (p-c)) : circleDet p q r t=0 := by
  unfold circleDet dot det at *
  simp only [Prod.fst_sub,Prod.snd_sub] at *
  linear_combination ((r.1-p.1)*(t.2-p.2)-(r.2-p.2)*(t.1-p.1))*hq -
    ((q.1-p.1)*(t.2-p.2)-(q.2-p.2)*(t.1-p.1))*hr +
    ((q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1))*ht

/-- No line contains any three of these points, no circle contains four,
and no point lies in half the disks determined by the 124750 distinct pairs. -/
theorem finite_geometric_counterexample :
    ∃ s : Config,Function.Injective s ∧
      (∀ (e : Fin 3 ↪ Label) (n : Point) (b : ℝ),n≠0 → ¬∀ k,dot n (s (e k))=b) ∧
      (∀ (e : Fin 4 ↪ Label) (c : Point) (R : ℝ),¬∀ k,dot (s (e k)-c) (s (e k)-c)=R^2) ∧
      ∀ x : Point,2*(unorderedHits s x).card<(Fintype.card Label).choose 2 := by
  obtain ⟨s,inj,tr,qu,hit⟩ := finite_counterexample
  exact ⟨s,inj,fun e n _ nn h => tr e (area_zero_of_line nn ((h 0).trans (h 1).symm) ((h 0).trans (h 2).symm)),
    fun e _ _ h => qu e (circleDet_zero_of_circle ((h 1).trans (h 0).symm) ((h 2).trans (h 0).symm)
      ((h 3).trans (h 0).symm)),hit⟩
end DiskSelection
end
