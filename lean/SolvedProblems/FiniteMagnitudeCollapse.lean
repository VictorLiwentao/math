module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.Analysis.Convex.TotallyBounded
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

@[expose] public section
noncomputable section

section
namespace SparseCube
open Finset Matrix

abbrev Point (n : ℕ) := Finset (Fin n)
def layer (n k : ℕ) := (Finset.univ : Finset (Point n)).filter (fun x => x.card≤k)
abbrev Vertex (n k : ℕ) := ↥(layer n k)

def changeCount {n : ℕ} (a b : Point n) := (a\b).card + (b\a).card

def similarity (n k : ℕ) (q : ℝ) : Matrix (Vertex n k) (Vertex n k) ℝ :=
  Matrix.of fun a b => q^(changeCount a.val b.val)

def incidence (n k : ℕ) (q : ℝ) : Matrix (Vertex n k) (Vertex n k) ℝ :=
  Matrix.of fun a c => if c.val⊆a.val then q^(a.val.card-c.val.card) else 0

def variance {n k : ℕ} (q : ℝ) (c : Vertex n k) := (1-q^2)^c.val.card

theorem sum_subsets {n k : ℕ} (a : Point n) (ha : a.card≤k) (f : Point n → ℝ) :
    (∑ c : Vertex n k, if c.val⊆a then f c.val else 0) = ∑ c∈a.powerset,f c := by
  classical
  rw [←Finset.attach_eq_univ,Finset.sum_attach (layer n k) (fun c => if c⊆a then f c else 0)]
  rw [←Finset.sum_filter]
  apply Finset.sum_congr _ fun _ _ => rfl
  ext c
  simp only [Finset.mem_filter,layer,Finset.mem_univ,true_and,Finset.mem_powerset]
  exact ⟨And.right,fun h => ⟨(Finset.card_le_card h).trans ha,h⟩⟩

theorem binomial {n : ℕ} (a : Point n) (x y : ℝ) :
    (∑ c∈a.powerset, x^(a.card-c.card)*y^c.card)=(x+y)^a.card := by
  rw [Finset.sum_powerset_apply_card (fun j => x^(a.card-j)*y^j),add_comm x y,add_pow]
  apply Finset.sum_congr rfl
  intro j _
  rw [nsmul_eq_mul]
  ring

theorem factorization (n k : ℕ) (q : ℝ) :
    similarity n k q = incidence n k q * diagonal (variance q) * (incidence n k q)ᵀ := by
  classical
  ext a b
  rw [Matrix.mul_apply]
  simp only [similarity,Matrix.of_apply,Matrix.mul_diagonal,Matrix.transpose_apply,
    incidence,variance]
  let u := a.val ∩ b.val
  have uc : u.card ≤ k := (Finset.card_le_card Finset.inter_subset_left).trans (Finset.mem_filter.mp a.property).2
  have exp (c : Point n) (hc : c ⊆ u) :
      a.val.card-c.card + (b.val.card-c.card) = changeCount a.val b.val + 2*(u.card-c.card) := by
    have ca := Finset.card_le_card hc
    have ua : u.card ≤ a.val.card := Finset.card_le_card Finset.inter_subset_left
    have ub : u.card ≤ b.val.card := Finset.card_le_card Finset.inter_subset_right
    have aa := Finset.card_sdiff_add_card_inter a.val b.val
    have bb := Finset.card_sdiff_add_card_inter b.val a.val
    rw [Finset.inter_comm b.val] at bb
    change _ = (a.val \ b.val).card + (b.val \ a.val).card + 2*(u.card-c.card)
    dsimp [u] at *
    omega
  have term (c : Vertex n k) :
      (if c.val⊆a.val then q^(a.val.card-c.val.card) else 0) * (1-q^2)^c.val.card *
          (if c.val⊆b.val then q^(b.val.card-c.val.card) else 0) =
      if c.val⊆u then q^(changeCount a.val b.val) * ((q^2)^(u.card-c.val.card) * (1-q^2)^c.val.card) else 0 := by
    by_cases ca : c.val ⊆ a.val <;> by_cases cb : c.val ⊆ b.val
    · have cu : c.val⊆u := Finset.subset_inter ca cb
      simp only [if_pos ca,if_pos cb,if_pos cu]
      rw [mul_right_comm,←pow_add,exp c.val cu,pow_add,pow_mul]
      ring
    · simp [ca,cb,u,Finset.subset_inter_iff]
    · simp [ca,cb,u,Finset.subset_inter_iff]
    · simp [ca,cb,u,Finset.subset_inter_iff]
  simp_rw [term]
  rw [sum_subsets u uc (fun c => q^(changeCount a.val b.val) * ((q^2)^(u.card-c.card) * (1-q^2)^c.card)),←Finset.mul_sum,binomial]
  simp

theorem incidence_invertible (n k : ℕ) (q : ℝ) : IsUnit (incidence n k q) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y eq
  funext a
  induction h : a.val.card using Nat.strong_induction_on generalizing a with
  | h m ih =>
    have row := congrFun eq a
    change (∑ c,incidence n k q a c*x c)=(∑ c,incidence n k q a c*y c) at row
    have diff : ∑ c,incidence n k q a c*(x c-y c)=0 := by simp only [mul_sub,Finset.sum_sub_distrib,row,sub_self]
    rw [Finset.sum_eq_single a] at diff
    · simpa [incidence,sub_eq_zero] using diff
    · intro c _ ne
      by_cases sub : c.val⊆a.val
      · have lt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun e => ne (Subtype.ext e)⟩)
        rw [h] at lt
        simp [ih _ lt c rfl]
      · change (if c.val⊆a.val then _ else 0)*_=0
        rw [if_neg sub,zero_mul]
    · simp

def target {n k : ℕ} (q : ℝ) (a : Vertex n k) := (1-q)^a.val.card

theorem ones_image (n k : ℕ) (q : ℝ) : incidence n k q *ᵥ (target q) = fun _ => 1 := by
  funext a
  change (∑ c : Vertex n k, (if c.val⊆a.val then q^(a.val.card-c.val.card) else 0)*(1-q)^c.val.card) = 1
  simp_rw [ite_mul,zero_mul]
  rw [sum_subsets a.val (Finset.mem_filter.mp a.property).2 (fun c => q^(a.val.card-c.card)*(1-q)^c.card),binomial]
  simp

def magValue (n k : ℕ) (q : ℝ) := ∑ j∈Finset.range (min n k+1), (n.choose j:ℝ)*((1-q)/(1+q))^j

theorem sum_layer {n k : ℕ} (f : ℕ → ℝ) :
    (∑ a : Vertex n k, f a.val.card) = ∑ j∈Finset.range (min n k+1), (n.choose j:ℝ)*f j := by
  rw [←Finset.attach_eq_univ,Finset.sum_attach (layer n k) (fun c => f c.card)]
  unfold layer
  rw [Finset.sum_filter]
  have all : (Finset.univ : Finset (Point n))=(Finset.univ : Finset (Fin n)).powerset := by ext;simp
  rw [all,Finset.sum_powerset_apply_card (fun j => if j≤k then f j else 0)]
  simp only [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_ite,mul_zero]
  rw [←Finset.sum_filter]
  apply Finset.sum_congr _ fun _ _ => rfl
  ext j
  simp [Nat.lt_succ_iff]

/-- Actual exponential-metric similarity matrix of a truncated binary cube:
the theorem supplies weights of unit potential and their exact total. -/
theorem exact_weight (n k : ℕ) {q : ℝ} (q0 : 0 < q) (q1 : q < 1) :
    ∃ w : Vertex n k → ℝ, similarity n k q *ᵥ w = (fun _ => 1) ∧ ∑ i,w i = magValue n k q := by
  classical
  let H := incidence n k q
  let u : Vertex n k → ℝ := target q
  let v : Vertex n k → ℝ := fun a => u a / variance q a
  have ni : 1-q^2≠0 := ne_of_gt (by nlinarith [(mul_pos (sub_pos.mpr q1) (show 0<1+q by positivity))])
  obtain ⟨w,hw⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_transpose H).mpr (incidence_invertible n k q)) v
  have du : (diagonal (variance q))*ᵥ v = u := by
    funext a
    rw [Matrix.mulVec_diagonal]
    dsimp [v,variance]
    field_simp
  refine ⟨w,?_,?_⟩
  · rw [factorization,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,hw,du,ones_image]
  · have hi := ones_image n k q
    have eq : (∑ i,w i) = u ⬝ᵥ v := by
      calc
        _ = w ⬝ᵥ (fun _ => 1) := by simp [dotProduct]
        _ = w ⬝ᵥ (H *ᵥ u) := by rw [←hi]
        _ = (Hᵀ *ᵥ w) ⬝ᵥ u := by rw [Matrix.dotProduct_mulVec,Matrix.mulVec_transpose]
        _ = _ := by rw [hw,dotProduct_comm]
    rw [eq]
    change (∑ a : Vertex n k, (1-q)^a.val.card*((1-q)^a.val.card/(1-q^2)^a.val.card)) = _
    have ratio : (1-q)*(1-q)/(1-q^2)=(1-q)/(1+q) := by field_simp;ring
    simp_rw [←div_pow,←mul_pow]
    simp only [←mul_div_assoc,ratio,sum_layer,magValue]

end SparseCube
end

section
namespace SparseCube
open Finset Filter
open scoped Topology

def activity (s : ℝ) := (1-Real.exp (-s))/(1+Real.exp (-s))

theorem activity_nonneg {s : ℝ} (hs : 0≤s) : 0≤activity s := by
  exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) (by positivity)

@[simp] theorem activity_zero : activity 0=0 := by simp [activity]

theorem deriv_activity : HasDerivAt activity (1/2) 0 := by
  have e := Real.hasDerivAt_exp (-(0:ℝ))
  have ne : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-1) 0 := by
    simpa [Function.comp_def] using e.comp 0 (hasDerivAt_neg (0:ℝ))
  have h := ((hasDerivAt_const 0 (1:ℝ)).sub ne).div ((hasDerivAt_const 0 (1:ℝ)).add ne) (by norm_num)
  convert h using 1 <;> first | rfl | norm_num

theorem norm_limit (f : ℝ → ℝ) {d : ℝ} (h : HasDerivAt f d 0) (zero : f 0=0) {s : ℝ} (hs : 0<s) :
    Tendsto (fun n : ℕ => (n:ℝ)*f (s/n)) atTop (𝓝 (s*d)) := by
  have arg : Tendsto (fun n : ℕ => s/(n:ℝ)) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul s
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have nz : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      exact div_ne_zero hs.ne' nz
  have slope := (hasDerivAt_iff_tendsto_slope.mp h).comp arg
  apply (slope.const_mul s).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have nz : (n:ℝ)≠0 := by exact_mod_cast (by omega : n≠0)
  simp [Function.comp_def,slope_def_field,zero,hs.ne',nz,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]

theorem binom_exp_limit (c : ℝ) {s : ℝ} (hs : 0<s) (hc : 0≤c) :
    Tendsto (fun n : ℕ => (1+c*activity (s/n))^n) atTop (𝓝 (Real.exp (s*(c/2)))) := by
  let f (z : ℝ) := Real.log (1+c*activity z)
  have inner := (hasDerivAt_const 0 (1:ℝ)).add (deriv_activity.const_mul c)
  have der : HasDerivAt f (c/2) 0 := by
    simpa [f,div_eq_mul_inv] using inner.log (by simp)
  have lim := (Real.continuous_exp.tendsto _).comp (norm_limit f der (by simp [f]) hs)
  apply lim.congr
  intro n
  have nn : 0 ≤ s/(n:ℝ) := by positivity
  have pos : 0<1+c*activity (s/n) := by linarith [mul_nonneg hc (activity_nonneg nn)]
  simp [f,Function.comp_def,Real.exp_nat_mul,Real.exp_log pos]

def trunc (n k : ℕ) (h : ℝ) := ∑ j∈range (min n k+1),(n.choose j:ℝ)*h^j

theorem sum_binom (n : ℕ) (h : ℝ) : ∑ j∈range (n+1),(n.choose j:ℝ)*h^j=(1+h)^n := by
  rw [add_comm (1:ℝ),add_pow]
  simp [mul_comm]

theorem tail_bound (n k : ℕ) {h : ℝ} (hp : 0≤h) :
    0 ≤ (1+h)^n-trunc n k h ∧ (1+h)^n-trunc n k h ≤ ((2:ℝ)⁻¹)^k * (1+2*h)^n := by
  let a := range (min n k+1)
  let b := range (n+1)
  have sub : a ⊆ b := range_mono (by omega)
  have identity : (1+h)^n-trunc n k h = ∑ j∈b \ a,(n.choose j:ℝ)*h^j := by
    have H := sum_sdiff sub (f:= fun j => (n.choose j:ℝ)*h^j)
    rw [←sum_binom]
    change _ - ∑ j∈a, _ = _
    linarith
  rw [identity]
  refine ⟨sum_nonneg (fun j _ => by positivity),?_⟩
  rw [←sum_binom,Finset.mul_sum]
  refine (Finset.sum_le_sum ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => by positivity))
  intro j hj
  have hi := Finset.mem_sdiff.mp hj
  change j∈range (n+1) ∧ j∉range (min n k+1) at hi
  simp only [Finset.mem_range] at hi
  have kj : k≤j := by omega
  have power : (2:ℝ)^k ≤ 2^j := pow_le_pow_right₀ (by norm_num) kj
  rw [inv_pow,inv_mul_eq_div,le_div_iff₀ (by positivity),mul_pow]
  nlinarith [mul_le_mul_of_nonneg_right power (show 0≤ (n.choose j:ℝ)*h^j by positivity)]

theorem sparse_subsequence (N k : ℕ→ℕ) (hN : Tendsto N atTop atTop) (hk : Tendsto k atTop atTop) {s : ℝ} (hs : 0<s) :
    Tendsto (fun n : ℕ => magValue (N n) (k n) (Real.exp (-(s/N n)))) atTop (𝓝 (Real.exp (s/2))) := by
  let h (n : ℕ) := activity (s/n)
  let full (n : ℕ) := (1+h n)^n
  have top : Tendsto full atTop (𝓝 (Real.exp (s/2))) := by
    simpa [full,h,div_eq_mul_inv] using binom_exp_limit 1 hs zero_le_one
  have small := (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0≤(2:ℝ)⁻¹ by norm_num) (by norm_num)).comp hk
  have other := binom_exp_limit 2 hs (by norm_num)
  have tail : Tendsto (fun n : ℕ => full (N n)-trunc (N n) (k n) (h (N n))) atTop (𝓝 0) :=
    squeeze_zero (fun n => (tail_bound (N n) (k n) (activity_nonneg (show 0≤s/(N n:ℝ) by positivity))).1)
      (fun n => (tail_bound (N n) (k n) (activity_nonneg (show 0≤s/(N n:ℝ) by positivity))).2)
      (by simpa [h,Function.comp_def] using small.mul (other.comp hN))
  simpa [full,h,magValue,trunc,activity,Function.comp_def] using (top.comp hN).sub tail

end SparseCube
end

section
namespace CutMagnitude
open Finset
variable {ι β : Type*} [Fintype ι] [DecidableEq β]

def cutDist (v : ι → β → Bool) (w : β→ℝ) (s : Finset β) (x y : ι) :=
  ∑ j∈s,if v x j=v y j then 0 else w j

def kernelEnergy (K : ι→ι→ℝ) (a : ι→ℝ) := ∑ x,∑ y,a x*a y*K x y

def E (v : ι→β→Bool) (w : β→ℝ) (s : Finset β) (t : ℝ) (a : ι→ℝ) :=
  kernelEnergy (fun x y => Real.exp (-(t*cutDist v w s x y))) a

def sign (b : Bool) : ℝ := if b then 1 else -1

def sameBits (s : Finset β) (v : ι→β→Bool) (x y : ι) := ∀ j∈s,v x j=v y j

instance (s : Finset β) (v : ι→β→Bool) (x y : ι) : Decidable (sameBits s v x y) :=
  inferInstanceAs (Decidable (∀ j∈s,v x j=v y j))

def classMass (s : Finset β) (v : ι→β→Bool) (a : ι→ℝ) (x : ι) :=
  ∑ y,if sameBits s v x y then a y else 0

theorem insert_energy (v : ι→β→Bool) (w : β→ℝ) (s : Finset β) (j : β) (hj : j∉s) (t : ℝ) (a : ι→ℝ) :
    E v w (insert j s) t a = (1+Real.exp (-(t*w j)))/2 * E v w s t a +
      (1-Real.exp (-(t*w j)))/2 * E v w s t (fun x => sign (v x j)*a x) := by
  simp only [E,kernelEnergy,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  simp only [cutDist,Finset.sum_insert hj,mul_add,neg_add,Real.exp_add]
  cases hx : v x j <;> cases hy : v y j <;> simp [sign] <;> ring

theorem insert_class (v : ι→β→Bool) (j : β) (s : Finset β) (a : ι→ℝ) (x : ι) :
    2*classMass (insert j s) v a x = classMass s v a x +
      sign (v x j)*classMass s v (fun y => sign (v y j)*a y) x := by
  simp only [classMass,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  have eq : sameBits (insert j s) v x y ↔ v x j=v y j ∧ sameBits s v x y := by simp [sameBits]
  simp only [eq]
  by_cases old : sameBits s v x y <;> cases hx : v x j <;> cases hy : v y j <;> simp [old,sign] <;> ring

theorem cut_energy (v : ι→β→Bool) (w : β→ℝ) {t : ℝ} (ht : 0<t) (s : Finset β)
    (hp : ∀ j∈s,0<w j) (a : ι→ℝ) :
    Real.exp (-(t*(∑ j∈s,w j)/2)) * (∑ x,a x)^2 ≤ E v w s t a ∧
    (E v w s t a=0 → ∀ x,classMass s v a x=0) := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty =>
    have e : E v w ∅ t a = (∑ x,a x)^2 := by
      simp only [E,kernelEnergy,cutDist,Finset.sum_empty,mul_zero,neg_zero,Real.exp_zero,mul_one,pow_two]
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
    simp [e,classMass,sameBits]
    exact fun h _ => h
  | @insert j s hj ih =>
    have ps : ∀ z∈s,0<w z := fun z hz => hp z (Finset.mem_insert_of_mem hz)
    let q := Real.exp (-(t*w j))
    let z := Real.exp (-(t*w j/2))
    let b (x : ι) := sign (v x j)*a x
    let L := Real.exp (-(t*(∑ j∈s,w j)/2))
    have zq : z^2=q := by dsimp [z,q];rw [←Real.exp_nat_mul];congr 1;norm_num;ring
    have qlt : q<1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos ht (hp j (by simp))))
    have zp : 0 < z := Real.exp_pos _
    have c : z ≤ (1+q)/2 := by nlinarith [sq_nonneg (1-z)]
    have cp : 0 < (1+q)/2 := zp.trans_le c
    have dp : 0 < (1-q)/2 := by linarith
    have A := ih ps a
    have B := ih ps b
    have LP : 0 < L := Real.exp_pos _
    have nn (d : ι→ℝ) : 0≤L*(∑ x,d x)^2 := mul_nonneg LP.le (sq_nonneg _)
    change L*_ ≤ _ ∧ _ at A B
    have cmp := mul_le_mul_of_nonneg_right c (nn a)
    rw [insert_energy v w s j hj]
    change _ ≤ (1+q)/2 * E v w s t a + (1-q)/2 * E v w s t b ∧ _
    constructor
    · rw [Finset.sum_insert hj]
      have split : -(t*(w j+∑ k∈s,w k)/2) = -(t*w j/2) + -(t*(∑ k∈s,w k)/2) := by ring
      rw [split,Real.exp_add]
      change z*L* _ ≤ _
      nlinarith only [cmp,mul_le_mul_of_nonneg_left A.1 cp.le,mul_nonneg dp.le ((nn b).trans B.1)]
    · intro e x
      have h1 := mul_nonneg cp.le ((nn a).trans A.1)
      have h2 := mul_nonneg dp.le ((nn b).trans B.1)
      have ea : E v w s t a = 0 := by
        have : (1+q)/2 * E v w s t a=0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left cp.ne'
      have eb : E v w s t b = 0 := by
        have : (1-q)/2 * E v w s t b=0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left dp.ne'
      have recurrence :=  insert_class v j s a x
      change 2*_ = classMass s v a x + sign (v x j)*classMass s v b x at recurrence
      rw [A.2 ea x,B.2 eb x,mul_zero,add_zero] at recurrence
      linarith

theorem strict_energy {v : ι→β→Bool} {w : β→ℝ} {t : ℝ} (ht : 0<t) {s : Finset β}
    (hp : ∀ j∈s,0<w j) (distinguish : ∀ i j,sameBits s v i j → i=j)
    {a : ι→ℝ} (nz : ∃ x,a x≠0) : 0<E v w s t a := by
  classical
  have h := cut_energy v w ht s hp a
  have nn := (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)).trans h.1
  apply lt_of_le_of_ne nn
  intro z
  obtain ⟨x,hx⟩ := nz
  have eq (y : ι) : sameBits s v x y ↔ y=x := ⟨fun e => (distinguish _ _ e).symm,fun e => e ▸ fun _ _ => rfl⟩
  exact hx (by simpa [classMass,eq] using h.2 z.symm x)

end CutMagnitude
end

section
namespace CutMagnitude
open MeasureTheory Set
open scoped symmDiff
variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

/-- The finite atoms of the Boolean algebra generated by the sets. -/
def cell (A : ι → Set Ω) (v : Finset ι) : Set Ω := {x | ∀ i,x∈A i ↔ i∈v}

theorem measurable_cell {A : ι → Set Ω} (h : ∀ i,MeasurableSet (A i)) (v : Finset ι) :
    MeasurableSet (cell A v) := by
  change MeasurableSet {x | ∀ i, x∈A i ↔ i∈v}
  rw [show {x | ∀ i, x∈A i ↔ i∈v} = ⋂ i,{x | x∈A i ↔ i∈v} by ext; simp]
  apply MeasurableSet.iInter (f:= fun i => {x | x∈A i ↔ i∈v})
  intro i
  by_cases e : i∈v
  · rw [show {x | x∈A i ↔ i∈v} = A i by ext; simp [e]]; exact h i
  · rw [show {x | x∈A i ↔ i∈v} = (A i)ᶜ by ext; simp [e]]; exact (h i).compl

theorem sum_cells (μ : Measure Ω) [IsFiniteMeasure μ] (A : ι → Set Ω) (hm : ∀ i,MeasurableSet (A i))
    (s : Finset (Finset ι)) :
    ∑ v∈s, μ.real (cell A v) = μ.real (⋃ v∈s,cell A v) := by
  apply (measureReal_biUnion_finset _ _ _).symm
  · intro a _ b _ ne
    change Disjoint (cell A a) (cell A b)
    rw [Set.disjoint_left]
    intro x ha hb
    apply ne
    ext i
    exact (ha i).symm.trans (hb i)
  · exact fun v _ => measurable_cell hm v
  · exact fun _ _ => measure_ne_top _ _

def pattern (A : ι → Set Ω) (x : Ω) : Finset ι := by classical exact Finset.univ.filter (fun i => x∈A i)

theorem own_cell (A : ι → Set Ω) (x : Ω) : x∈cell A (pattern A x) := by
  classical
  intro i
  simp [pattern]

def bit (i : ι) (s : Finset ι) : Bool := decide (i∈s)

theorem cell_distance (μ : Measure Ω) [IsFiniteMeasure μ] (A : ι → Set Ω) (hm : ∀ i, MeasurableSet (A i))
    (x y : ι) :
    cutDist bit (fun v => μ.real (cell A v)) Finset.univ x y = μ.real (A x ∆ A y) := by
  classical
  unfold cutDist
  have ite (v : Finset ι) :
      (if bit x v=bit y v then 0 else μ.real (cell A v)) =
      (if bit x v≠bit y v then μ.real (cell A v) else 0) := by by_cases h : bit x v=bit y v <;> simp [h]
  simp_rw [ite,←Finset.sum_filter]
  rw [sum_cells μ A hm]
  congr 1
  ext z
  simp only [Set.mem_iUnion,Finset.mem_filter,Finset.mem_univ,true_and,Set.mem_symmDiff]
  constructor
  · rintro ⟨v,hv,hz⟩
    have hx := hz x
    have hy := hz y
    by_cases a : x∈v <;> by_cases b : y∈v <;> simp_all [bit]
  · intro hz
    refine ⟨pattern A z,?_,own_cell A z⟩
    rcases hz with ⟨hx,hy⟩|⟨hy,hx⟩ <;> simp [bit,pattern,hx,hy]

theorem cell_total (μ : Measure Ω) [IsFiniteMeasure μ] (A : ι → Set Ω) (hm : ∀ i,MeasurableSet (A i)) :
    ∑ v : Finset ι,μ.real (cell A v) = μ.real Set.univ := by
  rw [sum_cells μ A hm]
  congr 1
  apply Set.eq_univ_of_forall
  exact fun z => Set.mem_iUnion.mpr ⟨pattern A z,Set.mem_iUnion.mpr ⟨Finset.mem_univ _,own_cell A z⟩⟩

/-- Finite families sampled in a finite-measure symmetric-difference space
have uniformly bounded variational magnitude and a strictly positive energy
whenever the sites differ by positive measure. -/
theorem measure_energy (μ : Measure Ω) [IsFiniteMeasure μ] (A : ι → Set Ω) (hm : ∀ i,MeasurableSet (A i))
    {t : ℝ} (ht : 0<t) (a : ι→ℝ) :
    let d := fun i j => μ.real (A i ∆ A j)
    let e := kernelEnergy (fun i j => Real.exp (-(t*d i j))) a
    Real.exp (-(t*μ.real Set.univ/2)) * (∑ i,a i)^2 ≤ e ∧
    ((∀ i j, i≠j → 0<d i j) → (∃ i,a i≠0) → 0<e) := by
  classical
  dsimp only
  let w (v : Finset ι) := μ.real (cell A v)
  let pos := Finset.univ.filter fun v => 0 < w v
  have zero (v : Finset ι) (absent : v∉pos) : w v=0 := by
    have nn := measureReal_nonneg (μ:=μ) (s:=cell A v)
    exact le_antisymm (le_of_not_gt fun h => absent (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)) nn
  have total : ∑ v∈pos,w v = μ.real univ := by
    rw [←cell_total μ A hm]
    apply Finset.sum_subset (Finset.subset_univ _)
    exact fun v _ hv => zero v hv
  have dist_eq (i j : ι) : cutDist bit w pos i j = μ.real (A i ∆ A j) := by
    rw [←cell_distance μ A hm]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro v _ hv
    split_ifs <;> first | rfl | exact zero v hv
  have en : E bit w pos t a = kernelEnergy (fun i j => Real.exp (-(t*μ.real (A i ∆ A j)))) a := by
    simp_rw [E,dist_eq]
  rw [←en,←total]
  have positive (j : Finset ι) (h : j∈pos) := (Finset.mem_filter.mp h).2
  refine ⟨(cut_energy bit w ht pos positive a).1,?_⟩
  intro separate nz
  apply strict_energy ht positive _ nz
  intro i j eq
  by_contra ne
  have d := separate i j ne
  rw [←dist_eq] at d
  have vanish : cutDist bit w pos i j=0 := Finset.sum_eq_zero fun v hv => if_pos (eq v hv)
  linarith

end CutMagnitude
end

section
namespace CutMagnitude
open MeasureTheory Set
open scoped symmDiff
variable {α ι : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
abbrev vert := volume.restrict (Set.Ioc (0:ℝ) 1)

def one : Lp ℝ 1 μ := (memLp_const (1:ℝ)).toLp (fun _ => 1)
def box := Set.Icc (0 : Lp ℝ 1 μ) (one μ)
def subgraph (f : Lp ℝ 1 μ) : Set (α×ℝ) := {p | p.2 ≤ f p.1}

theorem measurable_subgraph (f : Lp ℝ 1 μ) : MeasurableSet (subgraph μ f) :=
  measurableSet_le measurable_snd ((Lp.stronglyMeasurable f).measurable.comp measurable_fst)

theorem ae_box {f : Lp ℝ 1 μ} (h : f∈box μ) : ∀ᵐ x ∂μ, f x∈Set.Icc (0:ℝ) 1 := by
  filter_upwards [(Lp.coeFn_nonneg f).mpr h.1,(Lp.coeFn_le f (one μ)).mpr h.2,
    (memLp_const (μ:=μ) (p:=1) (1:ℝ)).coeFn_toLp] with x hx hy hz
  exact ⟨hx,hy.trans_eq hz⟩

theorem measure_threshold {a b : ℝ} (ha : a∈Set.Icc (0:ℝ) 1) (hb : b∈Set.Icc (0:ℝ) 1) :
    vert (Set.Iic a ∆ Set.Iic b) = ENNReal.ofReal |a-b| := by
  have ordered {c d : ℝ} (hc : 0≤c) (hd : d≤1) (h : c≤d) :
      vert (Set.Iic c ∆ Set.Iic d) = ENNReal.ofReal (d-c) := by
    have e : Set.Iic c ∆ Set.Iic d = Set.Ioc c d := by
      ext z
      simp only [Set.mem_symmDiff,Set.mem_Iic,Set.mem_Ioc]
      constructor
      · rintro (⟨l,r⟩|⟨l,r⟩)
        · exact (r (l.trans h)).elim
        · exact ⟨lt_of_not_ge r,l⟩
      · exact fun ⟨l,r⟩ => Or.inr ⟨r,not_le_of_gt l⟩
    rw [e,Measure.restrict_apply measurableSet_Ioc,Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc hc hd),Real.volume_Ioc]
  rcases le_total a b with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    exact ordered ha.1 hb.2 h
  · rw [symmDiff_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    exact ordered hb.1 ha.2 h

theorem subgraph_distance {f g : Lp ℝ 1 μ} (hf : f∈box μ) (hg : g∈box μ) :
    (μ.prod vert).real (subgraph μ f ∆ subgraph μ g) = dist f g := by
  rw [dist_eq_norm,Measure.real,←ENNReal.toReal_ofReal (norm_nonneg (f-g))]
  congr 1
  rw [Measure.prod_apply ((measurable_subgraph μ f).symmDiff (measurable_subgraph μ g)),
    MeasureTheory.L1.ofReal_norm_sub_eq_lintegral]
  apply lintegral_congr_ae
  filter_upwards [ae_box μ hf,ae_box μ hg] with x hx hy
  change vert (Iic (f x) ∆ Iic (g x)) = ‖f x-g x‖ₑ
  rw [measure_threshold hx hy,Real.enorm_eq_ofReal_abs]

theorem box_energy [Fintype ι] [DecidableEq ι] (f : ι→Lp ℝ 1 μ) (hf : ∀ i,f i∈box μ)
    {t : ℝ} (ht : 0<t) (a : ι→ℝ) :
    let e := kernelEnergy (fun i j => Real.exp (-(t*dist (f i) (f j)))) a
    Real.exp (-(t*μ.real Set.univ/2)) * (∑ i,a i)^2 ≤ e ∧
    (Function.Injective f → (∃ i,a i≠0) → 0<e) := by
  have m : (μ.prod vert).real Set.univ=μ.real Set.univ := by
    rw [Measure.real,Measure.prod_apply MeasurableSet.univ]
    simp [Measure.real,vert,Real.volume_Ioc]
  have h := measure_energy (μ.prod vert) (fun i => subgraph μ (f i)) (fun i => measurable_subgraph μ (f i)) ht a
  simp only [m,subgraph_distance μ (hf _) (hf _)] at h
  exact ⟨h.1,fun hi => h.2 (fun _ _ hne => dist_pos.mpr (hi.ne hne))⟩

end CutMagnitude
end

section
namespace CutMagnitude
open MeasureTheory Set Filter Topology
variable {X : Type*} [PseudoMetricSpace X]

def energy {ι : Type*} [Fintype ι] (t : ℝ) (p : ι→X) (a : ι→ℝ) :=
  kernelEnergy (fun i j => Real.exp (-(t*dist (p i) (p j)))) a

/-- Finite point configurations with a positive denominator, together with zero.
Repeated sites are harmless because the linear weights at coinciding sites add. -/
def ratios (t : ℝ) (S : Set X) : Set ℝ := {r | r=0 ∨
  ∃ (ι : Type) (fin : Fintype ι) (p : ι→X) (a : ι→ℝ), (∀ i, p i∈S) ∧ 0<energy t p a ∧
    r=(∑ i,a i)^2/energy t p a}

def magnitude (t : ℝ) (S : Set X) := sSup (ratios t S)

theorem ratios_nonempty (t : ℝ) (S : Set X) : (ratios t S).Nonempty := ⟨0,Or.inl rfl⟩

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
variable {S T : Set (Lp ℝ 1 μ)} {t : ℝ}

theorem ratios_upper (hS : S⊆box μ) (ht : 0<t) {r : ℝ} (hr : r∈ratios t S) :
    r ≤ Real.exp (t*μ.real univ/2) := by
  classical
  rcases hr with rfl|⟨ι,fin,p,a,hp,he,rfl⟩
  · exact (Real.exp_pos _).le
  · have bound := (box_energy μ p (fun i => hS (hp i)) ht a).1
    change Real.exp (-(t*μ.real univ/2))*_ ≤ energy t p a at bound
    rw [Real.exp_neg,inv_mul_eq_div,div_le_iff₀ (Real.exp_pos _)] at bound
    rwa [div_le_iff₀ he,mul_comm]

theorem magnitude_upper (hS : S⊆box μ) (ht : 0<t) :
    magnitude t S ≤ Real.exp (t*μ.real univ/2) :=
  csSup_le (ratios_nonempty _ _) (fun _ h => ratios_upper hS ht h)

theorem ratio_le_magnitude (hS : S⊆box μ) (ht : 0<t) {r : ℝ} (hr : r∈ratios t S) :
    r≤magnitude t S :=
  le_csSup ⟨_,fun _ h => ratios_upper hS ht h⟩ hr

theorem magnitude_mono (hT : T⊆box μ) (ht : 0<t) (h : S⊆T) : magnitude t S≤magnitude t T := by
  apply csSup_le (ratios_nonempty _ _)
  intro r hr
  apply ratio_le_magnitude hT ht
  rcases hr with z|⟨ι,fin,p,a,hp,he,e⟩
  · exact Or.inl z
  · exact Or.inr ⟨ι,fin,p,a,fun i => h (hp i),he,e⟩

theorem magnitude_one_le (hS : S⊆box μ) (hn : S.Nonempty) (ht : 0<t) : 1≤magnitude t S := by
  obtain ⟨x,hx⟩ := hn
  apply ratio_le_magnitude hS ht
  refine Or.inr ⟨Unit,inferInstance,fun _ => x,fun _ => 1,fun _ => hx,?_,?_⟩ <;>
    simp [energy,kernelEnergy]

theorem one_point_property (hS : S⊆box μ) (hn : S.Nonempty) :
    Tendsto (fun t : ℝ => magnitude t S) (𝓝[>] 0) (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h:=fun t : ℝ => Real.exp (t*μ.real univ/2))
  · have h : Continuous (fun t : ℝ => Real.exp (t*μ.real univ/2)) := by fun_prop
    simpa [ContinuousWithinAt] using h.continuousAt.continuousWithinAt (s:=Ioi 0) (x:=0)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact magnitude_one_le hS hn ht
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact magnitude_upper hS ht

end CutMagnitude
end

section
namespace SparseCube
open MeasureTheory Set
open scoped symmDiff
abbrev domain (L : ℝ) := volume.restrict (Set.Ioc (0:ℝ) L)
abbrev Ambient (L : ℝ) := Lp ℝ 1 (domain L)
def stripe {n : ℕ} (d : ℝ) (i : Fin n) := Ioc ((i.val:ℝ)*d) (((i.val:ℝ)+1)*d)

theorem separated {n : ℕ} {d : ℝ} (hd : 0≤d) {i j : Fin n} (h : i≠j) :
    Disjoint (stripe d i) (stripe d j) := by
  have ordered {a b : Fin n} (h : a<b) : Disjoint (stripe d a) (stripe d b) := by
    apply Ioc_disjoint_Ioc_of_le
    apply mul_le_mul_of_nonneg_right _ hd
    exact_mod_cast Nat.succ_le_of_lt h
  rcases lt_or_gt_of_ne h with l|g
  · exact ordered l
  · exact (ordered g).symm

def support {n : ℕ} (d : ℝ) (A : Point n) := ⋃ i∈A,stripe d i

theorem measurable_support {n : ℕ} (d : ℝ) (A : Point n) : MeasurableSet (support d A) :=
  MeasurableSet.biUnion (Finset.countable_toSet A) fun _ _ => measurableSet_Ioc

theorem support_measure {n : ℕ} {L : ℝ} (hL : 0<L) (A : Point n) :
    (domain L).real (support (L/n) A) = A.card*(L/n) := by
  have dis : PairwiseDisjoint ((A : Finset (Fin n)) : Set (Fin n)) (stripe (L/n)) :=
    fun _ _ _ _ ne => separated (by positivity) ne
  rw [support,measureReal_biUnion_finset dis (fun _ _ => measurableSet_Ioc) (fun _ _ => measure_ne_top _ _)]
  have each (i : Fin n) : (domain L).real (stripe (L/n) i) = L/n := by
    have hn : 0<(n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
    have ld : 0≤L/n := by positivity
    have hi : (i.val:ℝ)+1≤n := by exact_mod_cast i.isLt
    have hi' := mul_le_mul_of_nonneg_right hi ld
    have endp : (n:ℝ)*(L/n)=L := by field_simp
    rw [endp] at hi'
    rw [Measure.real,domain,stripe,Measure.restrict_apply measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc (mul_nonneg (Nat.cast_nonneg _) ld) hi'),Real.volume_Ioc,
      ENNReal.toReal_ofReal (by nlinarith : 0≤((i.val:ℝ)+1)*(L/n)-i.val*(L/n))]
    ring
  simp [each]

theorem mem_support_iff {n : ℕ} {d : ℝ} {A : Point n} {z : ℝ} :
    z∈support d A ↔ ∃ i∈A,z∈stripe d i := by simp [support]

theorem support_change {n : ℕ} {d : ℝ} (hd : 0≤d) (A B : Point n) :
    support d A ∆ support d B = support d ((A\B)∪(B\A)) := by
  have unique {z : ℝ} {i j : Fin n} (hi : z∈stripe d i) (hj : z∈stripe d j) : i=j := by
    by_contra ne
    exact (Set.disjoint_left.mp (separated hd ne)) hi hj
  ext z
  simp only [Set.mem_symmDiff,mem_support_iff,Finset.mem_union,Finset.mem_sdiff]
  constructor
  · rintro (⟨⟨i,hi,hz⟩,no⟩|⟨⟨i,hi,hz⟩,no⟩)
    · exact ⟨i,Or.inl ⟨hi,fun h => no ⟨i,h,hz⟩⟩,hz⟩
    · exact ⟨i,Or.inr ⟨hi,fun h => no ⟨i,h,hz⟩⟩,hz⟩
  · rintro ⟨i,hi,hz⟩
    rcases hi with ⟨ha,hb⟩|⟨hb,ha⟩
    · exact Or.inl ⟨⟨i,ha,hz⟩,fun ⟨j,hj,hjz⟩ => hb ((unique hz hjz).symm ▸ hj)⟩
    · exact Or.inr ⟨⟨i,hb,hz⟩,fun ⟨j,hj,hjz⟩ => ha ((unique hz hjz).symm ▸ hj)⟩

def site {n : ℕ} (L : ℝ) (A : Point n) : Ambient L :=
  indicatorConstLp 1 (measurable_support (L/n) A) (measure_ne_top _ _) (1:ℝ)

theorem site_dist {n : ℕ} {L : ℝ} (hL : 0<L) (A B : Point n) :
    dist (site L A) (site L B) = (changeCount A B:ℝ)*(L/n) := by
  rw [site,site,dist_indicatorConstLp_eq_norm,norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top]
  simp only [norm_one,ENNReal.toReal_one,div_one,Real.rpow_one,one_mul]
  rw [support_change (by positivity),support_measure hL,Finset.card_union_of_disjoint]
  · simp [changeCount]
  · exact Finset.disjoint_left.mpr fun _ ha hb => (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).1

theorem site_norm {n : ℕ} {L : ℝ} (hL : 0<L) (A : Point n) :
    ‖site L A‖ = A.card*(L/n) := by
  rw [site,norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top]
  simp [support_measure hL]

theorem site_empty (n : ℕ) (L : ℝ) : site L (∅ : Point n) = 0 := by
  simp [site,support,indicatorConstLp_empty]

end SparseCube
end

section
namespace SparseCube
open MeasureTheory Set Metric Filter Topology
def size (m : ℕ) := (m+1)^2
def sites (L : ℝ) (m : ℕ) : Set (Ambient L) := Set.range (fun a : Vertex (size m) (m+1) => site L a.val)
def housing (L : ℝ) := closure (convexHull ℝ (⋃ m,sites L m))

theorem finite_sites (L : ℝ) (m : ℕ) : (sites L m).Finite := Set.finite_range _
theorem zero_in_sites (L : ℝ) (m : ℕ) : 0∈sites L m :=
  ⟨⟨∅,by simp [layer]⟩,site_empty _ _⟩

theorem site_radius {L : ℝ} (hl : 0<L) (m : ℕ) {x : Ambient L} (hx : x∈sites L m) :
    ‖x‖ ≤ L/(m+1) := by
  obtain ⟨a,rfl⟩ := hx
  have hcard : (a.val.card : ℝ)≤m+1 := by exact_mod_cast (Finset.mem_filter.mp a.property).2
  rw [site_norm hl]
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
  unfold size
  push_cast
  field_simp

theorem radius_zero (L : ℝ) : Tendsto (fun m : ℕ => L/((m:ℝ)+1)) atTop (𝓝 0) := by
  simpa [Function.comp_def] using (tendsto_const_div_atTop_nhds_zero_nat L).comp (tendsto_add_atTop_nat 1)

theorem collapse_hausdorff {L : ℝ} (hl : 0<L) :
    Tendsto (fun m => hausdorffDist (sites L m) ({0} : Set (Ambient L))) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => hausdorffDist_nonneg) _ (radius_zero L)
  intro m
  apply hausdorffDist_le_of_mem_dist (by positivity)
  · intro x hx
    exact ⟨0,by simp,by simpa using site_radius hl m hx⟩
  · rintro x (rfl : x=0)
    exact ⟨0,zero_in_sites _ _,by simp; positivity⟩

theorem bounded_union {L : ℝ} (hl : 0<L) : TotallyBounded (⋃ m,sites L m) := by
  rw [Metric.totallyBounded_iff]
  intro ε he
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((radius_zero L).eventually_lt_const he)
  let early := ⋃ m∈Finset.range N,sites L m
  have ef : early.Finite := (Finset.finite_toSet _).biUnion fun _ _ => finite_sites _ _
  refine ⟨insert 0 early,ef.insert _,?_⟩
  rintro x hx
  obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hx
  by_cases e : m<N
  · have xe : x∈early := Set.mem_iUnion₂.mpr ⟨m,Finset.mem_range.mpr e,hm⟩
    exact Set.mem_iUnion₂.mpr ⟨x,Set.mem_insert_of_mem _ xe,by simpa [Metric.mem_ball] using he⟩
  · exact Set.mem_iUnion₂.mpr ⟨0,Set.mem_insert _ _,by simpa [Metric.mem_ball] using (site_radius hl m hm).trans_lt (hN m (by omega))⟩

theorem housing_compact {L : ℝ} (hl : 0<L) : IsCompact (housing L) :=
  (bounded_union hl).convexHull.closure.isCompact_of_isComplete isClosed_closure.isComplete

theorem housing_convex (L : ℝ) : Convex ℝ (housing L) := (convex_convexHull ℝ _).closure

theorem sites_in (L : ℝ) (m : ℕ) : sites L m⊆housing L :=
  (subset_iUnion (sites L) m).trans ((subset_convexHull ℝ _).trans subset_closure)
end SparseCube
end

section
namespace SparseCube
open MeasureTheory Set Metric Filter Topology CutMagnitude

theorem housing_box (L : ℝ) : housing L⊆box (domain L) := by
  letI : PosSMulMono ℝ (Ambient L) := by
    constructor
    intro c hc f g h
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [Lp.coeFn_smul c f,Lp.coeFn_smul c g,(Lp.coeFn_le _ _).mpr h] with x hf hg hfg
    rw [hf,hg]
    exact mul_le_mul_of_nonneg_left hfg hc
  apply closure_minimal _ isClosed_Icc
  apply convexHull_min _ (convex_Icc _ _)
  intro x hx
  obtain ⟨m,a,rfl⟩ := Set.mem_iUnion.mp hx
  let μ := domain L
  have ha : ⇑(site L a.val) =ᵐ[μ] (support (L/size m) a.val).indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  have hi := (memLp_const (μ:=μ) (p:=1) (1:ℝ)).coeFn_toLp
  constructor
  · apply (Lp.coeFn_nonneg _).mp
    filter_upwards [ha] with x h
    change 0 ≤ site L a.val x
    rw [h]
    by_cases e : x∈support (L/size m) a.val <;> simp [e]
  · apply (Lp.coeFn_le _ _).mp
    filter_upwards [ha,hi] with x h hu
    change site L a.val x ≤ (memLp_const (μ:=μ) (p:=1) (1:ℝ)).toLp _ x
    rw [h,hu]
    by_cases e : x∈support (L/size m) a.val <;> simp [e]

theorem domain_length {L : ℝ} (hL : 0<L) : (domain L).real univ=L := by
  simp [domain,Measure.real,Real.volume_Ioc,hL.le]

theorem finite_lower {L t : ℝ} (hl : 0<L) (ht : 0<t) (m : ℕ) :
    magValue (size m) (m+1) (Real.exp (-(t*L/size m))) ≤ magnitude t (sites L m) := by
  let n := size m
  let q := Real.exp (-(t*L/n))
  have hn : 0<(n:ℝ) := by dsimp [n,size]; positivity
  have hq : q<1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  obtain ⟨w,hw,hm⟩ := exact_weight n (m+1) (Real.exp_pos _) hq
  let p (a : Vertex n (m+1)) := site L a.val
  have sim (i j : Vertex n (m+1)) : Real.exp (-(t*dist (p i) (p j))) = similarity n (m+1) q i j := by
    rw [show dist (p i) (p j) = _ from site_dist hl i.val j.val]
    change Real.exp _ = (Real.exp (-(t*L/n)))^_
    rw [←Real.exp_nat_mul]
    congr 1
    ring
  have em : energy t p w=∑ i,w i := by
    unfold energy kernelEnergy
    apply Finset.sum_congr rfl
    intro i _
    simp_rw [sim]
    have row := congrFun hw i
    change (∑ j,similarity n (m+1) q i j*w j)=1 at row
    calc
      _ = w i*(∑ j,similarity n (m+1) q i j*w j) := by rw [Finset.mul_sum];apply Finset.sum_congr rfl;intros;ring
      _ = _ := by rw [row,mul_one]
  have qm : 0<magValue n (m+1) q := by
    unfold magValue
    have pos : 0 < (1-q)/(1+q) := div_pos (sub_pos.mpr hq) (by dsimp [q];positivity)
    apply Finset.sum_pos' (fun _ _ => by positivity)
    exact ⟨0,by simp,by simp⟩
  apply ratio_le_magnitude ((sites_in L m).trans (housing_box L)) ht
  refine Or.inr ⟨Vertex n (m+1),inferInstance,p,w,fun i => ⟨i,rfl⟩,?_,?_⟩
  · rwa [em,hm]
  · rw [em,hm]
    change magValue n (m+1) q = _
    field_simp <;> rfl

theorem magnitude_collapse {L t : ℝ} (hl : 0<L) (ht : 0<t) :
    Tendsto (fun m => magnitude t (sites L m)) atTop (𝓝 (Real.exp (t*L/2))) ∧
    magnitude t (housing L) = Real.exp (t*L/2) := by
  have top (S : Set (Ambient L)) (h : S ⊆ housing L) : magnitude t S≤Real.exp (t*L/2) := by
    simpa [domain_length hl] using magnitude_upper (h.trans (housing_box L)) ht
  have index : Tendsto size atTop atTop := by
    apply tendsto_atTop_mono (f:=fun m : ℕ => m+1) _ (tendsto_add_atTop_nat 1)
    intro n
    dsimp [size]
    nlinarith
  have lower := sparse_subsequence size (fun m : ℕ => m+1) index (tendsto_add_atTop_nat 1) (mul_pos ht hl)
  have seq := tendsto_of_tendsto_of_tendsto_of_le_of_le lower tendsto_const_nhds (finite_lower hl ht)
    (fun m => top _ (sites_in L m))
  exact ⟨seq,le_antisymm (top _ Subset.rfl) (le_of_tendsto seq (.of_forall fun m => magnitude_mono (housing_box L) ht (sites_in L m)))⟩

/-- At each metric scale the compact convex ambient space is tractable. All
finite configurations of distinct points are strictly positive definite, and
closed balls are compact with a finite, uniform variational magnitude bound. -/
theorem housing_tractable {L : ℝ} (hl : 0<L) {t : ℝ} (ht : 0<t) :
    (∀ (ι : Type) [Fintype ι] (p : ι→Ambient L), (∀ i,p i∈housing L) → Function.Injective p →
      ∀ a : ι→ℝ,(∃ i,a i≠0) → 0 < energy t p a) ∧
    ∀ (x : Ambient L) (r : ℝ), IsCompact (housing L∩closedBall x r) ∧
      magnitude t (housing L∩closedBall x r) ≤ Real.exp (t*L/2) := by
  classical
  constructor
  · intro ι _ p h hi a nz
    exact (box_energy (domain L) p (fun i => housing_box L (h i)) ht a).2 hi nz
  · intro x r
    exact ⟨(housing_compact hl).inter_right isClosed_closedBall,by
      simpa [domain_length hl] using magnitude_upper (inter_subset_left.trans (housing_box L)) ht⟩

theorem compact_one_point {L : ℝ} {K : Set (Ambient L)} (hK : K⊆housing L) (hne : K.Nonempty) :
    Tendsto (fun t => magnitude t K) (𝓝[>] 0) (𝓝 1) := one_point_property (hK.trans (housing_box L)) hne
end SparseCube
end

section
namespace SparseCube
open MeasureTheory Set Metric Filter Topology CutMagnitude

theorem magnitude_singleton {L t : ℝ} (hl : 0<L) (ht : 0<t) :
    magnitude t ({0}:Set (Ambient L)) = 1 := by
  have sub : ({0} : Set (Ambient L))⊆housing L := singleton_subset_iff.mpr (sites_in L 0 (zero_in_sites L 0))
  apply le_antisymm _ (magnitude_one_le (sub.trans (housing_box L)) (Set.singleton_nonempty _) ht)
  apply csSup_le (ratios_nonempty _ _)
  intro x hx
  rcases hx with rfl|⟨ι,fin,p,a,hp,he,rfl⟩
  · exact zero_le_one
  · have eq (i : ι) : p i = 0 := hp i
    have en : energy t p a=(∑ i,a i)^2 := by
      simp only [energy,kernelEnergy,eq,dist_self,mul_zero,neg_zero,Real.exp_zero,mul_one,pow_two]
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
    rw [en] at he ⊢
    rw [div_self he.ne']

/-- Finite spaces converge in Hausdorff distance to a singleton but their
magnitudes converge to the full strictly larger ambient magnitude. The
same witnesses are compact subspaces. -/
theorem discontinuity_witness {L t : ℝ} (hl : 0<L) (ht : 0<t) :
    (∀ m, (sites L m).Finite ∧ IsCompact (sites L m) ∧ sites L m⊆housing L) ∧
    Tendsto (fun m => hausdorffDist (sites L m) ({0}:Set (Ambient L))) atTop (𝓝 0) ∧
    ¬Tendsto (fun m => magnitude t (sites L m)) atTop (𝓝 (magnitude t ({0}:Set (Ambient L)))) := by
  refine ⟨fun m => ⟨finite_sites L m,(finite_sites L m).isCompact,sites_in L m⟩,collapse_hausdorff hl,?_⟩
  intro h
  have e := tendsto_nhds_unique (magnitude_collapse hl ht).1 h
  rw [magnitude_singleton hl ht] at e
  exact (ne_of_gt (Real.one_lt_exp_iff.mpr (show 0<t*L/2 by positivity))) e

/-- The manuscript's full existence theorem with the explicit compact,
convex ambient space and finite witnesses at every positive metric scale. -/
theorem finite_magnitude_collapse (L : ℝ) (hl : 0<L) :
    IsCompact (housing L) ∧ Convex ℝ (housing L) ∧
    (∀ m, (sites L m).Finite ∧ sites L m ⊆ housing L) ∧
    Tendsto (fun m => hausdorffDist (sites L m) ({0}:Set (Ambient L))) atTop (𝓝 0) ∧
    (∀ t>0, Tendsto (fun m => magnitude t (sites L m)) atTop (𝓝 (Real.exp (t*L/2))) ∧
      magnitude t (housing L)=Real.exp (t*L/2)) ∧
    (∀ K ⊆ housing L, K.Nonempty → Tendsto (fun t => magnitude t K) (𝓝[>] 0) (𝓝 1)) :=
  ⟨housing_compact hl,housing_convex L,fun m => ⟨finite_sites L m,sites_in L m⟩,
   collapse_hausdorff hl,fun _ ht => magnitude_collapse hl ht,fun _ hk hn => compact_one_point hk hn⟩

end SparseCube
end
