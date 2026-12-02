module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

@[expose] public section
noncomputable section

namespace SmoothMultiset
open Finset Polynomial Set
variable (x y : ℕ→ℝ)

def dir (i : ℕ) : ℝ := if x i≤y i then 1 else -1

def lo (i : ℕ) := min (x i) (y i)
def hi (i : ℕ) := max (x i) (y i)

theorem dir_sq (i : ℕ) : dir x y i*dir x y i=1 := by unfold dir; split <;> norm_num

theorem dir_abs (i : ℕ) : |dir x y i|=1 := by unfold dir; split <;> norm_num

theorem dir_flip {i : ℕ} (h : dir x y i≠dir x y (i+1)) : dir x y i*dir x y (i+1)= -1 := by
  unfold dir at h ⊢; split <;> split <;> simp_all

theorem gap_at_flip (mx : Monotone x) (my : Monotone y) {j : ℕ} (hj : dir x y j≠dir x y (j+1)) :
    hi x y j≤lo x y (j+1) := by
  have X := mx (Nat.le_succ j)
  have Y := my (Nat.le_succ j)
  by_cases a : x j≤y j <;> by_cases b : x (j+1)≤y (j+1) <;> simp [dir,a,b] at hj
  · simpa [hi,lo,max_eq_right a,min_eq_right (le_of_not_ge b)] using Y
  · simpa [hi,lo,max_eq_left (le_of_not_ge a),min_eq_left b] using X

def factor (j : ℕ) : ℝ[X] := if dir x y j=dir x y (j+1) then 1 else X-C (hi x y j)

def separator (k : ℕ) : ℝ[X] := C (dir x y k)*∏ j∈range k,factor x y j

def orientedFactor (i j : ℕ) (t : ℝ) := dir x y (max i j)*dir x y (max i (j+1))*(factor x y j).eval t

theorem telescope (f : ℕ→ℝ) (hf : ∀j,f j*f j=1) (k : ℕ) : (∏ j∈range k,f j*f (j+1))=f 0*f k := by
  induction k with
  | zero => simp [hf]
  | succ k ih => rw [prod_range_succ,ih]; linear_combination f 0*f (k+1)*(hf k)

theorem oriented_eval {i k : ℕ} (ik : i≤k) (t : ℝ) :
    dir x y i*(separator x y k).eval t=∏ j∈range k,orientedFactor x y i j t := by
  simp only [separator,eval_mul,eval_C,eval_prod,orientedFactor,prod_mul_distrib]
  have H := telescope (fun j => dir x y (max i j)) (fun j => dir_sq x y _) k
  rw [prod_mul_distrib] at H
  rw [H,Nat.max_zero,max_eq_right ik,mul_assoc]

theorem oriented_factor_bound (mx : Monotone x) (my : Monotone y) (i j : ℕ) {t e : ℝ}
    (e1 : e≤1) (a : lo x y i+e≤t) (b : t+e≤hi x y i) : e≤orientedFactor x y i j t := by
  unfold orientedFactor factor
  by_cases lt : j < i
  · rw [max_eq_left lt.le,max_eq_left (Nat.succ_le_of_lt lt),dir_sq,one_mul]
    split_ifs with eq
    · simpa using e1
    · simp only [eval_sub,eval_X,eval_C]
      have gap := gap_at_flip x y mx my eq
      have monot : lo x y (j+1)≤lo x y i := min_le_min (mx (Nat.succ_le_of_lt lt)) (my (Nat.succ_le_of_lt lt))
      linarith
  · have le := Nat.le_of_not_gt lt
    rw [max_eq_right le,max_eq_right (le.trans (Nat.le_succ j))]
    split_ifs with eq
    · rw [eq,dir_sq,eval_one,mul_one]; exact e1
    · rw [dir_flip x y eq,eval_sub,eval_X,eval_C]
      have monot : hi x y i≤hi x y j := max_le_max (mx le) (my le)
      linarith

/-- A degree-k polynomial with the correct orientation on each of k+1 matched sorted intervals.
At distance e from either endpoint its absolute value is at least e^k for 0≤e≤1. -/
theorem oriented_lower (mx : Monotone x) (my : Monotone y) {i k : ℕ} (ik : i≤k)
    {t e : ℝ} (e0 : 0≤e) (e1 : e≤1) (a : lo x y i+e≤t) (b : t+e≤hi x y i) :
    e^k≤dir x y i*(separator x y k).eval t := by
  rw [oriented_eval x y ik]
  calc
    e^k = ∏ _j∈range k,e := by simp
    _ ≤ _ := prod_le_prod₀ (fun _ _ => e0) (fun j _ => oriented_factor_bound x y mx my i j e1 a b)
end SmoothMultiset

namespace SmoothMultiset
open Polynomial Finset Set MeasureTheory
variable (x y : ℕ→ℝ)

theorem separator_degree (k : ℕ) : (separator x y k).natDegree≤k := by
  apply (Polynomial.natDegree_mul_le.trans ?_)
  rw [natDegree_C,zero_add]
  apply (natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ _j∈range k,(1:ℕ) := sum_le_sum fun j _ => by
      unfold factor; split <;> simp
    _ = _ := by simp

theorem separator_coeff {R : ℝ} (R0 : 0≤R) (k : ℕ) (bounds : ∀ i<k,|hi x y i|≤R) :
    ∀ j,|(separator x y k).coeff j|≤(1+R)^k := by
  let P := fun k => ∏ j∈range k,factor x y j
  have B : ∀ k,(∀ l<k,|hi x y l|≤R) → ∀ j,|(P k).coeff j|≤(1+R)^k := by
    intro n
    induction n with
    | zero => intro _ j; simp [P,coeff_one]; split <;> norm_num
    | succ n ih =>
      intro bound j
      have hh := ih (fun l hl => bound l (hl.trans (Nat.lt_succ_self _)))
      have grow : (1+R)^n≤(1+R)^(n+1) := by rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) (by linarith)
      rw [show P (n+1)=P n*factor x y n from prod_range_succ _ _]
      unfold factor
      split
      · simpa using (hh j).trans grow
      · have b := bound n (Nat.lt_succ_self _)
        have prod (i) : |(P n).coeff i*hi x y n|≤(1+R)^n*R := by rw [abs_mul]; gcongr; exact hh i
        rw [pow_succ]
        cases j with
        | zero =>
          simp only [mul_sub,coeff_sub,coeff_mul_X_zero,coeff_mul_C,zero_sub,abs_neg,abs_mul] at ⊢
          have eq := prod 0; rw [abs_mul] at eq
          nlinarith [pow_nonneg (show 0≤1+R by linarith) n]
        | succ j =>
          rw [coeff_mul_X_sub_C]
          apply (abs_sub _ _).trans
          nlinarith [hh j,prod (j+1)]
  intro j
  simp only [separator,coeff_C_mul,abs_mul,dir_abs,one_mul]
  exact B k bounds j

def moment (x : ℕ→ℝ) (n j : ℕ) := ∑ i∈range n,(x i)^j

theorem polynomial_integral (q : ℝ[X]) {k : ℕ} (degree : q.natDegree≤k) (a b : ℝ) :
    (∫ t in a..b,q.eval t)=∑ j∈range (k+1),q.coeff j/((j:ℝ)+1)*(b^(j+1)-a^(j+1)) := by
  have eq : q.eval=fun t => ∑ j∈range (k+1),q.coeff j*t^j := funext (eval_eq_sum_range' (Nat.lt_succ_of_le degree))
  rw [eq,intervalIntegral.integral_finsetSum (by intro j _; exact (continuous_const.mul (continuous_id.pow _)).intervalIntegrable _ _)]
  apply sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_const_mul,integral_pow]
  ring

theorem total_integral (q : ℝ[X]) {k : ℕ} (degree : q.natDegree≤k) (n : ℕ) :
    ∑ i∈range n,(∫ t in x i..y i,q.eval t)=
      ∑ j∈range (k+1),q.coeff j/((j:ℝ)+1)*(moment y n (j+1)-moment x n (j+1)) := by
  simp_rw [polynomial_integral q degree]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [←Finset.mul_sum,Finset.sum_sub_distrib]; rfl

theorem orient_integral (q : ℝ[X]) (i : ℕ) :
    (∫ t in x i..y i,q.eval t)=(∫ t in lo x y i..hi x y i,dir x y i*q.eval t) := by
  by_cases h : x i≤y i
  · simp [lo,hi,dir,h,min_eq_left h,max_eq_right h]
  · simp [lo,hi,dir,h,min_eq_right (le_of_not_ge h),max_eq_left (le_of_not_ge h),intervalIntegral.integral_symm (a:=y i) (b:=x i)]

theorem gap_lower (mx : Monotone x) (my : Monotone y) {i k : ℕ} (ik : i≤k)
    {e : ℝ} (ep : 0≤e) (e1 : e≤1) (size : 3*e≤hi x y i-lo x y i) :
    e^(k+1)≤∫ t in x i..y i,(separator x y k).eval t := by
  let a := lo x y i
  let b := hi x y i
  let f := fun t => dir x y i*(separator x y k).eval t
  have cont : Continuous f := continuous_const.mul (separator x y k).continuous
  have nonneg : ∀ t∈Icc a b,0≤f t := fun t ht =>
    (pow_nonneg (le_refl (0:ℝ)) k).trans (oriented_lower x y mx my ik (le_refl 0) zero_le_one (by simpa [a] using ht.1) (by simpa [b] using ht.2))
  have len : 3*e≤b-a := size
  have inner : a+e≤b-e := by linarith
  have lower : (∫ _t in a+e..b-e,e^k)≤∫ t in a+e..b-e,f t :=
    intervalIntegral.integral_mono_on inner (continuous_const.intervalIntegrable _ _) (cont.intervalIntegrable _ _) fun t ht =>
      oriented_lower x y mx my ik ep e1 ht.1 (by have z := ht.2; change t+e≤b; linarith)
  have monot : (∫ t in a+e..b-e,f t)≤∫ t in a..b,f t := by
    apply intervalIntegral.integral_mono_interval (by linarith) inner (by linarith) _ (cont.intervalIntegrable _ _)
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
    exact nonneg t ⟨ht.1.le,ht.2⟩
  rw [orient_integral]
  refine le_trans ?_ (lower.trans monot)
  rw [intervalIntegral.integral_const,smul_eq_mul,pow_succ]
  nlinarith [mul_nonneg (pow_nonneg ep k) (show 0≤b-a-3*e by linarith)]
end SmoothMultiset

namespace SmoothMultiset
open Finset Polynomial Set
variable {x y : ℕ→ℝ}

def momentConstant (k : ℕ) (R : ℝ) := (3+2*R)^(k+1)*((k:ℝ)+1)*(1+R)^k

/-- Uniform m-th power bound on the distance between corresponding ordered points in terms of
power-sum discrepancies through order m. All repeated nodes, including collisions, are allowed. -/
theorem ordered_moment_bound (mx : Monotone x) (my : Monotone y) (k : ℕ) {R ε : ℝ}
    (R0 : 0≤R) (ep : 0≤ε) (bx : ∀ i≤k,|x i|≤R) (by' : ∀ i≤k,|y i|≤R)
    (mom : ∀ j≤k,|moment y (k+1) (j+1)-moment x (k+1) (j+1)|≤ε) (i : ℕ) (ik : i≤k) :
    |x i-y i|^(k+1)≤momentConstant k R*ε := by
  let e := |x i-y i|/(3+2*R)
  have denom : 0<3+2*R := by linarith
  have gap : hi x y i-lo x y i=|x i-y i| := (max_sub_min_eq_abs _ _).trans (abs_sub_comm _ _)
  have gbound : |x i-y i|≤2*R := (abs_sub _ _).trans (by linarith [bx i ik,by' i ik])
  have en : 0≤e := div_nonneg (abs_nonneg _) denom.le
  have e1 : e≤1 := (div_le_one denom).mpr (by linarith)
  have rel : e*(3+2*R)=|x i-y i| := div_mul_cancel₀ _ denom.ne'
  have size : 3*e≤hi x y i-lo x y i := by rw [gap]; nlinarith [mul_nonneg en R0]
  let q := separator x y k
  have lower := gap_lower x y mx my ik en e1 size
  have at_j (j) (hj : j∈range (k+1)) : 0≤∫ t in x j..y j,q.eval t := by
    have sz : 3*(0:ℝ)≤hi x y j-lo x y j := by
      rw [show hi x y j-lo x y j=|x j-y j| from (max_sub_min_eq_abs _ _).trans (abs_sub_comm _ _),mul_zero]; exact abs_nonneg _
    exact (pow_nonneg (le_refl (0:ℝ)) _).trans
      (gap_lower x y mx my (Nat.lt_succ_iff.mp (mem_range.mp hj)) (le_refl 0) zero_le_one sz)
  have total := lower.trans (single_le_sum at_j (mem_range.mpr (Nat.lt_succ_of_le ik)))
  rw [total_integral x y q (separator_degree x y k)] at total
  have hb (l) (hl : l<k) : |hi x y l|≤R := by
    unfold hi; rcases le_total (x l) (y l) with le|ge
    · rw [max_eq_right le]; exact by' _ hl.le
    · rw [max_eq_left ge]; exact bx _ hl.le
  have upper : ∑ j∈range (k+1),q.coeff j/((j:ℝ)+1)*(moment y (k+1) (j+1)-moment x (k+1) (j+1)) ≤
      ((k:ℝ)+1)*((1+R)^k*ε) := by
    calc
      _ ≤ ∑ _j∈range (k+1),(1+R)^k*ε := by
        apply sum_le_sum
        intro j hj
        apply (le_abs_self _).trans
        rw [abs_mul,abs_div,abs_of_pos (by positivity : (0:ℝ)<j+1)]
        apply mul_le_mul _ (mom j (Nat.lt_succ_iff.mp (mem_range.mp hj))) (abs_nonneg _) (by positivity)
        exact (div_le_self (abs_nonneg _) (by linarith [Nat.cast_nonneg (α:=ℝ) j])).trans (separator_coeff x y R0 k hb j)
      _ = _ := by simp
  rw [←rel,mul_pow]
  have H := mul_le_mul_of_nonneg_right (total.trans upper) (pow_nonneg denom.le (k+1))
  dsimp [momentConstant]; linarith

def sortedExtension {k : ℕ} (f : Fin (k+1)→ℝ) (i : ℕ) := f (Tuple.sort f ⟨min i k,by omega⟩)

theorem sorted_monotone {k : ℕ} (f : Fin (k+1)→ℝ) : Monotone (sortedExtension f) :=
  fun _ _ hij => Tuple.monotone_sort f (show (⟨_,_⟩ : Fin (k+1))≤⟨_,_⟩ from min_le_min hij le_rfl)

theorem sorted_agrees {k : ℕ} (f : Fin (k+1)→ℝ) (i : Fin (k+1)) :
    sortedExtension f i=f (Tuple.sort f i) := by simp [sortedExtension,min_eq_left (Nat.lt_succ_iff.mp i.isLt)]

theorem sorted_moment {k : ℕ} (f : Fin (k+1)→ℝ) (l : ℕ) :
    moment (sortedExtension f) (k+1) l=∑ i,f i^l := by
  rw [moment,←Fin.sum_univ_eq_sum_range]
  simp_rw [sorted_agrees]
  exact Equiv.sum_comp (Tuple.sort f) (fun i => f i^l)

/-- A concrete bijection between the two multisets simultaneously controls every matched distance. -/
theorem matched_moment_bound {k : ℕ} (f g : Fin (k+1)→ℝ) {R ε : ℝ} (R0 : 0≤R) (ep : 0≤ε)
    (bf : ∀i,|f i|≤R) (bg : ∀i,|g i|≤R)
    (mom : ∀ j≤k,|(∑ i,g i^(j+1))-(∑ i,f i^(j+1))|≤ε) :
    ∃ σ : Equiv.Perm (Fin (k+1)),∀ i,|f i-g (σ i)|^(k+1)≤momentConstant k R*ε := by
  let σ := (Tuple.sort f).symm.trans (Tuple.sort g)
  refine ⟨σ,fun i => ?_⟩
  let j := (Tuple.sort f).symm i
  have H := ordered_moment_bound (sorted_monotone f) (sorted_monotone g) k R0 ep
    (fun l _ => bf _) (fun l _ => bg _) (fun l hl => by simpa only [sorted_moment] using mom l hl)
    j.val (Nat.lt_succ_iff.mp j.isLt)
  simpa [sorted_agrees,j,σ] using H
end SmoothMultiset

namespace SmoothMultiset
open Set Finset Polynomial
open scoped ContDiff

/-- Rolle points in consecutive interpolation gaps remain strictly ordered, even when the
original nodes are arbitrarily close. -/
theorem rolle_nodes {n : ℕ} {a b : ℝ} {f : ℝ→ℝ} (p : ℝ[X])
    (smooth : ∀t∈Icc a b, DifferentiableAt ℝ f t)
    (nodes : Fin (n+1)→ℝ) (ordered : StrictMono nodes) (inside : ∀i,nodes i∈Icc a b)
    (match' : ∀i,p.eval (nodes i)=f (nodes i)) :
    ∃ z : Fin n→ℝ,StrictMono z ∧ (∀i,z i∈Icc a b) ∧ ∀i,p.derivative.eval (z i)=deriv f (z i) := by
  have one (i : Fin n) : ∃ z∈Ioo (nodes i.castSucc) (nodes i.succ),p.derivative.eval z=deriv f z := by
    have seg : Icc (nodes i.castSucc) (nodes i.succ)⊆Icc a b := Icc_subset_Icc (inside _).1 (inside _).2
    have derivs (t) (ht : t∈Icc (nodes i.castSucc) (nodes i.succ)) :=
      (p.hasDerivAt t).sub (smooth t (seg ht)).hasDerivAt
    have cont : ContinuousOn (fun t => p.eval t-f t) (Icc (nodes i.castSucc) (nodes i.succ)) :=
      fun t ht => (derivs t ht).continuousAt.continuousWithinAt
    obtain ⟨z,hz,H⟩ := exists_hasDerivAt_eq_zero (ordered (Fin.castSucc_lt_succ (i:=i))) cont
      (by simp [match']) (fun t ht => derivs t (Ioo_subset_Icc_self ht))
    exact ⟨z,hz,sub_eq_zero.mp H⟩
  choose z hz he using one
  refine ⟨z,fun i j ij => ?_,fun i => ⟨(inside _).1.trans (hz i).1.le,(hz i).2.le.trans (inside _).2⟩,he⟩
  exact (hz i).2.trans_le ((ordered.monotone (show i.succ≤j.castSucc from ij)).trans (hz j).1.le)

/-- Interpolation at k+1 distinct nodes has a uniform coefficient bound in terms of the first k
derivatives on their common bounded interval. The constant is independent of node separation. -/
theorem uniform_interpolant (k : ℕ) {R M a b : ℝ} (Rpos : 1≤R) (Mpos : 0≤M)
    (rangeBound : ∀t∈Icc a b,|t|≤R) : ∃ B : ℝ,0≤B ∧ ∀ f : ℝ→ℝ,
    (∀t∈Icc a b,ContDiffAt ℝ ∞ f t) → (∀j≤k,∀t∈Icc a b,|iteratedDeriv j f t|≤M) →
    ∀p : ℝ[X],p.natDegree≤k → ∀ nodes : Fin (k+1)→ℝ,StrictMono nodes →
    (∀i,nodes i∈Icc a b) → (∀i,p.eval (nodes i)=f (nodes i)) → ∀j,|p.coeff j|≤B := by
  induction k with
  | zero =>
    refine ⟨M,Mpos,fun f _ lim p deg n _ ins eq j => ?_⟩
    cases j with
    | zero =>
      have v := eq 0
      conv_lhs at v => rw [eq_C_of_natDegree_le_zero deg,eval_C]
      simpa only [v,iteratedDeriv_zero] using lim 0 le_rfl _ (ins 0)
    | succ j => rw [coeff_eq_zero_of_natDegree_lt (by omega),abs_zero]; exact Mpos
  | succ k ih =>
    obtain ⟨B,Bpos,ind⟩ := ih
    let S := ((k:ℝ)+1)*(B*R^(k+1))
    refine ⟨M+S+B,by dsimp [S]; positivity,fun f smooth lim p deg n ord ins eq j => ?_⟩
    obtain ⟨z,zo,zi,ze⟩ := rolle_nodes p (fun t ht => (smooth t ht).differentiableAt (by simp)) n ord ins eq
    have dlim (d) (hd : d≤k) (t) (ht : t∈Icc a b) : |iteratedDeriv d (deriv f) t|≤M := by
      rw [←iteratedDeriv_succ']; exact lim _ (Nat.succ_le_succ hd) _ ht
    have prim := ind (deriv f) (fun t ht => (smooth t ht).derivWithin (by simp)) dlim p.derivative
      ((natDegree_derivative_le p).trans (by omega)) z zo zi ze
    have large (i : ℕ) : |p.coeff (i+1)|≤B := by
      have h := prim i
      rw [coeff_derivative,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (i:ℝ)+1)] at h
      nlinarith [mul_nonneg (abs_nonneg (p.coeff (i+1))) (Nat.cast_nonneg (α:=ℝ) i)]
    have s0 : 0≤S := by dsimp [S]; positivity
    cases j with
    | succ i => linarith [large i]
    | zero =>
      let t := n 0
      have bound := rangeBound t (ins 0)
      have value : |p.eval t|≤M := by simpa [t,eq] using lim 0 (by omega) _ (ins 0)
      have decomp : p.eval t=p.coeff 0+∑ i∈Finset.range (k+1),p.coeff (i+1)*t^(i+1) := by
        rw [eval_eq_sum_range' (Nat.lt_succ_of_le deg),sum_range_succ']; simp [add_comm]
      have small : |∑ i∈Finset.range (k+1),p.coeff (i+1)*t^(i+1)|≤S := by
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        calc
          _ ≤ ∑ _i∈Finset.range (k+1),B*R^(k+1) := by
            apply sum_le_sum
            intro i hi
            rw [abs_mul,abs_pow]
            exact mul_le_mul (large i) ((pow_le_pow_left₀ (abs_nonneg t) bound _).trans
              (pow_le_pow_right₀ Rpos (Nat.succ_le_of_lt (mem_range.mp hi)))) (by positivity) Bpos
          _ = _ := by simp [S]
      have c0 := abs_sub (p.eval t) (∑ i∈Finset.range (k+1),p.coeff (i+1)*t^(i+1))
      rw [decomp,add_sub_cancel_right] at c0
      rw [decomp] at value
      linarith
end SmoothMultiset

namespace SmoothMultiset
open Set Finset Polynomial Filter
open scoped ContDiff Topology

/-- Repeated partial derivative in the location coordinate, keeping the bias fixed. -/
def partialSnd : ℕ→((ℝ×ℝ)→ℝ)→(ℝ×ℝ)→ℝ
  | 0,f => f
  | n+1,f => fun z => fderiv ℝ (partialSnd n f) z (0,1)

theorem partial_smooth {f : (ℝ×ℝ)→ℝ} (hf : ∀ z : ℝ×ℝ,0<z.2 → ContDiffAt ℝ ∞ f z)
    (n : ℕ) {z : ℝ×ℝ} (hz : 0<z.2) : ContDiffAt ℝ ∞ (partialSnd n f) z := by
  induction n with
  | zero => exact hf z hz
  | succ k ih => exact (ih.fderiv_right (by simp)).clm_apply contDiffAt_const

theorem partial_eq_iterated {f : (ℝ×ℝ)→ℝ} (hf : ∀ z : ℝ×ℝ,0<z.2 → ContDiffAt ℝ ∞ f z)
    (n : ℕ) (b y : ℝ) (hy : 0<y) : iteratedDeriv n (fun t => f (b,t)) y=partialSnd n f (b,y) := by
  induction n generalizing y with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have germ : iteratedDeriv k (fun t => f (b,t)) =ᶠ[𝓝 y] fun t => partialSnd k f (b,t) := by
      filter_upwards [Ioi_mem_nhds hy] with t ht using ih t ht
    rw [germ.deriv_eq]
    have arg : HasDerivAt (fun t : ℝ => (b,t)) (0,1) y := (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    exact ((partial_smooth hf k (z:=(b,y)) hy).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y arg |>.deriv

/-- Bounded intervals of positive locations and bounded bias parameters give a single coefficient
bound for every interpolating polynomial, uniformly allowing arbitrarily near collisions. -/
theorem bounded_feature_interpolant (k : ℕ) (f : (ℝ×ℝ)→ℝ)
    (hf : ∀ z : ℝ×ℝ,0<z.2 → ContDiffAt ℝ ∞ f z)
    (a b c d : ℝ) (apos : 0<a) : ∃ B : ℝ,0≤B ∧ ∀u∈Icc c d,∀s : Finset ℝ,
      (∀t∈s,t∈Icc a b) → s.card≤k+1 → ∃ p : ℝ[X],p.natDegree≤k ∧
        (∀ t∈s,p.eval t=f (u,t)) ∧ ∀ j,|p.coeff j|≤B := by
  classical
  have bound (j : ℕ) : ∃ M : ℝ,∀ z∈Icc c d ×ˢ Icc a b,|partialSnd j f z|≤M := by
    obtain ⟨M,H⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (f:=partialSnd j f) (fun z hz => (partial_smooth hf j (apos.trans_le hz.2.1)).continuousAt.continuousWithinAt)
    exact ⟨M,fun z hz => H z hz⟩
  choose C hc using bound
  let M := (range (k+1)).sup' (by simp) C ⊔ 0
  have M0 : 0≤M := le_max_right _ _
  have jac {u t : ℝ} (hu : u∈Icc c d) (ht : t∈Icc a b) {j : ℕ} (hj : j≤k) : |iteratedDeriv j (fun t => f (u,t)) t|≤M := by
    rw [partial_eq_iterated hf _ _ _ (apos.trans_le ht.1)]
    exact (hc j _ ⟨hu,ht⟩).trans ((Finset.le_sup' C (mem_range.mpr (Nat.lt_succ_of_le hj))).trans (le_max_left _ _))
  let R := max 1 b
  have absBound (t : ℝ) (ht : t∈Icc a b) : |t|≤R  := by rw [abs_of_pos (apos.trans_le ht.1)]; exact ht.2.trans (le_max_right _ _)
  choose B H0 H using (fun n => uniform_interpolant n (le_max_left 1 b) M0 absBound)
  let Bmax := (range (k+1)).sup' (by simp) B
  have Ble {j} (hj : j≤k) : B j≤Bmax := le_sup' B (mem_range.mpr (Nat.lt_succ_of_le hj))
  refine ⟨Bmax,(H0 0).trans (Ble (Nat.zero_le _)),fun u hu s ins card => ?_⟩
  rcases s.eq_empty_or_nonempty with rfl|ne
  · exact ⟨0,by simp,by simp,fun j => by simpa using (H0 0).trans (Ble (Nat.zero_le k))⟩
  obtain ⟨n,cardn⟩ := Nat.exists_eq_succ_of_ne_zero ne.card_pos.ne'
  have nk : n≤k := by omega
  let p := Lagrange.interpolate s id (fun t => f (u,t))
  have deg : p.natDegree≤n := by
    by_cases zero : p=0
    · simp [zero]
    have d' := Lagrange.degree_interpolate_lt (fun t => f (u,t)) (Set.injOn_id (s: Set ℝ))
    rw [cardn] at d'
    exact Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt (p:=p) zero).mpr d')
  have on (t) (ht : t∈s) : p.eval t=f (u,t) := Lagrange.eval_interpolate_at_node _ (Set.injOn_id _) ht
  let e := s.orderEmbOfFin cardn
  have unit := H n (fun t => f (u,t)) (fun t ht => (hf (u,t) (apos.trans_le ht.1)).comp t
      (contDiffAt_const.prodMk contDiffAt_id)) (fun j hj t ht => jac hu ht (hj.trans nk))
    p deg e e.strictMono (fun i => ins _ (s.orderEmbOfFin_mem cardn i)) (fun i => on _ (s.orderEmbOfFin_mem cardn i))
  exact ⟨p,deg.trans nk,on,fun j => (unit j).trans (Ble nk)⟩
end SmoothMultiset

namespace SmoothMultiset
open Real Finset Polynomial Set
open scoped ContDiff

def gaussian (x b : ℝ) := exp (-(x-b)^2)

def gaussianSum {n : ℕ} (x : Fin n→ℝ) (b : ℝ) := ∑ i,gaussian (x i) b

def shiftedMoment (h : ℝ) (j : ℕ) (z : ℝ×ℝ) :=
  (log z.2/(2*h))^j*exp ((log z.2/(2*h)-z.1)^2)

theorem shiftedMoment_smooth (h : ℝ) (j : ℕ) (z : ℝ×ℝ) (hz : 0<z.2) :
    ContDiffAt ℝ ∞ (shiftedMoment h j) z := by
  unfold shiftedMoment
  fun_prop (disch := exact hz.ne')

theorem gaussian_progression (x u h : ℝ) (l : ℕ) :
    (exp (2*h*x))^l*gaussian x u=exp ((u+(l:ℝ)*h)^2-u^2)*gaussian x (u+(l:ℝ)*h) := by
  rw [←exp_nat_mul,gaussian,gaussian,←exp_add,←exp_add]; congr 1; ring

/-- On any collection of at most k+1 nodes, each fixed monomial is reproduced exactly by k+1
Gaussian translates. Their biases form one fixed-step progression, and the coefficients stay
uniformly bounded as the nodes collide and as the starting bias varies over a bounded interval. -/
theorem gaussian_reproduces (k j : ℕ) {R h : ℝ} (R0 : 0≤R) (hp : 0<h) (c d : ℝ) :
    ∃ B : ℝ,0≤B ∧ ∀u∈Icc c d,∀s : Finset ℝ,(∀x∈s,|x|≤R) → s.card≤k+1 →
    ∃ A : Fin (k+1)→ℝ,(∀l,|A l|≤B) ∧ ∀x∈s,x^j=∑ l,A l*gaussian x (u+(l.val:ℝ)*h) := by
  classical
  let T := fun x : ℝ => exp (2*h*x)
  let a := exp (-(2*h*R))
  let b := exp (2*h*R)
  obtain ⟨D,D0,H⟩ := bounded_feature_interpolant k (shiftedMoment h j) (shiftedMoment_smooth h j)
    a b c d (exp_pos _)
  let U := max |c| |d|
  let L := U+(k:ℝ)*h
  have u0 : 0≤U := (abs_nonneg c).trans (le_max_left _ _)
  have l0 : 0≤L := by dsimp [L]; positivity
  refine ⟨D*exp (L^2),by positivity,fun u hu s bound card => ?_⟩
  have on : ∀ t∈s.image T,t∈Icc a b := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨lo,hi⟩ := abs_le.mp (bound x hx)
    exact ⟨exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left lo hp.le]),
      exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hi hp.le])⟩
  obtain ⟨p,deg,at_nodes,coeffs⟩ := H u hu (s.image T) on (card_image_le.trans card)
  let A := fun l : Fin (k+1) => p.coeff l*exp ((u+(l.val:ℝ)*h)^2-u^2)
  refine ⟨A,fun l => ?_,fun x hx => ?_⟩
  · have ub : |u|≤U := (abs_le.mpr ⟨by have := neg_abs_le c; have := le_max_left |c| |d|; linarith [hu.1],
        hu.2.trans ((le_abs_self d).trans (le_max_right _ _))⟩)
    have ll : (l.val:ℝ)≤k := by exact_mod_cast Nat.lt_succ_iff.mp l.isLt
    have mag : |u+(l.val:ℝ)*h|≤L := (abs_add_le _ _).trans (by rw [abs_of_nonneg (by positivity : 0≤(l.val:ℝ)*h)]; dsimp [L]; gcongr)
    have sq := (sq_le_sq₀ (abs_nonneg _) l0).mpr mag
    rw [sq_abs] at sq
    have ex := exp_le_exp.mpr (show (u+(l.val:ℝ)*h)^2-u^2≤L^2 by linarith [sq_nonneg u])
    dsimp [A]; rw [abs_mul,abs_of_pos (exp_pos _)]; gcongr; exact coeffs _
  · have eval := at_nodes (T x) (mem_image_of_mem T hx)
    have div : log (T x)/(2*h)=x := by rw [show log (T x)=2*h*x from log_exp _]; field_simp
    simp only [shiftedMoment,div] at eval
    have source : x^j=p.eval (T x)*gaussian x u := by
      rw [eval,gaussian,mul_assoc,←exp_add,add_neg_cancel,exp_zero,mul_one]
    rw [source,eval_eq_sum_range' (Nat.lt_succ_of_le deg),sum_mul,←Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro l _
    change (p.coeff l*(T x)^l.val)*gaussian x u=(p.coeff l*exp ((u+(l.val:ℝ)*h)^2-u^2))*gaussian x (u+(l.val:ℝ)*h)
    rw [mul_assoc,mul_assoc,gaussian_progression]

/-- Power-sum differences on bounded multisets are dominated by their actual Gaussian feature
responses, with one uniform constant for every bounded starting bias. -/
theorem gaussian_moment_control (k j : ℕ) {R h : ℝ} (R0 : 0≤R) (hp : 0<h) (c d : ℝ) :
    ∃ C : ℝ,0≤C ∧ ∀u∈Icc c d,∀ n m : ℕ,n+m≤k+1 → ∀x : Fin n→ℝ,∀y : Fin m→ℝ,
    (∀i,|x i|≤R) → (∀i,|y i|≤R) → ∀ ε : ℝ,0≤ε →
    (∀ l : Fin (k+1),|gaussianSum x (u+(l.val:ℝ)*h)-gaussianSum y (u+(l.val:ℝ)*h)|≤ε) →
    |(∑ i,x i^j)-(∑ i,y i^j)|≤C*ε := by
  classical
  obtain ⟨B,b0,H⟩ := gaussian_reproduces k j R0 hp c d
  refine ⟨((k:ℝ)+1)*B,by positivity,fun u hu n m sz x y bx by' ε ep bound => ?_⟩
  let s : Finset ℝ := (Finset.univ.image x) ∪ (Finset.univ.image y)
  have sx (i) : x i∈s := Finset.mem_union_left _ (mem_image_of_mem x (mem_univ i))
  have sy (i) : y i∈s := Finset.mem_union_right _ (mem_image_of_mem y (mem_univ i))
  have br (a) (ha : a∈s) : |a|≤R := by
    rcases Finset.mem_union.mp ha with h|h
    · obtain ⟨j,_,rfl⟩ := mem_image.mp h; exact bx j
    · obtain ⟨j,_,rfl⟩ := mem_image.mp h; exact by' j
  have nx : (Finset.univ.image x).card≤n := by simpa using (Finset.card_image_le (s:=Finset.univ) (f:=x))
  have ny : (Finset.univ.image y).card≤m := by simpa using (Finset.card_image_le (s:=Finset.univ) (f:=y))
  have sz' : s.card≤k+1 := (Finset.card_union_le _ _).trans ((Nat.add_le_add nx ny).trans sz)
  obtain ⟨A,aBound,eval⟩ := H u hu s br sz'
  have expand {t : ℕ} (f : Fin t→ℝ) (hf : ∀i,f i∈s) : ∑ i,f i^j=∑ l,A l*gaussianSum f (u+(l.val:ℝ)*h) := by
    calc
      _ = ∑ i,∑ l,A l*gaussian (f i) (u+(l.val:ℝ)*h) := sum_congr rfl fun i _ => eval _ (hf i)
      _ = _ := by rw [sum_comm]; simp [gaussianSum,mul_sum]
  rw [expand x sx,expand y sy,←sum_sub_distrib]
  simp_rw [←mul_sub]
  calc
    _ ≤ ∑ l,|A l*(gaussianSum x (u+(l.val:ℝ)*h)-gaussianSum y (u+(l.val:ℝ)*h))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : Fin (k+1),B*ε := sum_le_sum fun l _ => by rw [abs_mul]; exact mul_le_mul (aBound l) (bound l) (abs_nonneg _) b0
    _ = _ := by simp; ring
end SmoothMultiset

namespace SmoothMultiset
open Real Finset Set

def responseSum (K : ℕ) {n m : ℕ} (x : Fin n→ℝ) (y : Fin m→ℝ) (u h : ℝ) :=
  ∑ l : Fin (K+1),|gaussianSum x (u+(l.val:ℝ)*h)-gaussianSum y (u+(l.val:ℝ)*h)|

theorem response_nonneg (K : ℕ) {n m : ℕ} (x : Fin n→ℝ) (y : Fin m→ℝ) (u h : ℝ) :
    0≤responseSum K x y u h := sum_nonneg fun _ _ => abs_nonneg _

theorem response_slot (K : ℕ) {n m : ℕ} (x : Fin n→ℝ) (y : Fin m→ℝ) (u h : ℝ) (l : Fin (K+1)) :
    |gaussianSum x (u+(l.val:ℝ)*h)-gaussianSum y (u+(l.val:ℝ)*h)|≤responseSum K x y u h :=
  by
    unfold responseSum
    exact single_le_sum (f:=fun l : Fin (K+1) => |gaussianSum x (u+(l.val:ℝ)*h)-gaussianSum y (u+(l.val:ℝ)*h)|) (fun _ _ => abs_nonneg _) (mem_univ l)

/-- Gaussian finite-bank responses bound the m-th power of the distance in a single matching of
real m-point multisets, with constants uniform in all bias progressions within the given range. -/
theorem gaussian_match (k : ℕ) {R h : ℝ} (R0 : 0≤R) (hp : 0<h) (c d : ℝ) :
    ∃ C : ℝ,0<C ∧ ∀u∈Icc c d,∀x y : Fin (k+1)→ℝ,(∀i,|x i|≤R) → (∀i,|y i|≤R) →
    ∃ σ : Equiv.Perm (Fin (k+1)),∀i,|x i-y (σ i)|^(k+1)≤C*responseSum (2*k+1) x y u h := by
  classical
  choose B B0 H using (fun j : ℕ => gaussian_moment_control (2*k+1) j R0 hp c d)
  let T := (range (k+1)).sup' (by simp) (fun j => B (j+1))
  have nonneg : 0≤T := (B0 1).trans (Finset.le_sup' (s:=range (k+1)) (fun j => B (j+1)) (by simp : 0∈range (k+1)))
  let C := 1 + |momentConstant k R| * T
  have cpos : 0<C := by dsimp [C]; positivity
  refine ⟨C,cpos,fun u hu x y bx by' => ?_⟩
  let Z := responseSum (2*k+1) x y u h
  have z0 : 0≤Z := response_nonneg _ _ _ _ _
  have mom (j) (hj : j≤k) : |(∑ i,y i^(j+1))-(∑ i,x i^(j+1))|≤T*Z := by
    have eq := H (j+1) u hu (k+1) (k+1) (by omega) x y bx by' Z z0 (response_slot _ _ _ _ _)
    rw [abs_sub_comm] at eq
    exact eq.trans (mul_le_mul_of_nonneg_right (Finset.le_sup' (fun l => B (l+1)) (mem_range.mpr (Nat.lt_succ_of_le hj))) z0)
  obtain ⟨σ,Hσ⟩ := matched_moment_bound x y R0 (mul_nonneg nonneg z0) bx by' mom
  refine ⟨σ,fun i => (Hσ i).trans ?_⟩
  change momentConstant k R*(T*Z)≤C*Z
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ z0
  dsimp [C]
  linarith [mul_le_mul_of_nonneg_right (le_abs_self (momentConstant k R)) nonneg]

/-- The zeroth moment gives a positive response gap for every pair of differing cardinalities. -/
theorem gaussian_unequal (K : ℕ) {R h : ℝ} (R0 : 0≤R) (hp : 0<h) (c d : ℝ) :
    ∃ C : ℝ,0<C ∧ ∀u∈Icc c d,∀n m,n+m≤K+1 → n≠m → ∀x : Fin n→ℝ,∀y : Fin m→ℝ,
      (∀i,|x i|≤R) → (∀i,|y i|≤R) → 1≤C*responseSum K x y u h := by
  obtain ⟨B,B0,H⟩ := gaussian_moment_control K 0 R0 hp c d
  refine ⟨B+1,by linarith,fun u hu n m sz ne x y bx by' => ?_⟩
  let Z := responseSum K x y u h
  have z0 : 0≤Z := response_nonneg _ _ _ _ _
  have eq := H u hu n m sz x y bx by' Z z0 (response_slot _ _ _ _ _)
  simp only [pow_zero,sum_const,card_univ,Fintype.card_fin,nsmul_one] at eq
  have lb : 1≤|(n:ℝ)-m| := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast lt.le))]
      have step : (n:ℝ)+1≤m := by exact_mod_cast (Nat.succ_le_of_lt lt)
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast gt.le))]
      have step : (m:ℝ)+1≤n := by exact_mod_cast (Nat.succ_le_of_lt gt)
      linarith
  change 1≤(B+1)*Z
  nlinarith
end SmoothMultiset

namespace SmoothMultiset
open Set Metric MeasureTheory Module
open scoped InnerProductSpace ENNReal
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I] [Nonempty I]
abbrev Directions (E : Type*) [NormedAddCommGroup E] := sphere (0:E) 1

def safeDirections (c : ℝ) (u : I→Directions E) :=
  {v : Directions E | ∀ i,c < |⟪(u i:E),(v:E)⟫_ℝ|}

theorem avoid_all (u : I→Directions E) : ∃ v : Directions E,∀ i,⟪(u i:E),(v:E)⟫_ℝ≠0 := by
  let f := fun i => (innerSL ℝ (u i:E)).toLinearMap
  have good (i : I) : ∃ x : E,f i x≠0 := by
    refine ⟨u i,?_⟩
    change ⟪(u i:E),(u i:E)⟫_ℝ≠0
    simp [real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp (u i).property]
  obtain ⟨x,hx⟩ := Dual.exists_forall_ne_zero_of_forall_exists f good
  have nz : x≠0 := by
    intro ex
    simpa [ex] using hx (Classical.choice inferInstance)
  refine ⟨⟨‖x‖⁻¹ • x,mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜:=ℝ) nz)⟩,fun i => ?_⟩
  change ⟪(u i:E),‖x‖⁻¹ • x⟫_ℝ≠0
  rw [real_inner_smul_right]
  exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr nz)) (hx i)

theorem local_protection (u : I→Directions E) : ∃ c : ℝ,0<c ∧
    ∃ v : Directions E,∃ U : Set (I→Directions E),∃ V : Set (Directions E),
      IsOpen U ∧ IsOpen V ∧ u∈U ∧ v∈V ∧ ∀ y∈U,V⊆safeDirections c y := by
  classical
  obtain ⟨v,hv⟩ := avoid_all u
  let c := Finset.univ.inf' Finset.univ_nonempty (fun i => |⟪(u i:E),(v:E)⟫_ℝ|)/2
  have minpos : 0<Finset.univ.inf' Finset.univ_nonempty (fun i => |⟪(u i:E),(v:E)⟫_ℝ|) :=
    by simpa only [Finset.lt_inf'_iff] using (fun (i : I) (_ : i∈(Finset.univ:Finset I)) => abs_pos.mpr (hv i))
  have co : IsOpen {z : (I→Directions E) × Directions E | ∀ i, c < |⟪(z.1 i:E),(z.2:E)⟫_ℝ|} := by
    simp only [setOf_forall]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_lt continuous_const
    fun_prop
  have hit : ∀ i,c < |⟪(u i:E),(v:E)⟫_ℝ| := by
    intro i
    have low := Finset.inf'_le (s:=Finset.univ) (f:=fun j => |⟪(u j:E),(v:E)⟫_ℝ|) (Finset.mem_univ i)
    dsimp [c]; linarith
  obtain ⟨U,V,hU,hV,hu,hv',inc⟩ := isOpen_prod_iff.mp co u v hit
  exact ⟨c,div_pos minpos (by norm_num),v,U,V,hU,hV,hu,hv',fun y hy z hz => inc (a:=(y,z)) ⟨hy,hz⟩⟩

/-- With a single margin and probability independent of the configuration, a random direction
simultaneously preserves all of finitely many specified normalized differences. A single finite
bank of directions also supplies such a direction for every configuration. -/
theorem protected_projection [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (ν : Measure (Directions E))
    [ν.IsOpenPosMeasure] : ∃ c : ℝ,0<c ∧ ∃ η : ℝ≥0∞,0<η ∧ ∃ bank : Finset (Directions E),
    ∀ u : I→Directions E,η≤ν (safeDirections c u) ∧ ∃ v∈bank,v∈safeDirections c u := by
  classical
  letI : Nonempty (Directions E) := by
    obtain ⟨z,hz⟩ := exists_ne (0:E)
    exact ⟨⟨‖z‖⁻¹ • z,mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜:=ℝ) hz)⟩⟩
  choose c hc v U V ho hv hu hit covers using (local_protection (E:=E) (I:=I))
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover U ho (by intro z _; exact mem_iUnion.mpr ⟨z,hu z⟩)
  have chooseT (u : I→Directions E) : ∃ z∈T,u∈U z := by simpa using hT (mem_univ u)
  have ne : T.Nonempty := by obtain ⟨z,hz,_⟩ := chooseT (fun _ => Classical.choice inferInstance); exact ⟨z,hz⟩
  let margin := T.inf' ne c
  let mass := T.inf' ne (fun z => ν (V z))
  refine ⟨margin,(by simpa only [margin,Finset.lt_inf'_iff] using (fun z (_ : z∈T) => hc z)),mass,?_,T.image v,fun u => ?_⟩
  · simp only [mass,Finset.lt_inf'_iff]
    intro z _
    exact (hv z).measure_pos ν ⟨v z,hit z⟩
  · obtain ⟨z,hz,hU⟩ := chooseT u
    have incl : V z ⊆ safeDirections margin u := fun x hx i =>
      (Finset.inf'_le c hz).trans_lt (covers z u hU hx i)
    exact ⟨(Finset.inf'_le _ hz).trans (measure_mono incl),v z,Finset.mem_image_of_mem v hz,incl (hit z)⟩
end SmoothMultiset

namespace SmoothMultiset
open Set Finset Metric MeasureTheory
open scoped InnerProductSpace ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]

def defaultDirection : Directions E :=
  let z := (exists_ne (0:E)).choose
  ⟨‖z‖⁻¹ • z,mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜:=ℝ) (exists_ne (0:E)).choose_spec)⟩

def normalized (x : E) : Directions E := by
  classical
  exact if h : x=0 then defaultDirection else ⟨‖x‖⁻¹ • x,mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜:=ℝ) h)⟩

def project (a : Directions E) (x : E) := ⟪x,(a:E)⟫_ℝ

theorem norm_projection {c : ℝ} {x : E} {v : Directions E} (good : c < |project v (normalized x:E)|) :
    c*‖x‖≤|project v x| := by
  by_cases zx : x=0
  · simp [zx,project]
  have nn := norm_pos_iff.mpr zx
  simp only [normalized,dif_neg zx,project,real_inner_smul_left,abs_mul,abs_inv,abs_norm] at good
  have H := mul_lt_mul_of_pos_left good nn
  rw [←mul_assoc,mul_inv_cancel₀ nn.ne',one_mul,mul_comm] at H
  exact H.le

def padded {n m : ℕ} (x : Fin m→E) (z : E) (i : Fin n) := if hi : i.val<m then x ⟨i.val,hi⟩ else z

def matchingCost {n : ℕ} (x y : Fin n→E) := Finset.univ.inf' Finset.univ_nonempty
  (fun σ : Equiv.Perm (Fin n) => ∑ i,dist (x i) (y (σ i)))
theorem matching_nonneg {n : ℕ} (x y : Fin n→E) : 0≤matchingCost x y :=
  Finset.le_inf' _ _ fun _ _ => sum_nonneg fun _ _ => dist_nonneg

theorem matching_le {n : ℕ} (x y : Fin n→E) (σ : Equiv.Perm (Fin n)) : matchingCost x y≤∑ i,dist (x i) (y (σ i)) :=
  Finset.inf'_le _ (mem_univ σ)

/-- Translate protected directions for unit difference vectors back into the actual probe distances. -/
theorem real_projection_bank [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (k : ℕ) (ν : Measure (Directions E)) [ν.IsOpenPosMeasure] :
    ∃ c : ℝ,0<c ∧ ∃ η : ℝ≥0∞,0<η ∧ ∃ bank : Finset (Directions E),∀ x y : Fin (k+1)→E,
      let safe := {a : Directions E | ∀ i j,c*dist (x i) (y j)≤|project a (x i)-project a (y j)|}
      η≤ν safe ∧ ∃a∈bank,a∈safe := by
  classical
  obtain ⟨c,cp,η,ep,bank,all⟩ := protected_projection (I:=Fin (k+1) × Fin (k+1)) ν
  refine ⟨c,cp,η,ep,bank,fun x y => ?_⟩
  let u := fun ij : Fin (k+1) × Fin (k+1) => normalized (x ij.1-y ij.2)
  obtain ⟨hν,a,ab,ha⟩ := all u
  have inc {a : Directions E} (h : a∈safeDirections c u) (i j : Fin (k+1)) :
      c*dist (x i) (y j)≤|project a (x i)-project a (y j)| := by
    have H := norm_projection (v:=a) (x:=x i-y j) (h (i,j))
    simpa only [dist_eq_norm,project,inner_sub_left] using H
  exact ⟨hν.trans (measure_mono fun _ h i j => inc h i j),a,ab,inc ha⟩
end SmoothMultiset

namespace SmoothMultiset
open Finset Metric Set
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]

theorem projection_size (a : Directions E) (x : E) : |project a x|≤‖x‖ := by
  simpa [project,mem_sphere_zero_iff_norm.mp a.property] using abs_real_inner_le_norm x (a:E)

theorem padded_size {n m : ℕ} {R : ℝ} (x : Fin m→E) (z : E) (bound : ∀i,‖x i‖≤R) (blank : ‖z‖≤R) (i : Fin n) :
    ‖padded x z i‖≤R := by unfold padded; split <;> first | apply bound | exact blank

theorem padded_sum {n m : ℕ} (le : m≤n) (x : Fin m→E) (z : E) (v : Directions E) (b : ℝ) :
    gaussianSum (fun i : Fin n => project v (padded x z i)) b =
    gaussianSum (fun i => project v (x i)) b + (n-m)*gaussian (project v z) b := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [gaussianSum,Fin.sum_univ_add]
  simp only [padded,Fin.val_castAdd,Fin.isLt,dif_pos,Fin.val_natAdd,Nat.not_lt.mpr (Nat.le_add_right _ _),
    dif_neg,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,add_sub_cancel_left]
  simp [gaussianSum]

theorem padded_response (K n : ℕ) {m : ℕ} (le : m≤n) (x y : Fin m→E) (z : E) (v : Directions E) (u h : ℝ) :
    responseSum K (fun i : Fin n => project v (padded x z i)) (fun i : Fin n => project v (padded y z i)) u h=
      responseSum K (fun i => project v (x i)) (fun i => project v (y i)) u h := by
  unfold responseSum
  apply sum_congr rfl
  intro l _
  rw [padded_sum le,padded_sum le,add_sub_add_right_eq_sub]

/-- The m-th moment matching estimate controls the sum matching cost by its worst matched pair. -/
theorem cost_from_projection {k : ℕ} (x y : Fin (k+1)→E) (a : Directions E) {c L : ℝ}
    (cp : 0<c) (good : ∀i j,c*dist (x i) (y j)≤|project a (x i)-project a (y j)|)
    (σ : Equiv.Perm (Fin (k+1))) (bound : ∀i,|project a (x i)-project a (y (σ i))|^(k+1)≤L) :
    (matchingCost x y)^(k+1)≤(((k:ℝ)+1)/c)^(k+1)*L := by
  obtain ⟨j,maxim⟩ := Finite.exists_max (fun i => dist (x i) (y (σ i)))
  have cost : matchingCost x y≤((k:ℝ)+1)*dist (x j) (y (σ j)) := (matching_le x y σ).trans
    (by simpa using sum_le_sum (s:=Finset.univ) (fun i _ => maxim i))
  have lo : dist (x j) (y (σ j)) ≤ |project a (x j)-project a (y (σ j))|/c := by
    rw [le_div_iff₀ cp,mul_comm]; exact good j (σ j)
  have linear : matchingCost x y≤(((k:ℝ)+1)/c)*|project a (x j)-project a (y (σ j))| :=
    cost.trans ((mul_le_mul_of_nonneg_left lo (by positivity)).trans_eq (by ring))
  have pow := pow_le_pow_left₀ (matching_nonneg x y) linear (k+1)
  rw [mul_pow] at pow
  exact pow.trans (mul_le_mul_of_nonneg_left (bound j) (by positivity))

/-- A protected direction and a uniformly shifted finite grid of Gaussian biases detect the
full padded matching distance to exponent N for multisets of any sizes bounded by N. -/
theorem directional_gaussian (k : ℕ) {R h c : ℝ} (R0 : 0≤R) (hp : 0<h) (cp : 0<c) (a b : ℝ) :
    ∃ C : ℝ,0<C ∧ ∀u∈Icc a b,∀m n : ℕ,m≤k+1 → n≤k+1 → ∀x : Fin m→E,∀y : Fin n→E,∀z : E,
      (∀i,‖x i‖≤R) → (∀i,‖y i‖≤R) → ‖z‖≤R → ∀v : Directions E,
      (∀ i j : Fin (k+1),c*dist (padded x z i) (padded y z j)≤|project v (padded x z i)-project v (padded y z j)|) →
      (matchingCost (n:=k+1) (padded x z) (padded y z))^(k+1) ≤
        C*responseSum (2*k+1) (fun i => project v (x i)) (fun i => project v (y i)) u h := by
  obtain ⟨A,apos,match'⟩ := gaussian_match k R0 hp a b
  obtain ⟨B,bpos,unequal⟩ := gaussian_unequal (2*k+1) R0 hp a b
  let L := (((k:ℝ)+1)/c)^(k+1)*A
  let U := (((k:ℝ)+1)*(2*R))^(k+1)*B
  let C := 1+max L U
  have L0 : 0≤L := by dsimp [L]; positivity
  have cpos : 0<C := by dsimp [C]; linarith [le_max_left L U]
  refine ⟨C,cpos,fun u hu m n mk nk x y z bx by' bz v good => ?_⟩
  let X := padded (n:=k+1) x z
  let Y := padded (n:=k+1) y z
  let Z := responseSum (2*k+1) (fun i => project v (x i)) (fun i => project v (y i)) u h
  have zp : 0≤Z := response_nonneg _ _ _ _ _
  by_cases eq : m=n
  · subst n
    obtain ⟨σ,H⟩ := match' u hu (project v ∘ X) (project v ∘ Y)
      (fun i => (projection_size _ _).trans (padded_size x z bx bz i))
      (fun i => (projection_size _ _).trans (padded_size y z by' bz i))
    have G := cost_from_projection X Y v cp good σ H
    change _ ≤ _*(A*responseSum (2*k+1) (fun i : Fin (k+1) => project v (padded x z i)) (fun i : Fin (k+1) => project v (padded y z i)) u h) at G
    rw [padded_response _ _ mk,←mul_assoc] at G
    exact G.trans (mul_le_mul_of_nonneg_right (show L≤C by dsimp [C]; linarith [le_max_left L U]) zp)
  · have G := unequal u hu m n (by omega) eq (project v ∘ x) (project v ∘ y)
      (fun i => (projection_size _ _).trans (bx i)) (fun i => (projection_size _ _).trans (by' i))
    have each (i : Fin (k+1)) : dist (X i) (Y i) ≤ 2*R := by
      have H := dist_le_norm_add_norm (X i) (Y i)
      linarith [padded_size x z bx bz i,padded_size y z by' bz i]
    have cost : matchingCost X Y≤((k:ℝ)+1)*(2*R) := (matching_le X Y (Equiv.refl _)).trans
      (by simpa using sum_le_sum (s:=Finset.univ) (fun i _ => each i))
    have q := pow_le_pow_left₀ (matching_nonneg X Y) cost (k+1)
    have alt := le_mul_of_one_le_right (show 0≤(((k:ℝ)+1)*(2*R))^(k+1) by positivity) G
    change (((k:ℝ)+1)*(2*R))^(k+1) ≤ (((k:ℝ)+1)*(2*R))^(k+1)*(B*Z) at alt
    rw [←mul_assoc (a:=(((k:ℝ)+1)*(2*R))^(k+1))] at alt
    exact q.trans (alt.trans (mul_le_mul_of_nonneg_right (show U≤C by dsimp [C]; linarith [le_max_right L U]) zp))
end SmoothMultiset

namespace SmoothMultiset
open Real Set Finset MeasureTheory
open scoped ENNReal

def uniformBias (a b : ℝ) := (ENNReal.ofReal (b-a))⁻¹ • (volume : Measure ℝ).restrict (Ioc a b)

theorem bias_probability {a b : ℝ} (lt : a<b) : IsProbabilityMeasure (uniformBias a b) := by
  constructor
  rw [uniformBias,Measure.smul_apply,Measure.restrict_apply_univ,Real.volume_Ioc,smul_eq_mul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr lt)).ne' ENNReal.ofReal_ne_top]

theorem bias_integral {a b : ℝ} (lt : a<b) (f : ℝ→ℝ) :
    (∫ t,f t ∂uniformBias a b)=(b-a)⁻¹*∫ t in a..b,f t := by
  rw [uniformBias,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal (sub_nonneg.mpr lt.le),
    smul_eq_mul,intervalIntegral.integral_of_le lt.le]

theorem progression_integral (f : ℝ→ℝ) (hf : Continuous f) (a h : ℝ) (n : ℕ) :
    (∫ u in a..a+h,∑ l : Fin n,f (u+(l.val:ℝ)*h))=∫ t in a..a+(n:ℝ)*h,f t := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [Fin.sum_univ_castSucc]
    change (∫ u in a..a+h,(∑ l : Fin n,f (u+(l.val:ℝ)*h))+f (u+(n:ℝ)*h))=_
    have A : Continuous (fun u => ∑ l : Fin n,f (u+(l.val:ℝ)*h)) := by fun_prop
    have B : Continuous (fun u => f (u+(n:ℝ)*h)) := by fun_prop
    rw [intervalIntegral.integral_add (A.intervalIntegrable _ _) (B.intervalIntegrable _ _),ih,
      intervalIntegral.integral_comp_add_right]
    rw [show a+h+(n:ℝ)*h=a+((n+1:ℕ):ℝ)*h by push_cast; ring]
    exact intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)

@[fun_prop] theorem gaussian_continuous : Continuous (fun z : ℝ×ℝ => gaussian z.1 z.2) := by unfold gaussian; fun_prop

@[fun_prop] theorem gaussianSum_continuous {n : ℕ} (x : Fin n→ℝ) : Continuous (gaussianSum x) := by
  unfold gaussianSum gaussian; fun_prop

/-- Averaging all starting positions of the evenly spaced bias grid recovers the uniform bias
law on the whole interval. -/
theorem bias_averaging (N : ℕ) (f : ℝ→ℝ) (hf : Continuous f) {a b : ℝ} (ab : a<b)
    (D C : ℝ) (pointwise : ∀ u∈Icc a (a+(b-a)/(N+1)),
      D≤C*∑ l : Fin (N+1),f (u+(l.val:ℝ)*((b-a)/(N+1)))) : D ≤
      ((N:ℝ)+1)*C*(∫ t,f t ∂uniformBias a b) := by
  let h := (b-a)/((N:ℝ)+1)
  have hp : 0<h := div_pos (sub_pos.mpr ab) (by positivity)
  have full : a+((N+1:ℕ):ℝ)*h=b := by dsimp [h]; push_cast; field_simp; ring
  have cf : Continuous (fun u => C*∑ l : Fin (N+1),f (u+(l.val:ℝ)*h)) := by fun_prop
  have result := intervalIntegral.integral_mono_on (μ:=volume) (show a≤a+h by linarith)
    (continuous_const.intervalIntegrable _ _) (cf.intervalIntegrable _ _)
    (show ∀u∈Icc a (a+h),D≤C*∑ l : Fin (N+1),f (u+(l.val:ℝ)*h) from pointwise)
  rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
    progression_integral f hf,full] at result
  rw [bias_integral ab]
  apply le_of_mul_le_mul_left (a:=h) _ hp
  calc
    h*D≤C*∫ t in a..b,f t := by linarith
    _ = _ := by dsimp [h]; field_simp [sub_ne_zero.mpr ab.ne']
end SmoothMultiset

namespace SmoothMultiset
open Real Set Finset MeasureTheory Metric
open scoped ENNReal InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def featureDifference {m n : ℕ} (x : Fin m→E) (y : Fin n→E) (v : Directions E × ℝ) :=
  gaussianSum (fun i => project v.1 (x i)) v.2-gaussianSum (fun i => project v.1 (y i)) v.2

@[fun_prop] theorem feature_continuous {m n : ℕ} (x : Fin m→E) (y : Fin n→E) : Continuous (featureDifference x y) := by
  unfold featureDifference gaussianSum project gaussian
  fun_prop

theorem feature_bounded {m n : ℕ} (x : Fin m→E) (y : Fin n→E) (v : Directions E × ℝ) :
    |featureDifference x y v| ≤ (m:ℝ)+n := by
  have b {s : ℕ} (z : Fin s→E) : |gaussianSum (fun i => project v.1 (z i)) v.2|≤s := by
    unfold gaussianSum
    calc
      _ ≤ ∑ i,|gaussian (project v.1 (z i)) v.2| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin s,(1:ℝ) := sum_le_sum fun i _ => by
        unfold gaussian; rw [abs_of_pos (exp_pos _)]; exact exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
      _ = _ := by simp
  exact (abs_sub _ _).trans (add_le_add (b x) (b y))

/-- A positive-mass event of directions with an L¹ bias lower bound gives all p≥1
joint lower bounds, measured in the ordinary Lᵖ norm under the product probability law. -/
theorem product_lower {U B : Type*} [MeasurableSpace U] [MeasurableSpace B]
    (ν : Measure U) (μ : Measure B) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {F : U×B→ℝ} (int : Integrable F (ν.prod μ)) {S : Set U} (hs : MeasurableSet S)
    {w L γ : ℝ} (wn : 0≤w) (lp : 0<L) (mass : γ≤ν.real S)
    (response : ∀v∈S,w≤L*∫ b,|F (v,b)| ∂μ) {p : ℝ≥0∞} (hp : 1≤p) :
    ENNReal.ofReal ((γ/L)*w)≤eLpNorm F p (ν.prod μ) := by
  let g := fun v => ∫ b,|F (v,b)| ∂μ
  have gInt : Integrable g ν := int.abs.integral_prod_left
  have lower := setIntegral_mono_on (integrable_const (w/L)).integrableOn gInt.integrableOn hs
    (fun v hv => (div_le_iff₀ lp).mpr (by rw [mul_comm]; exact response v hv))
  rw [setIntegral_const,smul_eq_mul] at lower
  have gm : ∫ v in S,g v ∂ν≤∫ v,g v ∂ν := setIntegral_le_integral gInt
    (ae_of_all _ fun _ => integral_nonneg fun _ => abs_nonneg _)
  have total : (γ/L)*w ≤ ∫ z, |F z| ∂ν.prod μ := by
    rw [integral_prod _ int.abs]
    calc
      _ = γ*(w/L) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right mass (div_nonneg wn lp.le)).trans (lower.trans gm)
  have one : ENNReal.ofReal (∫ z,|F z| ∂ν.prod μ)=eLpNorm F 1 (ν.prod μ) := by
    rw [eLpNorm_one_eq_lintegral_enorm int.aestronglyMeasurable]
    exact ofReal_integral_norm_eq_lintegral_enorm int
  exact ((ENNReal.ofReal_le_ofReal total).trans_eq one).trans
    (eLpNorm_le_eLpNorm_of_exponent_le hp)

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

/-- The sharp manuscript exponent for Gaussian random neural moments, for every input dimension,
cardinality from zero to N, bounded blank padding, every nondegenerate bias interval, and p≥1. -/
theorem gaussian_random (k : ℕ) {R a b : ℝ} (R0 : 0≤R) (ab : a<b) (ν : Measure (Directions E))
    [IsProbabilityMeasure ν] [ν.IsOpenPosMeasure] : ∃ c₀ : ℝ,0<c₀ ∧
    ∀m n : ℕ,m≤k+1 → n≤k+1 → ∀x : Fin m→E,∀y : Fin n→E,∀z : E,
    (∀i,‖x i‖≤R) → (∀i,‖y i‖≤R) → ‖z‖≤R → ∀ p : ℝ≥0∞,1≤p →
      ENNReal.ofReal (c₀*(matchingCost (n:=k+1) (padded x z) (padded y z))^(k+1)) ≤
        eLpNorm (featureDifference x y) p (ν.prod (uniformBias a b)) := by
  classical
  letI := bias_probability ab
  let K := 2*k+1
  let h := (b-a)/((K:ℝ)+1)
  have hpos : 0<h := div_pos (sub_pos.mpr ab) (by positivity)
  obtain ⟨c,cp,η,ep,_,evt⟩ := real_projection_bank k ν
  obtain ⟨C,Cp,point⟩ := directional_gaussian (E:=E) k R0 hpos cp a (a+h)
  let L := ((K:ℝ)+1)*C
  have lp : 0<L := by dsimp [L]; positivity
  let γ := (min η 1).toReal
  have γp : 0<γ := ENNReal.toReal_pos (lt_min ep zero_lt_one).ne' ((min_le_right η 1).trans_lt ENNReal.one_lt_top).ne
  refine ⟨γ/L,div_pos γp lp,fun m n mK nK x y z bx by' bz p pp => ?_⟩
  let X := padded (n:=k+1) x z
  let Y := padded (n:=k+1) y z
  let S := {v : Directions E | ∀i j,c*dist (X i) (Y j) ≤ |project v (X i)-project v (Y j)|}
  have sh : MeasurableSet S := by
    simp only [S,Set.setOf_forall]; apply MeasurableSet.iInter; intro i; apply MeasurableSet.iInter; intro j
    apply measurableSet_le measurable_const; unfold project; fun_prop
  have mass : γ≤ν.real S := ENNReal.toReal_mono (measure_ne_top _ _) ((min_le_left η 1).trans (evt X Y).1)
  let f := featureDifference x y
  have int : Integrable f (ν.prod (uniformBias a b)) :=
    Integrable.of_bound (feature_continuous x y).aestronglyMeasurable ((m:ℝ)+n) (ae_of_all _ (feature_bounded x y))
  apply product_lower ν (uniformBias a b) int sh (pow_nonneg (matching_nonneg X Y) _) lp mass _ pp
  intro v hv
  have cont : Continuous (fun t => |f (v,t)|) := ((feature_continuous x y).comp (continuous_const.prodMk continuous_id)).abs
  apply bias_averaging K _ cont ab _ C
  intro u hu
  exact point u hu m n mK nK x y z bx by' bz v hv
end SmoothMultiset

namespace SmoothMultiset
open Set Finset MeasureTheory Metric
open scoped ENNReal InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

/-- The probability distribution obtained by normalizing angular Haar measure. -/
def uniformDirections (μ : Measure E) : Measure (Directions E) :=
  (μ.toSphere Set.univ)⁻¹ • μ.toSphere

theorem directions_probability (μ : Measure E) [μ.IsAddHaarMeasure] : IsProbabilityMeasure (uniformDirections μ) := by
  constructor
  rw [uniformDirections,Measure.smul_apply,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (mt Measure.measure_univ_eq_zero.mp μ.toSphere_ne_zero) (measure_ne_top _ _)

theorem directions_full_support (μ : Measure E) [μ.IsAddHaarMeasure] : (uniformDirections μ).IsOpenPosMeasure := by
  constructor
  intro U op nonempty
  rw [uniformDirections,Measure.smul_apply,smul_eq_mul]
  exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) (op.measure_ne_zero _ nonempty)

/-- The joint spherical-uniform and interval-uniform distribution of Gaussian neuron parameters. -/
theorem gaussian_uniform (k : ℕ) {R a b : ℝ} (R0 : 0≤R) (ab : a<b) (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ c₀ : ℝ,0<c₀ ∧ ∀m n : ℕ,m≤k+1 → n≤k+1 → ∀x : Fin m→E,∀y : Fin n→E,∀z : E,
    (∀i,‖x i‖≤R) → (∀i,‖y i‖≤R) → ‖z‖≤R → ∀ p : ℝ≥0∞,1≤p →
      ENNReal.ofReal (c₀*(matchingCost (n:=k+1) (padded x z) (padded y z))^(k+1)) ≤
        eLpNorm (featureDifference x y) p ((uniformDirections μ).prod (uniformBias a b)) := by
  letI := directions_probability μ
  letI := directions_full_support μ
  exact gaussian_random k R0 ab _

/-- A single deterministic finite bank of directions and biases works simultaneously on every
multiset of at most k+1 elements in the radius R ball, with precisely exponent k+1. -/
theorem gaussian_finite (k : ℕ) {R a b : ℝ} (R0 : 0≤R) (ab : a<b) :
    ∃ c₀ : ℝ,0<c₀ ∧ ∃ dirs : Finset (Directions E),∃ biases : Finset ℝ,
    (∀t∈biases,t∈Icc a b) ∧ ∀m n : ℕ,m≤k+1 → n≤k+1 → ∀x : Fin m→E,∀y : Fin n→E,∀z : E,
    (∀i,‖x i‖≤R) → (∀i,‖y i‖≤R) → ‖z‖≤R → ∃v∈dirs,∃t∈biases,
      c₀*(matchingCost (n:=k+1) (padded x z) (padded y z))^(k+1) ≤ |featureDifference x y (v,t)| := by
  classical
  let K := 2*k+1
  let M := (K:ℝ)+1
  have mp : 0<M := by dsimp [M]; positivity
  let h := (b-a)/M
  have hp : 0<h := div_pos (sub_pos.mpr ab) mp
  let t := fun l : Fin (K+1) => a+(l.val:ℝ)*h
  let biases := Finset.univ.image t
  obtain ⟨c,cp,_,_,dirs,evt⟩ := real_projection_bank k ((Measure.addHaar : Measure E).toSphere)
  obtain ⟨C,Cp,point⟩ := directional_gaussian (E:=E) k R0 hp cp a a
  have cm := mul_pos Cp mp
  refine ⟨(C*M)⁻¹, inv_pos.mpr cm, dirs, biases, ?_, fun m n mk nk x y z bx by' bz => ?_⟩
  · intro v hv
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hv
    have lM : (l.val:ℝ) ≤ M := by dsimp [M]; exact_mod_cast l.isLt.le
    have prod : M*h=b-a := by dsimp [h]; field_simp
    exact ⟨le_add_of_nonneg_right (mul_nonneg (by positivity) hp.le),
      by dsimp [t]; linarith [mul_le_mul_of_nonneg_right lM hp.le]⟩
  · obtain ⟨v,vd,vg⟩ := (evt (padded (n:=k+1) x z) (padded (n:=k+1) y z)).2
    have H := point a ⟨le_rfl,le_rfl⟩ m n mk nk x y z bx by' bz v vg
    obtain ⟨i,maxim⟩ := Finite.exists_max fun l : Fin (K+1) => |featureDifference x y (v,t l)|
    refine ⟨v,vd,t i,Finset.mem_image.mpr ⟨i,mem_univ _,rfl⟩,?_⟩
    have bound : responseSum K (fun j => project v (x j)) (fun j => project v (y j)) a h ≤ M*|featureDifference x y (v,t i)| := by
      calc
        _ ≤ ∑ _l : Fin (K+1), |featureDifference x y (v,t i)| := sum_le_sum fun l _ => maxim l
        _ = _ := by simp [M]
    have res := H.trans (mul_le_mul_of_nonneg_left bound Cp.le)
    rw [←mul_assoc] at res
    exact (inv_mul_le_iff₀ cm).mpr res
end SmoothMultiset
