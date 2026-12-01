module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.TotallyBounded
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section
noncomputable section
namespace BanachMagnitude
open Real Filter Topology Finset
open scoped RealInnerProductSpace

variable {I : Type*} [Fintype I] [DecidableEq I]
def energy {X : Type*} [PseudoMetricSpace X] (t : ℝ) (p : I→X) (a : I→ℝ) :=
  ∑ i,∑ j,a i*a j*exp (-(t*dist (p i) (p j)))

def radial (t : ℝ) (s a : I→ℝ) := ∑ i,∑ j,a i*a j*exp (-(t*sqrt (s i+s j)))
def correction (t : ℝ) (s a : I→ℝ) := ∑ i,(a i)^2*(1-exp (-(t*sqrt (2*s i))))
def euclid {m : ℕ} (s : I→ℝ) (i : I×Fin m) : EuclideanSpace ℝ (I×Fin m) :=
  EuclideanSpace.single i (sqrt (s i.1))

theorem euclid_norm {m : ℕ} (s : I→ℝ) (i : I×Fin m) : ‖euclid s i‖=sqrt (s i.1) := by
  classical
  simp [euclid,EuclideanSpace.single,PiLp.norm_single,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]

theorem euclid_dist {m : ℕ} {s : I→ℝ} (hs : ∀ i,0≤s i) {i j : I×Fin m} (ne : i≠j) :
    dist (euclid s i) (euclid s j) = sqrt (s i.1+s j.1) := by
  classical
  have h : inner ℝ (euclid s i) (euclid s j)=0 := by
    simp [euclid,EuclideanSpace.inner_single_left,EuclideanSpace.single,PiLp.single_apply,ne,Ne.symm ne]
  have H := norm_sub_sq_real (euclid s i) (euclid s j)
  rw [h,euclid_norm,euclid_norm,Real.sq_sqrt (hs _),Real.sq_sqrt (hs _)] at H
  rw [dist_eq_norm]
  apply Eq.symm
  apply (Real.sqrt_eq_iff_eq_sq (add_nonneg (hs _) (hs _)) (norm_nonneg _)).mpr
  linarith only [H]

theorem replicated_energy {m : ℕ} (hm : 0<m) {s : I→ℝ} (hs : ∀ i,0≤s i) (a : I→ℝ) (t : ℝ) :
    energy t (euclid (m:=m) s) (fun i => a i.1/(m:ℝ)) =
      radial t s a + correction t s a/(m:ℝ) := by
  classical
  let k (i j : I) := exp (-(t*sqrt (s i+s j)))
  have K (i j : I×Fin m) : exp (-(t*dist (euclid s i) (euclid s j))) =
      k i.1 j.1 + if i=j then (1-k i.1 i.1) else 0 := by
    by_cases h : i=j
    · subst j; simp
    · simp [euclid_dist hs h,h,k]
  unfold energy
  simp_rw [K,mul_add,mul_ite,mul_zero,Finset.sum_add_distrib]
  congr 1
  · rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.mul_sum]
    unfold radial
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    dsimp [k]; field_simp [show (m:ℝ)≠0 by exact_mod_cast hm.ne']
  · simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold correction; rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro i _
    dsimp [k]; rw [←two_mul]; field_simp [show (m:ℝ)≠0 by exact_mod_cast hm.ne']

theorem replicated_limit {s : I→ℝ} (hs : ∀ i,0≤s i) (a : I→ℝ) (t : ℝ) :
    Tendsto (fun n : ℕ => energy t (euclid (m:=n+1) s) (fun i => a i.1/(n+1:ℕ))) atTop (𝓝 (radial t s a)) := by
  simp_rw [replicated_energy (Nat.succ_pos _) hs]
  have H := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (correction t s a)
  simpa [Nat.cast_add,Nat.cast_one,div_eq_mul_inv] using H.const_add (radial t s a)

theorem euclidean_witness {s : I→ℝ} (hs : ∀ i,0≤s i) {a : I→ℝ} (hmass : (∑ i,a i)=1)
    {t r eta : ℝ} (hr : ∀ i,sqrt (s i)≤r) (hsmall : radial t s a<eta) :
    ∃ m : ℕ, 0<m ∧ (∀ i : I×Fin m, ‖euclid s i‖≤r) ∧
      (∑ i : I×Fin m, a i.1/(m:ℝ))=1 ∧ energy t (euclid (m:=m) s) (fun i => a i.1/(m:ℝ))<eta := by
  obtain ⟨n,hn⟩ := ((replicated_limit hs a t).eventually (eventually_lt_nhds hsmall)).exists
  refine ⟨n+1,Nat.succ_pos _,fun i => (euclid_norm _ _).trans_le (hr i.1),?_,hn⟩
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  convert hmass using 1
  apply Finset.sum_congr rfl; intro i _; field_simp

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
def ratios (S : Set X) (t : ℝ) : Set ℝ := {r | ∃ (m : ℕ) (p : Fin m→X) (a : Fin m→ℝ),
    (∀ i,p i∈S) ∧ (∑ i,a i)=1 ∧ 0<energy t p a ∧ r=(energy t p a)⁻¹}
def step (n : ℕ) : ℝ := 1/((n:ℝ)+1)
theorem step_pos (n : ℕ) : 0<step n := by unfold step; positivity
theorem step_zero : Tendsto step atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

structure Witnesses (X : Type*) [NormedAddCommGroup X] where
  dim (n : ℕ) : ℕ
  points (n : ℕ) : Fin (dim n)→X
  weights (n : ℕ) : Fin (dim n)→ℝ
  unit_mass (n : ℕ) : ∑ i,weights n i=1
  small_radius (n : ℕ) (i : Fin (dim n)) : ‖points n i‖≤step n
  positive_energy (n : ℕ) : 0<energy (step n) (points n) (weights n)
  small_energy (n : ℕ) : energy (step n) (points n) (weights n)<step n

def carrier (W : Witnesses X) : Set X :=
  insert 0 (Set.range fun i : (n : ℕ) × Fin (W.dim n) => W.points i.1 i.2)
def housing (W : Witnesses X) := closure (convexHull ℝ (carrier W))
theorem housing_convex (W : Witnesses X) : Convex ℝ (housing W) := (convex_convexHull ℝ _).closure
theorem carrier_in (W : Witnesses X) : carrier W⊆housing W := (subset_convexHull ℝ _).trans subset_closure

theorem housing_compact [CompleteSpace X] (W : Witnesses X) : IsCompact (housing W) := by
  have levels : Tendsto (fun i : (n : ℕ) × Fin (W.dim n) => i.1) cofinite atTop := by
    apply tendsto_atTop.mpr
    intro n; rw [Filter.eventually_cofinite]
    apply ((Finset.range n).sigma (fun k => (Finset.univ : Finset (Fin (W.dim k))))).finite_toSet.subset
    intro i hi; simpa using (lt_of_not_ge hi)
  have Z : Tendsto (fun i : (n : ℕ) × Fin (W.dim n) => W.points i.1 i.2) cofinite (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun i => W.small_radius i.1 i.2) (step_zero.comp levels)
  exact Z.isCompact_insert_range_of_cofinite.totallyBounded.convexHull.closure.isCompact_of_isComplete isClosed_closure.isComplete

theorem housing_unbounded (W : Witnesses X) {t : ℝ} (ht : 0<t) : ¬BddAbove (ratios (housing W) t) := by
  rintro ⟨B,hB⟩
  obtain ⟨n,hn,hn'⟩ := ((step_zero.eventually (eventually_lt_nhds ht)).and
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop B))).exists
  let q := step n/t
  have hq : 0≤q := div_nonneg (step_pos _).le ht.le
  have hq' : q≤1 := (div_le_one ht).mpr hn.le
  let p i := q • W.points n i
  have mem (i : Fin (W.dim n)) : p i∈housing W :=
    ((housing_convex W).starConvex (carrier_in W (Or.inl rfl))).smul_mem
      (carrier_in W (Or.inr ⟨⟨n,i⟩,rfl⟩)) hq hq'
  have E : energy t p (W.weights n)=energy (step n) (W.points n) (W.weights n) := by
    unfold energy
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    simp only [p,dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hq]
    unfold q; congr 2; field_simp
  have H := hB (show (energy t p (W.weights n))⁻¹∈ratios (housing W) t from
    ⟨_,p,W.weights n,mem,W.unit_mass n,E ▸ W.positive_energy n,rfl⟩)
  rw [E] at H
  have I := one_div_lt_one_div_of_lt (W.positive_energy n) (W.small_energy n)
  rw [step,one_div_one_div] at I
  rw [←one_div,step] at H
  linarith

theorem compact_obstruction [CompleteSpace X] (W : Witnesses X) :
    ∃ K : Set X, 0∈K ∧ IsCompact K ∧ Convex ℝ K ∧ ∀ t>0, ¬BddAbove (ratios K t) :=
  ⟨housing W,carrier_in W (Or.inl rfl),housing_compact W,housing_convex W,fun _ ht => housing_unbounded W ht⟩

end BanachMagnitude

namespace BanachMagnitude
open Real Finset Filter Topology
open scoped ENNReal

abbrev SequenceSpace := lp (fun _ : ℕ => ℝ) 1
def leaf (k : ℕ) : SequenceSpace := lp.single 1 k (step k)
def starSet : Set SequenceSpace := closure (convexHull ℝ (insert 0 (Set.range leaf)))
def sites (n : ℕ) : Fin (n+1)→SequenceSpace := Fin.cases 0 (fun j => leaf j)
def height (t : ℝ) (n : ℕ) : Fin (n+1)→ℝ := Fin.cases 1 (fun j => exp (-(t*step j)))
def leaves (t : ℝ) (k : ℕ) := (1+exp (-(t*step k)))⁻¹
def weights (t : ℝ) (n : ℕ) : Fin (n+1)→ℝ :=
  Fin.cases (1-∑ j : Fin n,leaves t j*exp (-(t*step j))) (fun j => leaves t j)
def mass (t : ℝ) (n : ℕ) := ∑ i, weights t n i

theorem leaf_norm (n : ℕ) : ‖leaf n‖=step n := by
  rw [leaf,lp.norm_single (by simp),Real.norm_eq_abs,abs_of_pos (step_pos _)]
theorem leaf_dist {i j : ℕ} (h : i≠j) : dist (leaf i) (leaf j)=step i+step j := by
  have T := lp.hasSum_norm (p:=1) (by simp) (leaf i-leaf j)
  have eq (k : ℕ) : |leaf i k-leaf j k| = (if k=i then step i else 0)+(if k=j then step j else 0) := by
    by_cases a : k=i
    · subst k; simp [leaf,Pi.single,Function.update,h,abs_of_pos (step_pos _)]
    · by_cases b : k=j
      · subst k; simp [leaf,Pi.single,Function.update,a,abs_of_pos (step_pos _)]
      · simp [leaf,Pi.single,Function.update,a,b]
  simp [lp.coeFn_sub,Real.norm_eq_abs,eq] at T
  rw [dist_eq_norm]
  exact T.unique ((hasSum_ite_eq i (step i)).add (hasSum_ite_eq j (step j)))

theorem star_kernel (t : ℝ) (n : ℕ) (i j : Fin (n+1)) :
    exp (-(t*dist (sites n i) (sites n j))) = height t n i*height t n j+
      if i=j then 1-height t n i^2 else 0 := by
  by_cases eq : i=j
  · subst j; simp; ring
  · rw [if_neg eq,add_zero]
    cases i using Fin.cases with
    | zero => cases j using Fin.cases with
      | zero => exact (eq rfl).elim
      | succ j => simp [sites,height,leaf_norm]
    | succ i => cases j using Fin.cases with
      | zero => simp [sites,height,leaf_norm]
      | succ j =>
        have neq : (i:ℕ)≠(j:ℕ) := fun h => eq (congrArg Fin.succ (Fin.ext h))
        simp [sites,height,leaf_dist neq,←Real.exp_add,mul_add,neg_add,add_comm]

theorem rows (t : ℝ) (n : ℕ) (i : Fin (n+1)) :
    ∑ j, weights t n j*exp (-(t*dist (sites n i) (sites n j)))=1 := by
  have sumq : (∑ j, weights t n j*height t n j)=1 := by
    rw [Fin.sum_univ_succ]; simp [weights,height]
  simp_rw [star_kernel,mul_add,mul_ite,mul_zero,Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp_rw [show ∀ j, weights t n j*(height t n i*height t n j)=height t n i*(weights t n j*height t n j) from fun j => by ring]
  rw [←Finset.mul_sum,sumq,mul_one]
  cases i using Fin.cases with
  | zero => simp [height]
  | succ i =>
    simp only [height,weights,Fin.cases_succ,leaves]
    field_simp [show 1+exp (-(t*step i))≠0 by positivity]; ring

theorem mass_formula (t : ℝ) (n : ℕ) :
    mass t n=1+∑ j : Fin n, (1-exp (-(t*step j)))/(1+exp (-(t*step j))) := by
  rw [mass,Fin.sum_univ_succ]
  simp only [weights,Fin.cases_zero,Fin.cases_succ]
  rw [show ∀ a b : ℝ,1-a+b=1+(b-a) from fun _ _ => by ring,←Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  unfold leaves; ring

theorem mass_pos {t : ℝ} (ht : 0≤t) (n : ℕ) : 0<mass t n := by
  rw [mass_formula]
  have z (j : Fin n) : 0≤(1-exp (-(t*step j)))/(1+exp (-(t*step j))) := by
    apply div_nonneg _ (by positivity)
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht (step_pos _).le)))
  linarith [Finset.sum_nonneg (s:=univ) (fun j _ => z j)]

theorem star_quotient {t : ℝ} (ht : 0≤t) (n : ℕ) : mass t n∈ratios starSet t := by
  let M := mass t n
  have pos : 0<M := mass_pos ht n
  let a (i : Fin (n+1)) := weights t n i/M
  have C : (∑ i,a i)=1 := by
    unfold a; rw [←Finset.sum_div]; exact div_self pos.ne'
  have E : energy t (sites n) a=1/M := by
    unfold energy
    have term (i j : Fin (n+1)) : a i*a j*exp (-(t*dist (sites n i) (sites n j)))=
        a i/M*(weights t n j*exp (-(t*dist (sites n i) (sites n j)))) := by unfold a; ring
    simp_rw [term,←Finset.mul_sum,rows,mul_one]
    rw [←Finset.sum_div,C]
  refine ⟨n+1,sites n,a,?_,C,E ▸ one_div_pos.mpr pos,by simp [E,M]⟩
  intro i
  apply ((subset_convexHull ℝ _).trans subset_closure : insert 0 (Set.range leaf)⊆starSet)
  cases i using Fin.cases with
  | zero => exact Or.inl rfl
  | succ i => exact Or.inr ⟨_,rfl⟩

theorem mass_lower {t : ℝ} (ht : 0<t) (n : ℕ) :
    1+(t/(2*(1+t)))*(∑ j∈Finset.range n,step j) ≤ mass t n := by
  rw [mass_formula,Fin.sum_univ_eq_sum_range (fun j => (1-exp (-(t*step j)))/(1+exp (-(t*step j)))) n,Finset.mul_sum]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro j _
  let x := t*step j
  have sx : 0≤x := mul_nonneg ht.le (step_pos _).le
  have xle : x≤t := by
    have h : step j≤1 := by unfold step; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α:=ℝ) j]
    nlinarith [mul_le_mul_of_nonneg_left h ht.le]
  have H := Real.add_one_le_exp x
  have e := Real.one_le_exp sx
  have A : 0≤exp x := (Real.exp_pos _).le
  rw [show -(t*step j) = -x from rfl, Real.exp_neg]
  have rwQ : (1-(exp x)⁻¹)/(1+(exp x)⁻¹)=(exp x-1)/(exp x+1) := by
    field_simp [ne_of_gt (Real.exp_pos x), show 0<exp x+1 by positivity] <;> ring
  rw [rwQ]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  change x*(exp x+1) ≤ _
  nlinarith [mul_nonneg (sub_nonneg.mpr xle) (sub_nonneg.mpr e),mul_nonneg sx (sub_nonneg.mpr e)]

theorem l1_counterexample : IsCompact starSet ∧ Convex ℝ starSet ∧ 0∈starSet ∧ ∀ t>0, ¬BddAbove (ratios starSet t) := by
  have tend : Tendsto leaf atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [leaf_norm] using step_zero)
  refine ⟨tend.isCompact_insert_range.totallyBounded.convexHull.closure.isCompact_of_isComplete isClosed_closure.isComplete,
    (convex_convexHull ℝ _).closure,subset_closure ((subset_convexHull ℝ _) (Or.inl rfl)),?_⟩
  rintro t ht ⟨B,hB⟩
  have rate : 0<t/(2*(1+t)) := by positivity
  have T : Tendsto (fun n : ℕ => ∑ j∈Finset.range n,step j) atTop atTop := by
    simpa [step] using Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨n,hn⟩ := (T.eventually (eventually_gt_atTop ((B-1)/(t/(2*(1+t)))))).exists
  have H := hB (star_quotient ht.le n)
  have L := mass_lower ht n
  have G := (div_lt_iff₀ rate).mp hn
  linarith

end BanachMagnitude

namespace BanachMagnitude
open Real Set Filter MeasureTheory Topology
def gaussian (x : ℝ) := exp (-x^2)
def rootChange (a x : ℝ) := x-a/x
def inverseChange (a x : ℝ) := a/x

theorem root_image {a : ℝ} (ha : 0<a) : rootChange a '' Ioi 0=univ := by
  apply Set.eq_univ_of_forall
  intro u
  let d := sqrt (u^2+4*a)
  have h : d^2=u^2+4*a := Real.sq_sqrt (by positivity)
  have hpos : 0<d := Real.sqrt_pos.mpr (by positivity)
  have x : 0<(u+d)/2 := by nlinarith
  refine ⟨(u+d)/2,x,?_⟩
  unfold rootChange
  field_simp [x.ne', show u+d≠0 by linarith]
  nlinarith

theorem reciprocal_image {a : ℝ} (ha : 0<a) : inverseChange a '' Ioi 0=Ioi 0 := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩; exact div_pos ha hz
  · intro hx
    exact ⟨a/x,div_pos ha hx,by dsimp [inverseChange]; field_simp⟩

theorem shifted_gaussian {a : ℝ} (ha : 0<a) :
    (∫ x in Ioi (0:ℝ), gaussian x*exp (-((a/x)^2))) = exp (-2*a)*sqrt π/2 := by
  let D := Ioi (0:ℝ)
  let g (x : ℝ) := gaussian (rootChange a x)
  let j (x : ℝ) := a/x^2
  have du (x : ℝ) (hx : x∈D) : HasDerivWithinAt (rootChange a) (1+j x) D x := by
    apply HasDerivAt.hasDerivWithinAt
    have H := (hasDerivAt_id x).sub ((hasDerivAt_const x a).div (hasDerivAt_id x) (ne_of_gt hx))
    convert H using 1 <;> first | rfl | (simp [j]; ring)
  have dv (x : ℝ) (hx : x∈D) : HasDerivWithinAt (inverseChange a) (-(j x)) D x := by
    apply HasDerivAt.hasDerivWithinAt
    have H := (hasDerivAt_const x a).div (hasDerivAt_id x) (ne_of_gt hx)
    convert H using 1 <;> first | rfl | (simp [j]; ring)
  have iu : InjOn (rootChange a) D := by
    apply StrictMonoOn.injOn
    intro x hx y hy lt
    have H := div_lt_div_of_pos_left ha hx lt
    unfold rootChange
    linarith
  have iv : InjOn (inverseChange a) D := by
    intro x hx y hy eq
    change a/x=a/y at eq
    field_simp [ne_of_gt hx,ne_of_gt hy] at eq
    nlinarith [ha.ne']
  have jpos (x : ℝ) : 0≤j x := div_nonneg ha.le (sq_nonneg _)
  have gpos (x : ℝ) : 0≤g x := (exp_pos _).le
  have val (x : ℝ) (hx : x∈D) : g (inverseChange a x)=g x := by
    dsimp [g,gaussian,rootChange,inverseChange]
    have e : a/(a/x)=x := by field_simp [ne_of_gt hx]
    rw [e]
    congr 1; ring
  have addEq (x : ℝ) : |1+j x| • gaussian (rootChange a x) = g x+j x*g x := by
    rw [abs_of_nonneg (by linarith [jpos x]),smul_eq_mul]; dsimp [g]; ring
  have jac := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi du iu gaussian
  rw [root_image ha,setIntegral_univ] at jac
  simp_rw [addEq] at jac
  have norm : (∫ x:ℝ,gaussian x)=sqrt π := by simpa [gaussian] using integral_gaussian (1:ℝ)
  rw [norm] at jac
  have allInt : IntegrableOn (fun x => g x+j x*g x) D := by
    have h := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi du iu (g:=gaussian)
    rw [root_image ha,integrableOn_univ] at h
    simp_rw [addEq] at h
    apply h.mp
    unfold gaussian
    simpa using integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1)
  have ig : IntegrableOn g D := by
    apply allInt.mono'
    · unfold g rootChange gaussian; fun_prop
    · filter_upwards with x
      rw [Real.norm_eq_abs,abs_of_nonneg (gpos x)]
      linarith [mul_nonneg (jpos x) (gpos x)]
  have ij : IntegrableOn (fun x => j x*g x) D := by
    apply allInt.mono'
    · unfold j g rootChange gaussian; fun_prop
    · filter_upwards with x
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (jpos x) (gpos x))]
      linarith [gpos x]
  have swap := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi dv iv g
  rw [reciprocal_image ha] at swap
  have right : (∫ x in D,|-(j x)| • g (inverseChange a x)) = ∫ x in D,j x*g x := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    change |-(j x)| • g (inverseChange a x) = j x*g x
    rw [val x hx,abs_neg,abs_of_nonneg (jpos x),smul_eq_mul]
  rw [right] at swap
  rw [integral_add ig ij,←swap] at jac
  have term (x : ℝ) (hx : x∈D) : gaussian x*exp (-((a/x)^2))= exp (-2*a)*g x := by
    dsimp [gaussian,g,rootChange]
    rw [←Real.exp_add,←Real.exp_add]
    congr 1
    field_simp [ne_of_gt hx]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi term,integral_const_mul]
  linarith only [congrArg (fun r : ℝ => exp (-2*a)*r) jac]

def rate (t x : ℝ) := (t/(2*x))^2

theorem levy_laplace {t s : ℝ} (ht : 0<t) (hs : 0≤s) :
    (∫ x in Ioi (0:ℝ),gaussian x*exp (-(s*rate t x)))=sqrt π/2*exp (-(t*sqrt s)) := by
  rcases hs.eq_or_lt with e|pos
  · subst s; simp [gaussian,show (∫ x in Ioi (0:ℝ),exp (-x^2))=sqrt π/2 by simpa using integral_gaussian_Ioi (1:ℝ)]
  · let a := t*sqrt s/2
    have H := shifted_gaussian (a:=a) (by dsimp [a]; positivity)
    have E (x : ℝ) : s*rate t x=(a/x)^2 := by
      unfold rate a
      simp only [div_pow,mul_pow,Real.sq_sqrt hs]; ring
    simp_rw [E]
    rw [H]
    dsimp [a]
    ring_nf

end BanachMagnitude

namespace BanachMagnitude
open Real Filter Topology Finset Polynomial
open scoped Polynomial

def oscillating : ℕ→ℝ[X]
  | 0 => X
  | k+1 => C 2 * (oscillating k)^2-1

theorem degree_le (k : ℕ) : (oscillating k).natDegree ≤ 2^k := by
  induction k with
  | zero => simp [oscillating]
  | succ k ih =>
    rw [oscillating,pow_succ]
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · apply (natDegree_C_mul_le _ _).trans
      exact (natDegree_pow_le_of_le 2 ih).trans_eq (Nat.mul_comm _ _)
    · simp

theorem endpoint (k : ℕ) : (oscillating k).eval 1=1 := by
  induction k with
  | zero => simp [oscillating]
  | succ k ih => norm_num [oscillating,ih]

theorem oscillating_bounded {x : ℝ} (hx : |x|≤1) (k : ℕ) : |(oscillating k).eval x|≤1 := by
  induction k with
  | zero => simpa [oscillating] using hx
  | succ k ih =>
    rw [oscillating,eval_sub,eval_mul,eval_C,eval_pow,eval_one,abs_le]
    constructor <;> nlinarith [sq_nonneg ((oscillating k).eval x), show ((oscillating k).eval x)^2≤1 by nlinarith [sq_le_sq.mpr (by simpa using ih : |(oscillating k).eval x|≤|(1:ℝ)|)]]

theorem endpoint_deriv (k : ℕ) : HasDerivAt (oscillating k).eval ((4:ℝ)^k) 1 := by
  induction k with
  | zero =>
    simp only [oscillating,eval_X,pow_zero]
    convert! hasDerivAt_id (1:ℝ) using 1
  | succ k ih =>
    have h := (((ih.pow 2).const_mul 2).sub_const 1)
    convert h using 1
    · funext x; simp [oscillating]
    · rw [endpoint,pow_succ]; ring

theorem powers_tendsto {f : ℝ→ℝ} {v : ℝ} (df : HasDerivAt f v 0) (f0 : f 0=1) :
    Tendsto (fun n : ℕ => f (step n)^(n+1)) atTop (𝓝 (exp v)) := by
  have logD := df.log (show f 0≠0 by rw [f0]; norm_num)
  have slope := logD.tendsto_slope_zero_right
  have stepR : Tendsto step atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨step_zero,.of_forall step_pos⟩
  have lim : Tendsto (fun n : ℕ => ((n:ℝ)+1)*log (f (step n))) atTop (𝓝 v) := by
    simpa [f0,Function.comp_def,step,smul_eq_mul] using slope.comp stepR
  have E := (Real.continuous_exp.tendsto v).comp lim
  have pos := (df.continuousAt.tendsto.comp step_zero).eventually (eventually_gt_nhds (show 0<f 0 by rw [f0]; norm_num))
  apply E.congr'
  filter_upwards [pos] with n hn
  change exp (((n:ℝ)+1)*log (f (step n))) = _
  change 0<f (step n) at hn
  rw [show (n:ℝ)+1=(n+1:ℕ) by simp,Real.exp_nat_mul,Real.exp_log hn]

theorem approx_limit (k : ℕ) (w : ℝ) :
    Tendsto (fun n : ℕ => ((oscillating k).eval (exp (-(w*step n))))^(n+1))
      atTop (𝓝 (exp (-((4:ℝ)^k*w)))) := by
  let f (x : ℝ) := exp (-(w*x))
  have D : HasDerivAt f (-w) 0 := by
    simpa [f] using (((hasDerivAt_id (0:ℝ)).const_mul w).neg.exp)
  have h : HasDerivAt (fun x => (oscillating k).eval (f x)) (-((4:ℝ)^k*w)) 0 := by
    have p : f 0=1 := by simp [f]
    have e := endpoint_deriv k
    rw [←p] at e
    simpa [Function.comp_def] using e.comp 0 D
  exact powers_tendsto h (by simp [f,endpoint])

def denominator (k n : ℕ) := (n+1)*2^k
def polynomialWeight (k n : ℕ) (i : Fin (denominator k n+1)) := ((oscillating k)^(n+1)).coeff i
def radius (b : ℝ) (k n : ℕ) (i : Fin (denominator k n+1)) := b*i/(denominator k n : ℝ)

theorem denominator_pos (k n : ℕ) : 0<denominator k n := by unfold denominator; positivity
theorem radius_bounds {b : ℝ} (hb : 0≤b) (k n : ℕ) (i : Fin (denominator k n+1)) :
    0≤radius b k n i ∧ radius b k n i≤b := by
  have den : 0<(denominator k n:ℝ) := by exact_mod_cast denominator_pos k n
  refine ⟨by unfold radius; positivity,?_⟩
  rw [radius,div_le_iff₀ den]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.lt_succ_iff.mp i.isLt) hb

theorem polynomial_sum (k n : ℕ) (x : ℝ) :
    ∑ i : Fin (denominator k n+1), polynomialWeight k n i*x^(i:ℕ)=((oscillating k).eval x)^(n+1) := by
  rw [←eval_pow,eval_eq_sum_range' (n:=denominator k n+1)
    (Nat.lt_succ_of_le (natDegree_pow_le_of_le (n+1) (degree_le k))) x]
  exact Fin.sum_univ_eq_sum_range (fun i : ℕ => ((oscillating k)^(n+1)).coeff i * x^i) _
theorem polynomial_mass (k n : ℕ) : ∑ i, polynomialWeight k n i=1 := by simpa [endpoint] using polynomial_sum k n 1

theorem laplace_sum (k n : ℕ) (b z : ℝ) :
    ∑ i,polynomialWeight k n i*exp (-(radius b k n i*z))=
      ((oscillating k).eval (exp (-((b*z/(2:ℝ)^k)*step n))))^(n+1) := by
  rw [←polynomial_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Real.exp_nat_mul]
  congr 2
  simp only [radius,denominator,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,step]
  field_simp [show (n:ℝ)+1≠0 by positivity] <;> ring

theorem energy_limit_formula (k : ℕ) (b z : ℝ) :
    Tendsto (fun n => ∑ i,polynomialWeight k n i*exp (-(radius b k n i*z))) atTop (𝓝 (exp (-((2:ℝ)^k*b*z)))) := by
  simp_rw [laplace_sum]
  have e : (4:ℝ)^k*(b*z/2^k)=2^k*b*z := by
    rw [show (4:ℝ)=2^2 by norm_num,←pow_mul,Nat.mul_comm, pow_mul]
    field_simp
  simpa only [e] using approx_limit k (b*z/2^k)

end BanachMagnitude

namespace BanachMagnitude
open Real Filter Finset Topology MeasureTheory Set

def normalizer := sqrt π/2
theorem normalizer_pos : 0<normalizer := by unfold normalizer; positivity
theorem gaussian_integrable : Integrable gaussian := by
  unfold gaussian; simpa using integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1)
theorem envelope {s : ℝ} (hs : 0≤s) (t : ℝ) :
    Integrable (fun x => gaussian x*exp (-(s*rate t x))) := by
  apply gaussian_integrable.mono'
  · unfold gaussian rate; fun_prop
  · filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (show 0≤gaussian x from (exp_pos _).le) (exp_pos _).le)]
    apply mul_le_of_le_one_right (exp_pos _).le
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs (sq_nonneg _)))

theorem radial_integral {I : Type*} [Fintype I] {s : I→ℝ} (hs : ∀ i,0≤s i) (a : I→ℝ) {t : ℝ} (ht : 0<t) :
    (∫ x in Ioi (0:ℝ),gaussian x*(∑ i,a i*exp (-(s i*rate t x)))^2) =
      normalizer * radial t s a := by
  let f (i j : I) (x : ℝ) := (a i*a j)*(gaussian x*exp (-((s i+s j)*rate t x)))
  have fi (i j : I) : IntegrableOn (f i j) (Ioi 0) := (envelope (add_nonneg (hs i) (hs j)) t).integrableOn.const_mul _
  have eq (x : ℝ) : gaussian x*(∑ i,a i*exp (-(s i*rate t x)))^2=∑ i,∑ j,f i j x := by
    simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    unfold f
    rw [add_mul,neg_add,Real.exp_add]
    ring
  simp_rw [eq]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => fi i j))]
  simp_rw [integral_finsetSum _ (fun j _ => fi _ j)]
  simp only [f,integral_const_mul,levy_laplace ht (add_nonneg (hs _) (hs _))]
  simp only [radial,Finset.mul_sum,normalizer]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

theorem radial_convergence {b t : ℝ} (hb : 0≤b) (ht : 0<t) (k : ℕ) :
    Tendsto (fun n => radial t (radius b k n) (polynomialWeight k n)) atTop
      (𝓝 (exp (-(t*sqrt (2*((2:ℝ)^k*b)))))) := by
  let M (k n : ℕ) (x : ℝ) := ∑ i,polynomialWeight k n i*exp (-(radius b k n i*rate t x))
  have h := tendsto_integral_of_dominated_convergence (μ:=volume.restrict (Ioi 0)) (F:=fun n x => gaussian x*(M k n x)^2)
    (f:=fun x => gaussian x*exp (-((2*((2:ℝ)^k*b))*rate t x))) gaussian (fun n => by unfold M gaussian rate; fun_prop) gaussian_integrable.integrableOn
  have absM (n : ℕ) (x : ℝ) : |M k n x|≤1 := by
    unfold M
    rw [laplace_sum,abs_pow]
    apply pow_le_one₀ (abs_nonneg _) (oscillating_bounded _ k)
    rw [abs_of_pos (exp_pos _),Real.exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg (div_nonneg (mul_nonneg hb (sq_nonneg _)) (by positivity)) (step_pos _).le)
  have limM (x : ℝ) := energy_limit_formula k b (rate t x)
  have L := h (fun n => .of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (show 0≤gaussian x from (exp_pos _).le) (sq_nonneg _))]
    apply mul_le_of_le_one_right (exp_pos _).le
    nlinarith [sq_le_sq.mpr (show |M k n x|≤|(1:ℝ)| by simpa using absM n x)]) (.of_forall fun x => by
      convert ((limM x).pow 2).const_mul (gaussian x) using 1
      rw [←Real.exp_nat_mul]; congr 3; push_cast; ring)
  change Tendsto (fun n => ∫ x in Ioi 0, gaussian x*(∑ i,polynomialWeight k n i*exp (-(radius b k n i*rate t x)))^2) _ _ at L
  simp_rw [radial_integral (fun i => (radius_bounds hb _ _ i).1) _ ht] at L
  rw [levy_laplace ht (show 0≤2*((2:ℝ)^k*b) by positivity)] at L
  change Tendsto _ _ (𝓝 (normalizer*exp (-(t*sqrt (2*((2:ℝ)^k*b)))))) at L
  have D := L.div_const normalizer
  simpa only [mul_div_cancel_left₀ _ normalizer_pos.ne'] using D

theorem radial_gap {b t eta : ℝ} (hb : 0<b) (ht : 0<t) (he : 0<eta) :
    ∃ (d : ℕ) (s a : Fin d→ℝ), (∀ i,0≤s i ∧ s i≤b) ∧ (∑ i,a i)=1 ∧ 0<radial t s a ∧ radial t s a<eta := by
  have P : Tendsto (fun k : ℕ => (2:ℝ)^k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have A := ((P.atTop_mul_const hb).const_mul_atTop (by norm_num : (0:ℝ)<2))
  have E := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ((Real.tendsto_sqrt_atTop.comp A).const_mul_atTop ht))
  have close : ∀ᶠ k : ℕ in atTop,exp (-(t*sqrt (2*((2:ℝ)^k*b))))<eta := E.eventually (eventually_lt_nhds he)
  obtain ⟨k,hk⟩ := close.exists
  have R := radial_convergence hb.le ht k
  obtain ⟨n,hpos,hlo⟩ := ((R.eventually (eventually_gt_nhds (exp_pos _))).and
    (R.eventually (eventually_lt_nhds hk))).exists
  exact ⟨_,radius b k n,polynomialWeight k n,radius_bounds hb.le _ _,polynomial_mass _ _,hpos,hlo⟩

end BanachMagnitude

namespace BanachMagnitude
open InnerProductSpace
open Real Finset Filter Topology
open scoped RealInnerProductSpace

structure Block (t r eta : ℝ) where
  d : ℕ
  m : ℕ
  s : Fin d→ℝ
  a : Fin d→ℝ
  squares_nonneg (i : Fin d) : 0≤s i
  radius_bound (i : Fin d) : sqrt (s i)≤r
  mass_one : (∑ i : Fin d×Fin m, a i.1/(m:ℝ))=1
  positive : 0<energy t (euclid (m:=m) s) (fun i => a i.1/(m:ℝ))
  small : energy t (euclid (m:=m) s) (fun i => a i.1/(m:ℝ))<eta

theorem block_exists {t r eta : ℝ} (ht : 0<t) (hr : 0<r) (he : 0<eta) :
    Nonempty (Block t r eta) := by
  obtain ⟨d,s,a,hs,hm,pos,small⟩ := radial_gap (sq_pos_of_pos hr) ht he
  have T := replicated_limit (fun i => (hs i).1) a t
  obtain ⟨n,hpos,hsmall⟩ := ((T.eventually (eventually_gt_nhds pos)).and
    (T.eventually (eventually_lt_nhds small))).exists
  refine ⟨⟨d,n+1,s,a,fun i => (hs i).1,fun i => (Real.sqrt_le_iff.mpr ⟨hr.le,(hs i).2⟩),?_,hpos,hsmall⟩⟩
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  convert hm using 1
  apply Finset.sum_congr rfl; intro i _; field_simp

theorem energy_reindex {I J X : Type*} [Fintype I] [Fintype J] [PseudoMetricSpace X]
    (e : I ≃ J) (t : ℝ) (p : J→X) (a : J→ℝ) :
    energy t (p ∘ e) (a ∘ e)=energy t p a := by
  unfold energy
  simp only [Function.comp_apply]
  calc
    _ = ∑ i : I, ∑ j : J, a (e i)*a j*exp (-(t*dist (p (e i)) (p j))) := by
      apply Finset.sum_congr rfl; intro i _
      exact e.sum_comp (fun j : J => a (e i)*a j*exp (-(t*dist (p (e i)) (p j))))
    _ = _ := e.sum_comp (fun i : J => ∑ j, a i*a j*exp (-(t*dist (p i) (p j))))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem orthogonal_axes (hH : ¬FiniteDimensional ℝ H) : ∃ f : ℕ→H, Orthonormal ℝ f := by
  let b := Module.Basis.ofVectorSpace ℝ H
  haveI : Infinite (Module.Basis.ofVectorSpaceIndex ℝ H) := by
    by_contra! h
    letI : Finite (Module.Basis.ofVectorSpaceIndex ℝ H) := h
    exact hH (Module.Finite.of_basis b)
  let e := Infinite.natEmbedding (Module.Basis.ofVectorSpaceIndex ℝ H)
  exact ⟨gramSchmidtNormed ℝ (b ∘ e),gramSchmidtNormed_orthonormal (b.linearIndependent.comp e e.injective)⟩

def diagPoint {I : Type*} (s : I→ℝ) (f : I→H) (i : I) := sqrt (s i) • f i
theorem diagPoint_norm {I : Type*} (s : I→ℝ) {f : I→H} (hf : Orthonormal ℝ f) (i : I) :
    ‖diagPoint s f i‖=sqrt (s i) := by simp [diagPoint,norm_smul,hf.norm_eq_one,abs_of_nonneg (sqrt_nonneg _),Real.norm_eq_abs]
theorem diagPoint_dist {I : Type*} {s : I→ℝ} (hs : ∀ i,0≤s i) {f : I→H} (hf : Orthonormal ℝ f) {i j : I} (ne : i≠j) :
    dist (diagPoint s f i) (diagPoint s f j)=sqrt (s i+s j) := by
  rw [dist_eq_norm]; symm
  apply (Real.sqrt_eq_iff_eq_sq (add_nonneg (hs _) (hs _)) (norm_nonneg _)).mpr
  rw [norm_sub_sq_real,diagPoint_norm _ hf,diagPoint_norm _ hf,Real.sq_sqrt (hs _),Real.sq_sqrt (hs _)]
  simp [diagPoint,real_inner_smul_left,real_inner_smul_right,hf.inner_eq_zero ne]

def blockData (n : ℕ) : Block (step n) (step n) (step n) :=
  Classical.choice (block_exists (step_pos _) (step_pos _) (step_pos _))
abbrev Index (n : ℕ) := Fin (blockData n).d × Fin (blockData n).m
def encodeIndex (n : ℕ) : Index n ↪ ℕ :=
  ⟨fun i => Encodable.encode (⟨n,i⟩ : (k : ℕ) × Index k),by intro i j h; simpa using Encodable.encode_injective h⟩
def unitAxes (f : ℕ→H) (n : ℕ) : Index n→H := f ∘ encodeIndex n
def hPoints (f : ℕ→H) (n : ℕ) := diagPoint (fun i : Index n => (blockData n).s i.1) (unitAxes f n)
def hWeights (n : ℕ) (i : Index n) := (blockData n).a i.1/((blockData n).m:ℝ)
theorem hEnergy {f : ℕ→H} (hf : Orthonormal ℝ f) (n : ℕ) :
    energy (step n) (hPoints f n) (hWeights n) =
      energy (step n) (euclid (m:=(blockData n).m) (blockData n).s) (hWeights n) := by
  unfold energy
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl; intro j _
  by_cases e : i=j
  · subst j; simp
  · rw [hPoints,unitAxes,diagPoint_dist (fun i => (blockData n).squares_nonneg i.1) (hf.comp _ (encodeIndex n).injective) e,
      euclid_dist (blockData n).squares_nonneg e]

def hilbertWitness {f : ℕ→H} (hf : Orthonormal ℝ f) : Witnesses H where
  dim n := Fintype.card (Index n)
  points n := hPoints f n ∘ (Fintype.equivFin (Index n)).symm
  weights n := hWeights n ∘ (Fintype.equivFin (Index n)).symm
  unit_mass n := ((Fintype.equivFin (Index n)).symm.sum_comp (hWeights n)).trans (blockData n).mass_one
  small_radius n i := by
    unfold Function.comp hPoints unitAxes
    rw [diagPoint_norm _ (hf.comp _ (encodeIndex n).injective)]
    exact (blockData n).radius_bound _
  positive_energy n := by rw [energy_reindex,hEnergy hf]; exact (blockData n).positive
  small_energy n := by rw [energy_reindex,hEnergy hf]; exact (blockData n).small

theorem hilbert_unbounded [CompleteSpace H] (hH : ¬FiniteDimensional ℝ H) :
    ∃ K : Set H, 0∈K ∧ IsCompact K ∧ Convex ℝ K ∧ ∀ t>0, ¬BddAbove (ratios K t) := by
  obtain ⟨f,hf⟩ := orthogonal_axes hH
  exact compact_obstruction (hilbertWitness hf)

end BanachMagnitude

namespace BanachMagnitude
open Real Filter Topology Finset
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Arbitrarily accurate nonexpansive Euclidean sections in each fixed finite dimension. -/
def EuclideanSections (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ d m : ℕ, ∃ f : ℕ→EuclideanSpace ℝ (Fin d×Fin m)→ₗ[ℝ] X,
    (∀ k x, ‖f k x‖≤‖x‖) ∧ ∀ x y,Tendsto (fun k => dist (f k x) (f k y)) atTop (𝓝 (dist x y))

theorem sections_compact_obstruction [CompleteSpace X] (hX : EuclideanSections X) :
    ∃ K : Set X, 0∈K ∧ IsCompact K ∧ Convex ℝ K ∧ ∀ t>0, ¬BddAbove (ratios K t) := by
  choose f contract limit using hX
  let p (n : ℕ) := euclid (m:=(blockData n).m) (blockData n).s
  let a := hWeights
  let q (n k : ℕ) (i : Index n) := f _ _ k (p n i)
  have L (n : ℕ) : Tendsto (fun k => energy (step n) (q n k) (a n)) atTop (𝓝 (energy (step n) (p n) (a n))) := by
    unfold energy
    apply tendsto_finsetSum; intro i _
    apply tendsto_finsetSum; intro j _
    have D := limit _ _ (p n i) (p n j)
    exact (Real.continuous_exp.continuousAt.tendsto.comp ((D.const_mul (step n)).neg)).const_mul _
  have good (n : ℕ) : ∃ k, 0<energy (step n) (q n k) (a n) ∧ energy (step n) (q n k) (a n)<step n :=
    (((L n).eventually (eventually_gt_nhds (blockData n).positive)).and
      ((L n).eventually (eventually_lt_nhds (blockData n).small))).exists
  choose k pos small using good
  let W : Witnesses X := {
    dim n := Fintype.card (Index n)
    points n := q n (k n) ∘ (Fintype.equivFin (Index n)).symm
    weights n := a n ∘ (Fintype.equivFin (Index n)).symm
    unit_mass n := ((Fintype.equivFin (Index n)).symm.sum_comp (a n)).trans (blockData n).mass_one
    small_radius n i := (contract _ _ _ _).trans (by rw [euclid_norm]; exact (blockData n).radius_bound _)
    positive_energy n := by rw [energy_reindex]; exact pos _
    small_energy n := by rw [energy_reindex]; exact small _ }
  exact compact_obstruction W

end BanachMagnitude

namespace BanachMagnitude
open Real Filter Topology Finset Set
open scoped ENNReal Classical
variable {I : Type*}

abbrev HilbertCoordinates (I : Type*) := lp (fun _ : I => ℝ) 2

/-- The ellipsoid cut out by the unit ℓ² bound after division by each semiaxis. -/
def ellipsoid (a : I→ℝ) : Set (HilbertCoordinates I) :=
  {x | ∀ F : Finset I, ∑ i∈F,(x i/a i)^2 ≤ 1}

theorem ellipsoid_image {a : I→ℝ} (ha : ∀ i,0<a i) (x : HilbertCoordinates I) :
    x∈ellipsoid a ↔ ∃ y : HilbertCoordinates I, ‖y‖≤1 ∧ ∀ i, x i=a i*y i := by
  constructor
  · intro hx
    let y : HilbertCoordinates I := ⟨fun i => x i/a i, memℓp_gen' (C:=1) (fun F => by
      simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using hx F)⟩
    refine ⟨y,?_,fun i => ?_⟩
    · apply lp.norm_le_of_forall_sum_le (by norm_num) (by norm_num)
      intro F
      simpa only [y,ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs,one_pow] using hx F
    · dsimp [y]; field_simp [(ha i).ne']
  · rintro ⟨y,hy,eq⟩ F
    have S : HasSum (fun i => (y i)^2) (‖y‖^2) := by
      simpa [Real.norm_eq_abs] using lp.hasSum_norm (p:=2) (by norm_num) y
    have L := S.summable.sum_le_tsum F (fun i _ => sq_nonneg (y i))
    rw [S.tsum_eq] at L
    simp only [eq,mul_div_cancel_left₀ _ (ha _).ne']
    exact L.trans (by nlinarith [norm_nonneg y])

theorem ellipsoid_closed (a : I→ℝ) : IsClosed (ellipsoid a) := by
  have E : ellipsoid a = ⋂ F : Finset I, {x : HilbertCoordinates I | (∑ i∈F,(x i/a i)^2)≤1} := by ext; simp [ellipsoid]
  rw [E]
  apply isClosed_iInter; intro F
  apply isClosed_le _ continuous_const
  apply continuous_finsetSum; intro i _
  exact (((lp.evalCLM ℝ (fun _ : I => ℝ) 2 i).continuous).div_const _).pow 2

theorem ellipsoid_convex {a : I→ℝ} (ha : ∀ i,0<a i) : Convex ℝ (ellipsoid a) := by
  intro x hx y hy u v hu hv huv
  obtain ⟨x',bx,ex⟩ := (ellipsoid_image ha _).mp hx
  obtain ⟨y',by',ey⟩ := (ellipsoid_image ha _).mp hy
  apply (ellipsoid_image ha _).mpr
  refine ⟨u • x'+v • y',?_,fun i => ?_⟩
  · have h := norm_add_le (u • x') (v • y')
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hu,abs_of_nonneg hv] at h
    nlinarith only [h,huv,mul_le_mul_of_nonneg_left bx hu,mul_le_mul_of_nonneg_left by' hv]
  · change u*x i+v*y i=a i*(u*x' i+v*y' i)
    rw [ex,ey]; ring

def approximation (F : Finset I) (u : F→ℝ) : HilbertCoordinates I := ∑ i : F,u i • lp.single 2 i.1 1

theorem approximation_coord (F : Finset I) (u : F→ℝ) (i : I) :
    approximation F u i = if h : i∈F then u ⟨i,h⟩ else 0 := by
  simp only [approximation,lp.coeFn_sum,Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  by_cases h : i∈F
  · rw [dif_pos h, Finset.sum_eq_single (⟨i,h⟩ : F)]
    · simp
    · intro j _ ne
      have e : i≠j.val := fun eq => ne (Subtype.ext eq.symm)
      rw [lp.single_apply_ne (E:=fun _ : I => ℝ) _ _ _ e,mul_zero]
    · simp
  · rw [dif_neg h]
    apply Finset.sum_eq_zero
    intro j _
    have e : i≠j.val := fun eq => h (eq ▸ j.property)
    rw [lp.single_apply_ne (E:=fun _ : I => ℝ) _ _ _ e,mul_zero]

theorem ellipsoid_compact {a : I→ℝ} (ha : ∀ i,0<a i) (ha' : ∀ i,a i≤1)
    (limit : Tendsto a cofinite (𝓝 0)) : IsCompact (ellipsoid a) := by
  apply TotallyBounded.isCompact_of_isComplete _ (ellipsoid_closed a).isComplete
  apply Metric.totallyBounded_iff.mpr
  intro e he
  have half : 0<e/2 := by linarith
  have small := limit.eventually (eventually_lt_nhds half)
  rw [Filter.eventually_cofinite] at small
  let F := small.toFinset
  have tail (i : I) (hi : i∉F) : a i≤e/2 := by
    by_contra! lt
    exact hi (small.mem_toFinset.mpr (not_lt_of_ge lt.le))
  let cube := (Set.univ : Set F).pi (fun _ => Set.Icc (-1:ℝ) 1)
  have cont : Continuous (approximation F) := by unfold approximation; fun_prop
  have compact : IsCompact (approximation F '' cube) := (isCompact_univ_pi (fun _ => isCompact_Icc)).image cont
  obtain ⟨centers,fin,cover⟩ := Metric.totallyBounded_iff.mp compact.totallyBounded (e/2) half
  refine ⟨centers,fin,?_⟩
  intro x hx
  let c (j : F) := x j.val
  have bound (i : I) : |x i/a i|≤1 := by
    have h := hx {i}; simp only [Finset.sum_singleton] at h
    nlinarith [sq_abs (x i/a i),abs_nonneg (x i/a i)]
  have cc : c∈cube := by
    intro j _
    have eq : x j.val=a j.val*(x j.val/a j.val) := by field_simp [(ha _).ne']
    have h := bound j.val
    have z : |x j.val|≤1 := by
      calc
        |x j.val| = a j.val*|x j.val/a j.val| := by conv_lhs => rw [eq,abs_mul,abs_of_pos (ha _)]
        _ ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left h (ha j.val).le,ha' j.val]
    exact abs_le.mp z
  have near : dist x (approximation F c) ≤ e/2 := by
    rw [dist_eq_norm]
    apply lp.norm_le_of_forall_sum_le (by norm_num) half.le
    intro T
    simp only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs,lp.coeFn_sub,Pi.sub_apply]
    calc
      _ ≤ ∑ i∈T,(e/2)^2*(x i/a i)^2 := by
        apply Finset.sum_le_sum; intro i _
        rw [approximation_coord]
        by_cases hi : i∈F
        · simp [hi,c]; positivity
        · simp only [dif_neg hi,sub_zero]
          have eq : (x i)^2 = (a i)^2*(x i/a i)^2 := by field_simp [(ha i).ne']
          rw [eq]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ha i).le (tail i hi) 2) (sq_nonneg _)
      _ ≤ _ := by rw [←Finset.mul_sum]; simpa using mul_le_mul_of_nonneg_left (hx T) (sq_nonneg (e/2))
  obtain ⟨z,hz,hz'⟩ := Set.mem_iUnion₂.mp (cover (show approximation F c∈approximation F '' cube from ⟨c,cc,rfl⟩))
  exact Set.mem_iUnion₂.mpr ⟨z,hz,by
    rw [Metric.mem_ball] at hz' ⊢
    linarith [dist_triangle x (approximation F c) z]⟩

end BanachMagnitude

namespace BanachMagnitude
open Real Filter Topology Finset Set
open scoped ENNReal
abbrev AxisIndex := (n : ℕ) × Index n
def semiaxis (i : AxisIndex) := step i.1
theorem semiaxis_pos (i : AxisIndex) : 0<semiaxis i := step_pos i.1

theorem axes_zero : Tendsto semiaxis cofinite (𝓝 0) := by
  apply step_zero.comp
  apply tendsto_atTop.mpr
  intro n; rw [Filter.eventually_cofinite]
  apply ((Finset.range n).sigma (fun k => (Finset.univ : Finset (Index k)))).finite_toSet.subset
  intro i hi; simpa using (lt_of_not_ge hi)

theorem axis_ellipsoid_compact : IsCompact (ellipsoid semiaxis) := by
  apply ellipsoid_compact (a:=semiaxis) semiaxis_pos _ axes_zero
  intro i
  unfold semiaxis step
  rw [div_le_one (by positivity)]
  linarith [Nat.cast_nonneg (α:=ℝ) i.1]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
def axisMap {f : ℕ→H} (hf : Orthonormal ℝ f) : HilbertCoordinates AxisIndex →ₗᵢ[ℝ] H :=
  (hf.comp Encodable.encode Encodable.encode_injective).orthogonalFamily.linearIsometry

def hilbertEllipsoid {f : ℕ→H} (hf : Orthonormal ℝ f) := axisMap hf '' ellipsoid semiaxis
theorem hilbert_ellipsoid_compact {f : ℕ→H} (hf : Orthonormal ℝ f) : IsCompact (hilbertEllipsoid hf) :=
  axis_ellipsoid_compact.image (axisMap hf).continuous
theorem hilbert_ellipsoid_convex {f : ℕ→H} (hf : Orthonormal ℝ f) : Convex ℝ (hilbertEllipsoid hf) :=
  (ellipsoid_convex (a:=semiaxis) semiaxis_pos).linear_image (axisMap hf).toLinearMap
theorem hilbert_ellipsoid_zero {f : ℕ→H} (hf : Orthonormal ℝ f) : 0∈hilbertEllipsoid hf :=
  ⟨0,fun F => by simp,(axisMap hf).map_zero⟩

theorem basis_in_ellipsoid (i : AxisIndex) {y : ℝ} (hy : |y|≤semiaxis i) :
    (lp.single 2 i y : HilbertCoordinates AxisIndex)∈ellipsoid semiaxis := by
  apply (ellipsoid_image (a:=semiaxis) semiaxis_pos _).2
  refine ⟨lp.single 2 i (y/semiaxis i),?_,?_⟩
  · rw [lp.norm_single (by norm_num),Real.norm_eq_abs,abs_div,abs_of_pos (semiaxis_pos i),div_le_one (semiaxis_pos i)]
    exact hy
  · intro j
    by_cases eq : j=i
    · subst j; rw [lp.single_apply_self,lp.single_apply_self]; field_simp [(semiaxis_pos i).ne']
    · simp only [lp.single_apply_ne (E:=fun _ : AxisIndex => ℝ) _ _ _ eq,mul_zero]

theorem housing_in_ellipsoid {f : ℕ→H} (hf : Orthonormal ℝ f) : housing (hilbertWitness hf)⊆hilbertEllipsoid hf := by
  apply closure_minimal _ (hilbert_ellipsoid_compact hf).isClosed
  apply convexHull_min _ (hilbert_ellipsoid_convex hf)
  rintro x (rfl|⟨⟨n,j⟩,rfl⟩)
  · exact hilbert_ellipsoid_zero hf
  · let i : Index n := (Fintype.equivFin _).symm j
    let y := sqrt ((blockData n).s i.1)
    let k : AxisIndex := ⟨n,i⟩
    refine ⟨lp.single 2 k y,basis_in_ellipsoid k (by rw [abs_of_nonneg (sqrt_nonneg _)]; exact (blockData n).radius_bound _),?_⟩
    rw [axisMap,OrthogonalFamily.linearIsometry_apply_single,LinearIsometry.toSpanSingleton_apply]
    rfl

theorem ellipsoid_unbounded (hH : ¬FiniteDimensional ℝ H) :
    ∃ (f : ℕ→H) (hf : Orthonormal ℝ f), IsCompact (hilbertEllipsoid hf) ∧ Convex ℝ (hilbertEllipsoid hf) ∧
      0∈hilbertEllipsoid hf ∧ ∀ t>0, ¬BddAbove (ratios (hilbertEllipsoid hf) t) := by
  obtain ⟨f,hf⟩ := orthogonal_axes hH
  refine ⟨f,hf,hilbert_ellipsoid_compact hf,hilbert_ellipsoid_convex hf,hilbert_ellipsoid_zero hf,?_⟩
  intro t ht bounded
  apply housing_unbounded (hilbertWitness hf) ht
  apply bounded.mono
  rintro r ⟨m,p,a,hp,hm,he,hr⟩
  exact ⟨m,p,a,fun i => housing_in_ellipsoid hf (hp i),hm,he,hr⟩

/-- In an infinite-dimensional real Hilbert space, the compact obstruction can be the
isometric image of a diagonal ellipsoid with positive semiaxes tending to zero. -/
theorem hilbert_ellipsoid_exists (hH : ¬FiniteDimensional ℝ H) :
    ∃ (ι : Type) (a : ι→ℝ) (U : HilbertCoordinates ι →ₗᵢ[ℝ] H) (K : Set H),
      (∀ i,0<a i) ∧ Tendsto a cofinite (𝓝 0) ∧ K=U '' ellipsoid a ∧
      (∀ x, x∈ellipsoid a ↔ ∃ y : HilbertCoordinates ι, ‖y‖≤1 ∧ ∀ i, x i=a i*y i) ∧
      IsCompact K ∧ Convex ℝ K ∧ 0∈K ∧ ∀ t>0, ¬BddAbove (ratios K t) := by
  obtain ⟨f,hf,comp,conv,zero,inf⟩ := ellipsoid_unbounded hH
  exact ⟨AxisIndex,semiaxis,axisMap hf,hilbertEllipsoid hf,semiaxis_pos,axes_zero,rfl,ellipsoid_image semiaxis_pos,
    comp,conv,zero,inf⟩

end BanachMagnitude
