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
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Meromorphic.Basic

@[expose] public section
noncomputable section

section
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
end

section
namespace BoxFourier
open MeasureTheory Real Complex Filter Set
open scoped FourierTransform InnerProductSpace Topology ComplexConjugate
abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)
def scaleConst (d : ℕ) := (4*Real.pi)^((d:ℝ)/2)
def C (d : ℕ) := scaleConst d * Real.Gamma ((d+1:ℝ)/2)/Real.sqrt Real.pi
def base {d : ℕ} (ξ : V d) := 1+4*Real.pi^2*‖ξ‖^2
def w {d : ℕ} (ξ : V d) := C d*(base ξ)^(-((d+1:ℝ)/2))
theorem base_pos {d} (ξ : V d) : 0<base ξ := by unfold base;positivity
theorem C_pos (d : ℕ) : 0<C d := by
  unfold C scaleConst
  exact div_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos (by positivity))) (Real.sqrt_pos.mpr Real.pi_pos)
theorem w_pos {d} (ξ : V d) : 0<w ξ := mul_pos (C_pos _) (Real.rpow_pos_of_pos (base_pos _) _)
theorem C_five : C 5=64*Real.pi^2 := by
  have h : scaleConst 5=(4*Real.pi)^2*(2*Real.sqrt Real.pi) := by
    unfold scaleConst
    rw [show ((5:ℕ):ℝ)/2=2+1/2 by norm_num,Real.rpow_add (by positivity),←Real.sqrt_eq_rpow,Real.sqrt_mul (by positivity)]
    norm_num
  rw [C,h,show (((5:ℕ):ℝ)+1)/2=3 by norm_num,show Real.Gamma 3=2 by simpa using Real.Gamma_nat_eq_factorial 2]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne'];ring
theorem C_four : C 4=12*Real.pi^2 := by
  have g : Real.Gamma ((4+1:ℝ)/2)=(3/2)*(1/2)*Real.sqrt Real.pi := by
    rw [show (4+1:ℝ)/2=((1/2)+1)+1 by norm_num,Real.Gamma_add_one (by norm_num),Real.Gamma_add_one (by norm_num),Real.Gamma_one_half_eq];ring
  rw [C,show (((4:ℕ):ℝ)+1)/2=(4+1:ℝ)/2 by norm_num,g]
  unfold scaleConst
  rw [show ((4:ℕ):ℝ)/2=2 by norm_num,Real.rpow_two];field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne'];ring

def phase {d} (x ξ : V d) := Complex.exp ((2*Real.pi*⟪ξ,x⟫_ℝ:ℝ)*Complex.I)
theorem phase_norm {d} (x ξ : V d) : ‖phase x ξ‖=1 := by simp [phase,Complex.norm_exp]
theorem phase_zero {d} (ξ : V d) : phase 0 ξ=1 := by simp [phase]
theorem phase_sub {d} (x y ξ : V d) : phase (x-y) ξ=phase x ξ*conj (phase y ξ) := by
  simp only [phase,inner_sub_right,←Complex.exp_conj,←Complex.exp_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
  congr 1;push_cast;ring

theorem gauss_int {d : ℕ} {b : ℝ} (hb : 0<b) :
    Integrable (fun ξ : V d => Real.exp (-b*‖ξ‖^2)) := by
  have hh := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V:=V d) (b:=(b:ℂ))
    (show 0<(b:ℂ).re from hb) 0 (0 : V d)
  simpa [Complex.norm_exp,←Complex.ofReal_pow] using hh.norm
theorem gauss_value {d : ℕ} {b : ℝ} (hb : 0<b) :
    (∫ ξ : V d,Real.exp (-b*‖ξ‖^2)) = (Real.pi/b)^((d:ℝ)/2) := by
  simpa using GaussianFourier.integral_rexp_neg_mul_sq_norm (V:=V d) hb
theorem gauss_char {d : ℕ} (x : V d) {b : ℝ} (hb : 0<b) :
    (∫ ξ : V d,(Real.exp (-b*‖ξ‖^2):ℂ)*phase x ξ) =
      (((Real.pi/b)^((d:ℝ)/2)*Real.exp (-Real.pi^2*‖x‖^2/b):ℝ):ℂ) := by
  have h := fourier_gaussian_innerProductSpace (V:=V d) (b:=(b:ℂ)) (show 0<(b:ℂ).re from hb) (-x)
  rw [Real.fourier_eq'] at h
  simp only [norm_neg,inner_neg_right,smul_eq_mul,finrank_euclideanSpace_fin] at h
  rw [Complex.ofReal_mul,Complex.ofReal_cpow (by positivity),Complex.ofReal_exp]
  push_cast
  convert h using 1
  apply integral_congr_ae; filter_upwards with ξ
  unfold phase
  rw [mul_comm,show (-2*Real.pi * -⟪ξ,x⟫_ℝ) = 2*Real.pi*⟪ξ,x⟫_ℝ by ring]

def beta (t : ℝ) := 4*Real.pi^2*t^2
def amp (d : ℕ) (t : ℝ) := 2/Real.sqrt Real.pi*scaleConst d*t^d*Real.exp (-t^2)
def joint {d} (t : ℝ) (ξ : V d) := 2/Real.sqrt Real.pi*scaleConst d*t^d*Real.exp (-(base ξ)*t^2)
theorem beta_pos {t : ℝ} (ht : 0<t) : 0<beta t := by unfold beta;positivity
theorem joint_pos {d} {t : ℝ} (ht : 0<t) (ξ : V d) : 0<joint t ξ := by unfold joint scaleConst;positivity
theorem joint_split {d} (t : ℝ) (ξ : V d) : joint t ξ=amp d t*Real.exp (-(beta t)*‖ξ‖^2) := by
  unfold joint amp beta base
  rw [mul_assoc _ (Real.exp _) _,←Real.exp_add];congr 2;ring
theorem amp_cancel (d : ℕ) {t : ℝ} (ht : 0<t) :
    amp d t*(Real.pi/beta t)^((d:ℝ)/2)=2/Real.sqrt Real.pi*Real.exp (-t^2) := by
  have P : t^d=(t^2)^((d:ℝ)/2) := by
    rw [←Real.rpow_natCast t 2,←Real.rpow_mul ht.le]
    simp only [Nat.cast_ofNat];rw [show (2:ℝ)*((d:ℝ)/2)=d by ring,Real.rpow_natCast]
  have base_id : (4*Real.pi)*t^2*(Real.pi/beta t)=1 := by
    unfold beta;field_simp [Real.pi_pos.ne',ht.ne']
  have eq : scaleConst d*t^d*(Real.pi/beta t)^((d:ℝ)/2)=1 := by
    rw [scaleConst,P,←Real.mul_rpow (by positivity) (sq_nonneg _),←Real.mul_rpow (by positivity) (div_nonneg Real.pi_pos.le (beta_pos ht).le),base_id,Real.one_rpow]
  unfold amp;linear_combination (2/Real.sqrt Real.pi*Real.exp (-t^2))*eq
theorem joint_tslice {d} (ξ : V d) : (∫ t in Ioi (0:ℝ),joint t ξ)=w ξ := by
  unfold joint w C
  have eq := _root_.integral_rpow_mul_exp_neg_mul_rpow (p:=(2:ℝ)) (q:=(d:ℝ)) (by norm_num)
    (by linarith [(Nat.cast_nonneg d : (0:ℝ)≤d)]) (base_pos ξ)
  simp only [Real.rpow_two,Real.rpow_natCast] at eq
  simp_rw [mul_assoc (2/Real.sqrt Real.pi*scaleConst d),integral_const_mul,eq]
  rw [show -((d:ℝ)+1)/2=-(((d:ℝ)+1)/2) by ring];ring
end BoxFourier
end

section
namespace BoxFourier
open MeasureTheory Real Complex Filter Set
open scoped FourierTransform InnerProductSpace Topology ComplexConjugate
abbrev positiveRay := (volume : Measure ℝ).restrict (Ioi 0)
theorem joint_slice (d : ℕ) {t : ℝ} (ht : 0<t) :
    (∫ ξ : V d,joint t ξ)=2/Real.sqrt Real.pi*Real.exp (-t^2) := by
  simp_rw [joint_split]
  rw [integral_const_mul,gauss_value (beta_pos ht),amp_cancel _ ht]
theorem joint_int (d : ℕ) : Integrable (fun p : ℝ × V d => joint p.1 p.2) (positiveRay.prod volume) := by
  apply (integrable_prod_iff (by unfold joint base;fun_prop)).mpr
  constructor
  · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    simpa only [joint_split] using (gauss_int (d:=d) (beta_pos ht)).const_mul (amp d t)
  · have h : Integrable (fun t => 2/Real.sqrt Real.pi*Real.exp (-t^2)) positiveRay := by
      change IntegrableOn _ (Ioi (0:ℝ)) volume
      simpa using ((integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1)).const_mul (2/Real.sqrt Real.pi)).integrableOn (s:=Ioi 0)
    apply h.congr
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    rw [←joint_slice d ht]
    apply integral_congr_ae
    exact ae_of_all _ fun ξ => (Real.norm_of_nonneg (joint_pos ht ξ).le).symm
theorem w_int (d : ℕ) : Integrable (w : V d→ℝ) := by
  have h := (joint_int d).integral_prod_right
  exact h.congr (ae_of_all _ fun ξ => joint_tslice ξ)

theorem complex_slice {d : ℕ} (x : V d) {t : ℝ} (ht : 0<t) :
    (∫ ξ : V d,(joint t ξ:ℂ)*phase x ξ) =
      ((2/Real.sqrt Real.pi*(BanachMagnitude.gaussian t*Real.exp (-(‖x‖^2*BanachMagnitude.rate 1 t))):ℝ):ℂ) := by
  have split (ξ : V d) : (joint t ξ:ℂ)*phase x ξ=(amp d t:ℂ)*((Real.exp (-(beta t)*‖ξ‖^2):ℂ)*phase x ξ) := by
    rw [joint_split,Complex.ofReal_mul,mul_assoc]
  simp_rw [split]
  rw [integral_const_mul,gauss_char x (beta_pos ht),←Complex.ofReal_mul]
  congr 1
  rw [←mul_assoc,amp_cancel _ ht,BanachMagnitude.gaussian,BanachMagnitude.rate]
  have eq : -Real.pi^2*‖x‖^2/beta t=-(‖x‖^2*(1/(2*t))^2) := by
    unfold beta;field_simp [Real.pi_pos.ne',ht.ne'];ring
  rw [eq];ring

/-- The real radial Laplace kernel is exactly the characteristic transform of the
specified normalized Euclidean Bessel density, in Mathlib's 2π convention. -/
theorem kernel_fourier {d : ℕ} (x : V d) :
    (∫ ξ : V d,(w ξ:ℂ)*phase x ξ)=(Real.exp (-‖x‖):ℂ) := by
  let F := fun p : ℝ × V d => (joint p.1 p.2:ℂ)*phase x p.2
  have hF : Integrable F (positiveRay.prod volume) := by
    apply (joint_int d).norm.mono' (by unfold F joint base phase;fun_prop)
    exact ae_of_all _ (fun p => by simp [F,norm_mul,phase_norm,Real.norm_eq_abs])
  have fub := (integral_prod_symm F hF).symm.trans (integral_prod F hF)
  have L (ξ : V d) : (∫ t,(F (t,ξ)) ∂positiveRay)=(w ξ:ℂ)*phase x ξ := by
    simp [F,integral_mul_const,integral_complex_ofReal,joint_tslice,positiveRay]
  simp_rw [L] at fub
  rw [fub]
  calc
    _ = ∫ t in Ioi (0:ℝ),((2/Real.sqrt Real.pi*(BanachMagnitude.gaussian t*Real.exp (-(‖x‖^2*BanachMagnitude.rate 1 t))):ℝ):ℂ) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
      exact complex_slice x ht
    _ = _ := by
      rw [integral_complex_ofReal,integral_const_mul,BanachMagnitude.levy_laplace (by norm_num : (0:ℝ)<1) (sq_nonneg ‖x‖),
        Real.sqrt_sq (norm_nonneg _),one_mul]
      congr 1;field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
theorem w_total (d : ℕ) : (∫ ξ : V d,w ξ)=1 := by
  have eq := kernel_fourier (0:V d)
  simp only [phase_zero,mul_one,norm_zero,neg_zero,Real.exp_zero,Complex.ofReal_one,integral_complex_ofReal] at eq
  exact_mod_cast eq
end BoxFourier
end

section
namespace FirstMagnitude
open Matrix Finset Filter Set Topology
open scoped MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem schur_exponential (H : Matrix ι ι ℝ) (hH : H.PosSemidef) :
    (Matrix.of fun i j => Real.exp (H i j)-1).PosSemidef := by
  let P (r : ℝ) (k : ℕ) : Matrix ι ι ℝ := Matrix.of fun i j => (1+r*H i j)^k-1
  have powers (r : ℝ) (hr : 0≤r) (k : ℕ) : (P r k).PosSemidef := by
    induction k with
    | zero =>
      have eq : P r 0=0 := by ext;simp [P]
      rw [eq]
      exact .zero
    | succ k ih =>
      have step : P r (k+1)=P r k+r • H+(P r k ⊙ (r • H)) := by
        ext i j
        simp [P,pow_succ,Matrix.hadamard_apply]
        ring
      rw [step]
      exact (ih.add (hH.smul hr)).add (ih.hadamard (hH.smul hr))
  apply Matrix.posSemidef_is_closed.mem_of_tendsto (f:=fun n : ℕ => P (n:ℝ)⁻¹ n) (b:=atTop) _ (.of_forall fun n => powers _ (by positivity) n)
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  simpa [P,div_eq_mul_inv,mul_comm] using (Real.tendsto_one_add_div_pow_exp (H i j)).sub_const 1

variable {X : Type*} [PseudoMetricSpace X]
def energy (K : ι→ι→ℝ) (a : ι→ℝ) := ∑ i,∑ j,a i*a j*K i j
def energyBound (S : Set X) (C : ℝ) := ∀ (n : ℕ) (p : Fin n→X) (a : Fin n→ℝ), (∀ i,p i∈S) →
    energy (fun i j => dist (p i) (p j)) a≤C*(∑ i,a i)^2
def ratios (S : Set X) (t : ℝ) : Set ℝ := {r | r=0 ∨ ∃ (n : ℕ) (p : Fin n→X) (a : Fin n→ℝ),
  (∀ i,p i∈S) ∧ ∑ i,a i=1 ∧ 0<energy (fun i j => Real.exp (-(t*dist (p i) (p j)))) a ∧
  r=(energy (fun i j => Real.exp (-(t*dist (p i) (p j)))) a)⁻¹}
def magnitude (S : Set X) (t : ℝ) := sSup (ratios S t)

theorem energy_quad (M : Matrix ι ι ℝ) (a : ι→ℝ) : energy M a=a ⬝ᵥ (M *ᵥ a) := by
  simp only [energy,dotProduct,Matrix.mulVec,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intros
  ring

theorem energy_constant (c : ℝ) (a : ι→ℝ) : energy (fun _ _ => c) a=c*(∑ i,a i)^2 := by
  unfold energy
  rw [pow_two,Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intros
  ring

theorem energy_scale_sub (K L : ι→ι→ℝ) (r : ℝ) (a : ι→ℝ) :
    energy (fun i j => r*K i j-L i j) a=r*energy K a-energy L a := by
  simp only [energy,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intros
  ring

theorem exponential_bound {S : Set X} {C : ℝ} (hC : energyBound S C) {t : ℝ} (ht : 0≤t)
    {n : ℕ} (p : Fin n→X) (a : Fin n→ℝ) (hS : ∀ i,p i∈S) :
    (∑ i,a i)^2 ≤ Real.exp (t*C)*energy (fun i j => Real.exp (-(t*dist (p i) (p j)))) a := by
  let H : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => C-dist (p i) (p j)
  have hH : H.PosSemidef := by
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    constructor
    · ext i j
      simp [H,Matrix.conjTranspose_apply,dist_comm]
    · intro w
      rw [star_trivial,←energy_quad]
      have eq := energy_scale_sub (fun _ _ : Fin n => (1:ℝ)) (fun i j => dist (p i) (p j)) C w
      simp only [energy_constant,one_mul,mul_one] at eq
      change 0 ≤ energy (fun i j => C-dist (p i) (p j)) w
      rw [eq]
      linarith only [hC n p w hS]
  have h := (schur_exponential _ (hH.smul ht)).dotProduct_mulVec_nonneg a
  rw [star_trivial,←energy_quad] at h
  change 0≤energy (fun i j => Real.exp (t*(C-dist (p i) (p j)))-1) a at h
  simp_rw [mul_sub,sub_eq_add_neg,Real.exp_add] at h
  have eq := energy_scale_sub (fun i j => Real.exp (-(t*dist (p i) (p j)))) (fun _ _ => 1) (Real.exp (t*C)) a
  simp only [energy_constant,one_mul] at eq
  simp only [←sub_eq_add_neg] at h
  linarith only [eq,h]

theorem magnitude_upper {S : Set X} {C : ℝ} (hC : energyBound S C) {t : ℝ} (ht : 0≤t) :
    magnitude S t ≤ Real.exp (t*C) := by
  apply csSup_le (s:=ratios S t) ⟨0,Or.inl rfl⟩
  rintro x (rfl|⟨n,p,a,hp,hm,he,rfl⟩)
  · exact (Real.exp_pos _).le
  · have hi := exponential_bound hC ht p a hp
    rw [hm,one_pow] at hi
    rwa [inv_eq_one_div,div_le_iff₀ he]

end FirstMagnitude
end

section
namespace BoxFourier
open Set Finset Submodule
open scoped InnerProductSpace Topology
variable {X H : Type*} [PseudoMetricSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
def interpolate (φ : X→H) (S : Set X) (v : H) := ∀ x∈S,⟪v,φ x⟫_ℝ=1
def finiteField {n : ℕ} (φ : X→H) (p : Fin n→X) (a : Fin n→ℝ) := ∑ i,a i • φ (p i)
theorem feature_energy (φ : X→H) (K : ∀ x y,⟪φ x,φ y⟫_ℝ=Real.exp (-dist x y)) {n : ℕ}
    (p : Fin n→X) (a : Fin n→ℝ) :
    FirstMagnitude.energy (fun i j => Real.exp (-(1*dist (p i) (p j)))) a=‖finiteField φ p a‖^2 := by
  rw [←real_inner_self_eq_norm_sq]
  simp only [finiteField,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,K,FirstMagnitude.energy,one_mul,Finset.mul_sum]
  apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;rw [dist_comm (p j) (p i)];ring
theorem eval_field {φ : X→H} {S : Set X} {v : H} (hi : interpolate φ S v)
    {n : ℕ} {p : Fin n→X} (hp : ∀ i,p i∈S) (a : Fin n→ℝ) :
    ⟪v,finiteField φ p a⟫_ℝ=∑ i,a i := by
  simp [finiteField,inner_sum,real_inner_smul_right,fun i => hi _ (hp i)]
theorem ratio_upper {φ : X→H} (K : ∀ x y,⟪φ x,φ y⟫_ℝ=Real.exp (-dist x y)) {S : Set X} {v : H}
    (hi : interpolate φ S v) {r : ℝ} (hr : r∈FirstMagnitude.ratios S 1) : r≤‖v‖^2 := by
  rcases hr with rfl|⟨n,p,a,hp,hs,he,rfl⟩
  · positivity
  rw [feature_energy φ K] at he ⊢
  apply (inv_le_iff_one_le_mul₀ he).mpr
  have h := real_inner_le_norm v (finiteField φ p a)
  rw [eval_field hi hp a,hs] at h
  nlinarith [mul_self_le_mul_self zero_le_one h]

theorem field_span {φ : X→H} {S : Set X} {q : H}
    (hq : q∈Submodule.span ℝ (Set.range (fun x : S => φ x))) :
    ∃ (n : ℕ) (p : Fin n→X) (a : Fin n→ℝ), (∀ i,p i∈S) ∧ finiteField φ p a=q := by
  classical
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hq
  let e := (Fintype.equivFin c.support).symm
  refine ⟨Fintype.card c.support,fun i => ((e i).val:S).val,fun i => c (e i).val,
    fun i => (e i).val.property,?_⟩
  unfold finiteField
  rw [←hc,Finsupp.sum]
  exact (e.sum_comp (fun j : c.support => c j.val • φ (j.val : X))).trans (by simpa only [Finset.attach_eq_univ] using Finset.sum_attach c.support (fun j : S => c j • φ j))

theorem magnitude_minimizer [CompleteSpace H] {S : Set X} (φ : X→H)
    (K : ∀ x y,⟪φ x,φ y⟫_ℝ=Real.exp (-dist x y)) (nonempty : ∃ v,interpolate φ S v) :
    ∃ v : H,interpolate φ S v ∧ FirstMagnitude.magnitude S 1=‖v‖^2 ∧
      ∀ u : H,interpolate φ S u → ‖v‖^2≤‖u‖^2 := by
  classical
  obtain ⟨u,iu⟩ := nonempty
  let P := Submodule.span ℝ (Set.range (fun x : S => φ x))
  let W := P.topologicalClosure
  have : CompleteSpace W := P.isClosed_topologicalClosure.completeSpace_coe
  let v := W.starProjection u
  have hproj := W.sub_starProjection_mem_orthogonal u
  have hv : interpolate φ S v := by
    intro x hx
    have mp : φ x∈P := Submodule.subset_span ⟨⟨x,hx⟩,rfl⟩
    have h := hproj _ (P.le_topologicalClosure mp)
    rw [inner_sub_right] at h
    have a := iu x hx
    have e₁ := real_inner_comm (φ x) u
    have e₂ := real_inner_comm (φ x) v
    change ⟪φ x,u⟫_ℝ-⟪φ x,v⟫_ℝ=0 at h
    linarith
  have bnd : BddAbove (FirstMagnitude.ratios S 1) := ⟨_,fun _ h => ratio_upper K iu h⟩
  let M := FirstMagnitude.magnitude S 1
  have Mnn : 0≤M := le_csSup bnd (Or.inl rfl : (0:ℝ)∈FirstMagnitude.ratios S 1)
  have allField {n : ℕ} (p : Fin n→X) (a : Fin n→ℝ) (hp : ∀ i,p i∈S) :
      ⟪v,finiteField φ p a⟫_ℝ^2≤M*‖finiteField φ p a‖^2 := by
    let A := ∑ i,a i
    rw [eval_field hv hp]
    change A^2≤_
    by_cases az : A=0
    · rw [az,zero_pow (by decide : 2≠0)];exact mul_nonneg Mnn (sq_nonneg _)
    let f := finiteField φ p a
    have ne : f≠0 := by intro eq; apply az;change (∑ i,a i)=0;rw [←eval_field hv hp,show finiteField φ p a=0 from eq,inner_zero_right]
    let c := fun i => A⁻¹*a i
    have cn : ∑ i,c i=1 := by rw [show (∑ i,c i)=A⁻¹*A from (Finset.mul_sum ..).symm,inv_mul_cancel₀ az]
    have scale : finiteField φ p c=A⁻¹ • f := by
      simp only [c,f,finiteField,Finset.smul_sum,smul_smul]
    have en : FirstMagnitude.energy (fun i j => Real.exp (-(1*dist (p i) (p j)))) c =
        ‖f‖^2/A^2 := by
      rw [feature_energy φ K,scale,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow];ring
    have pos : 0<‖f‖^2/A^2 := div_pos (sq_pos_of_pos (norm_pos_iff.mpr ne)) (sq_pos_of_ne_zero az)
    have test : (‖f‖^2/A^2)⁻¹∈FirstMagnitude.ratios S 1 := Or.inr ⟨n,p,c,hp,cn,en.trans_gt pos,congrArg Inv.inv en.symm⟩
    have le := le_csSup bnd test
    change _≤M at le
    rw [inv_div,div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr ne))] at le
    exact le
  have D : IsClosed {q : H | ⟪v,q⟫_ℝ^2≤M*‖q‖^2} := isClosed_le (by fun_prop) (by fun_prop)
  have inc : (P:Set H) ⊆ {q : H | ⟪v,q⟫_ℝ^2≤M*‖q‖^2} := by
    intro q hq;obtain ⟨n,p,a,hp,eq⟩ := field_span hq
    rw [←eq];exact allField p a hp
  have main := (closure_minimal inc D) (show v∈closure (P:Set H) from W.starProjection_apply_mem u)
  change ⟪v,v⟫_ℝ^2≤M*‖v‖^2 at main
  rw [real_inner_self_eq_norm_sq] at main
  have lower : ‖v‖^2≤M := by nlinarith [sq_nonneg (‖v‖^2-M)]
  have upper (z : H) (hz : interpolate φ S z) : M≤‖z‖^2 :=
    csSup_le ⟨0,Or.inl rfl⟩ (fun _ h => ratio_upper K hz h)
  exact ⟨v,hv,le_antisymm (upper v hv) lower,fun z hz => lower.trans (upper z hz)⟩
end BoxFourier
end

section
namespace BoxFourier
open MeasureTheory Real Complex Filter Set
open scoped FourierTransform InnerProductSpace Topology ComplexConjugate ENNReal SchwartzMap
abbrev H (d : ℕ) := Lp ℂ 2 (volume : Measure (V d))
def kernelVec {d} (x ξ : V d) := (Real.sqrt (w ξ):ℂ)*conj (phase x ξ)
theorem kernelVec_sq {d} (x ξ : V d) : ‖kernelVec x ξ‖^2=w ξ := by
  rw [kernelVec,norm_mul,Complex.norm_conj,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (w_pos _).le]
@[fun_prop] theorem w_measurable (d : ℕ) : Measurable (w (d:=d)) := by
  unfold w base
  fun_prop
@[fun_prop] theorem phase_measurable {d} (x : V d) : Measurable (phase x) := by
  unfold phase
  fun_prop
theorem kernelVec_L2 {d} (x : V d) : MemLp (kernelVec x) 2 := by
  rw [memLp_two_iff_integrable_sq_norm (by apply Measurable.aestronglyMeasurable; unfold kernelVec; fun_prop)]
  simpa only [kernelVec_sq] using w_int d
def feature {d} (x : V d) : H d := (kernelVec_L2 x).toLp _
theorem feature_ae {d} (x : V d) : feature x =ᵐ[volume] kernelVec x := (kernelVec_L2 x).coeFn_toLp

theorem weighted_char_int {d} (x : V d) : Integrable (fun ξ : V d => (w ξ:ℂ)*phase x ξ) := by
  apply (w_int d).norm.mono' (by apply Measurable.aestronglyMeasurable; fun_prop)
  exact ae_of_all _ fun ξ => by simp [norm_mul,phase_norm]
theorem feature_inner {d} (x y : V d) : ⟪feature x,feature y⟫_ℝ=Real.exp (-dist x y) := by
  rw [MeasureTheory.L2.inner_def]
  have eq := congrArg Complex.re (kernel_fourier (x-y))
  change (RCLike.re (∫ ξ : V d,(w ξ:ℂ)*phase (x-y) ξ):ℝ)=_ at eq
  rw [←integral_re (weighted_char_int (x-y))] at eq
  rw [dist_eq_norm];refine Eq.trans ?_ eq
  apply integral_congr_ae
  filter_upwards [feature_ae x,feature_ae y] with ξ hx hy
  rw [hx,hy,phase_sub]
  change (kernelVec y ξ*conj (kernelVec x ξ)).re=_
  unfold kernelVec
  have sq := congrArg (fun r : ℝ => (r:ℂ)) (Real.sq_sqrt (w_pos ξ).le)
  push_cast at sq
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_conj]
  change (_:ℂ).re=(_ : ℂ).re
  congr 1
  linear_combination (phase x ξ*conj (phase y ξ))*sq

def spectrumVec {d} (f : V d→ℂ) (ξ : V d) := f ξ/(Real.sqrt (w ξ):ℂ)
def FourierEnergy {d} (f : V d→ℂ) := ∫ ξ : V d,‖f ξ‖^2/w ξ
theorem spectrum_sq {d} (f : V d→ℂ) (ξ : V d) : ‖spectrumVec f ξ‖^2=‖f ξ‖^2/w ξ := by
  simp [spectrumVec,norm_div,div_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (w_pos ξ).le]
theorem vec_norm {d} {f : V d→ℂ} (hf : MemLp (spectrumVec f) 2) :
    ‖hf.toLp _‖^2=FourierEnergy f := by
  rw [←@real_inner_self_eq_norm_sq (H d) _ _ _,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with ξ eq
  rw [eq,real_inner_self_eq_norm_sq,spectrum_sq]

theorem vec_eval {d} {f : V d→ℂ} (hi : Integrable f) (hf : MemLp (spectrumVec f) 2) (x : V d) :
    ⟪hf.toLp _,feature x⟫_ℝ=(𝓕⁻ f x).re := by
  rw [real_inner_comm,MeasureTheory.L2.inner_def,Real.fourierInv_eq']
  have hh : Integrable (fun ξ : V d => phase x ξ*f ξ) := by
    apply hi.norm.mono' ((by unfold phase;fun_prop : Measurable (phase x)).aestronglyMeasurable.mul hi.aestronglyMeasurable)
    exact ae_of_all _ fun ξ => by simp [norm_mul,phase_norm]
  change _=RCLike.re (∫ ξ : V d,phase x ξ*f ξ)
  rw [←integral_re hh]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,feature_ae x] with ξ eq he
  rw [eq,he]
  change (spectrumVec f ξ*conj (kernelVec x ξ)).re=(phase x ξ*f ξ).re
  unfold spectrumVec kernelVec
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_conj]
  congr 1;field_simp [(Real.sqrt_pos.mpr (w_pos ξ)).ne']

theorem spectral_ratio {d} {S : Set (V d)} {f : V d→ℂ} (hi : Integrable f)
    (hf : MemLp (spectrumVec f) 2) (onS : ∀ x∈S,(𝓕⁻ f x).re=1)
    {r : ℝ} (hr : r∈FirstMagnitude.ratios S 1) : r≤FourierEnergy f :=
  (ratio_upper feature_inner (fun x hx => (vec_eval hi hf x).trans (onS x hx)) hr).trans_eq (vec_norm hf)

theorem spectral_minimizer {d} (S : Set (V d)) (nonempty : ∃ v : H d,interpolate feature S v) :
    ∃ v : H d,interpolate feature S v ∧ FirstMagnitude.magnitude S 1=‖v‖^2 ∧
      ∀ u : H d,interpolate feature S u → ‖v‖^2≤‖u‖^2 :=
  magnitude_minimizer feature feature_inner nonempty
end BoxFourier
end

section
namespace BoxFourier
open MeasureTheory Real Complex Filter Set
open scoped FourierTransform InnerProductSpace Topology ComplexConjugate ENNReal SchwartzMap
theorem base_growth (d : ℕ) (r : ℝ) : (fun ξ : V d => (base ξ)^r).HasTemperateGrowth := by
  have h₁ := Function.hasTemperateGrowth_one_add_norm_sq_rpow (V d) r
  have h₂ : (fun ξ : V d => (2*Real.pi) • ξ).HasTemperateGrowth := by fun_prop
  have h := h₁.comp h₂
  convert h using 1
  ext ξ
  change (base ξ)^r=(1+‖(2*Real.pi) • ξ‖^2)^r
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : (0:ℝ)<2*Real.pi)]
  unfold base;congr 1;ring
theorem sqrt_weight {d} (ξ : V d) :
    Real.sqrt (w ξ)*(base ξ)^((d+1:ℝ)/4)=Real.sqrt (C d) := by
  have sq : (Real.sqrt (w ξ)*(base ξ)^((d+1:ℝ)/4))^2=C d := by
    rw [mul_pow,Real.sq_sqrt (w_pos ξ).le,←Real.rpow_natCast ((base ξ)^((d+1:ℝ)/4)) 2,
      ←Real.rpow_mul (base_pos ξ).le,w,mul_assoc,←Real.rpow_add (base_pos ξ)]
    norm_num;ring_nf
    simp
  nlinarith [Real.sq_sqrt (C_pos d).le,Real.sqrt_nonneg (C d),
    mul_pos (Real.sqrt_pos.mpr (w_pos ξ)) (Real.rpow_pos_of_pos (base_pos ξ) ((d+1:ℝ)/4))]
theorem schwartz_spectrum {d} (g : SchwartzMap (V d) ℂ) : MemLp (spectrumVec (g : V d→ℂ)) 2 := by
  let m := fun ξ : V d => (base ξ)^((d+1:ℝ)/4)
  let G := SchwartzMap.smulLeftCLM ℂ m g
  have ht : m.HasTemperateGrowth := base_growth _ _
  have h := (G.memLp 2 volume).const_smul ((Real.sqrt (C d))⁻¹)
  apply (memLp_congr_ae (ae_of_all _ fun ξ => ?_)).mp h
  rw [Pi.smul_apply]
  change (Real.sqrt (C d))⁻¹ • ((SchwartzMap.smulLeftCLM ℂ m g) ξ)=_
  rw [SchwartzMap.smulLeftCLM_apply_apply ht]
  unfold spectrumVec
  simp only [Complex.real_smul,Complex.ofReal_inv]
  have id := congrArg (fun z : ℝ => (z:ℂ)) (sqrt_weight ξ)
  push_cast at id
  change (↑(Real.sqrt (C d)))⁻¹*((m ξ:ℂ)*g ξ)=g ξ/(Real.sqrt (w ξ):ℂ)
  rw [←id];field_simp [(Real.sqrt_pos.mpr (w_pos ξ)).ne',(Real.rpow_pos_of_pos (base_pos ξ) ((d+1:ℝ)/4)).ne']
  ring
theorem energy_explicit {d} (f : V d→ℂ) : FourierEnergy f =
    (∫ ξ : V d,(base ξ)^((d+1:ℝ)/2)*‖f ξ‖^2)/C d := by
  rw [←integral_div]
  apply integral_congr_ae;filter_upwards with ξ
  rw [w,Real.rpow_neg (base_pos ξ).le]
  field_simp [(C_pos d).ne',(Real.rpow_pos_of_pos (base_pos ξ) ((d+1:ℝ)/2)).ne']
theorem schwartz_ratio_upper {d} {S : Set (V d)} (g : SchwartzMap (V d) ℂ)
    (onS : ∀ x∈S,g x=1) {r : ℝ} (hr : r∈FirstMagnitude.ratios S 1) :
    r ≤ (∫ ξ : V d,(1+4*Real.pi^2*‖ξ‖^2)^((d+1:ℝ)/2)*‖(𝓕 g) ξ‖^2)/C d := by
  let f := 𝓕 g
  have inv := g.continuous.fourierInv_fourier_eq g.integrable f.integrable
  have bound := spectral_ratio (S:=S) f.integrable (schwartz_spectrum f)
    (fun x hx => show (𝓕⁻ (f : V d→ℂ) x).re=1 from by rw [show (𝓕⁻ (f : V d→ℂ) x)=g x from congrFun inv x,onS x hx];rfl) hr
  exact bound.trans_eq (energy_explicit _)
theorem schwartz_bddAbove {d} {S : Set (V d)} (g : SchwartzMap (V d) ℂ) (onS : ∀ x∈S,g x=1) :
    BddAbove (FirstMagnitude.ratios S 1) := ⟨_,fun _ h => schwartz_ratio_upper g onS h⟩
theorem schwartz_upper {d} {S : Set (V d)} (g : SchwartzMap (V d) ℂ) (onS : ∀ x∈S,g x=1) :
    FirstMagnitude.magnitude S 1 ≤ (∫ ξ : V d,(1+4*Real.pi^2*‖ξ‖^2)^((d+1:ℝ)/2)*‖(𝓕 g) ξ‖^2)/C d :=
  csSup_le ⟨0,Or.inl rfl⟩ (fun _ h => schwartz_ratio_upper g onS h)
end BoxFourier
end

section
namespace MicroscopicWeight
open BoxFourier MeasureTheory Set Real Filter
open scoped Topology RealInnerProductSpace FourierTransform
variable {d : ℕ}

/-- Fourier density at scale t in fixed spatial coordinates. -/
def density (t : ℝ) (ξ : V d) := C d * t * (t^2+4*π^2*‖ξ‖^2)^(-((d+1:ℝ)/2))
theorem density_pos {t : ℝ} (ht : 0<t) (ξ : V d) : 0<density t ξ := by
  unfold density
  exact mul_pos (mul_pos (C_pos d) ht) (rpow_pos_of_pos (by positivity) _)
theorem density_one (ξ : V d) : density 1 ξ=w ξ := by simp [density,w,base]

theorem density_dilate {t : ℝ} (ht : 0<t) (ξ : V d) :
    density t ξ=(t^d)⁻¹*w (t⁻¹ • ξ) := by
  have e : base (t⁻¹ • ξ) = (t^2+4*π^2*‖ξ‖^2)/(t^2) := by
    rw [base,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht)]
    field_simp
  have P : (t^2)^(-((d+1:ℝ)/2))=(t^d*t)⁻¹ := by
    rw [←rpow_natCast t 2,←rpow_mul ht.le]
    rw [show ((2:ℕ):ℝ)*(-((d+1:ℝ)/2))= -((d+1:ℕ):ℝ) by push_cast;ring,
      Real.rpow_neg ht.le,rpow_natCast,pow_succ]
  rw [w,e,Real.div_rpow (by positivity) (sq_nonneg _),P]
  unfold density
  field_simp

theorem density_kernel {t : ℝ} (ht : 0<t) (x : V d) :
    (∫ ξ : V d,(density t ξ:ℂ)*phase x ξ) = (exp (-(t*‖x‖)):ℂ) := by
  let F (ξ : V d) := (w ξ:ℂ)*phase (t • x) ξ
  have eq (ξ : V d) : (density t ξ:ℂ)*phase x ξ = (t^d)⁻¹ • F (t⁻¹ • ξ) := by
    rw [density_dilate ht]
    simp [F,phase,real_inner_smul_left,real_inner_smul_right,Complex.real_smul,ht.ne',mul_assoc]
  simp_rw [eq,integral_smul]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume F ht.le]
  simp [F,kernel_fourier,smul_smul,ht.ne',norm_smul,Real.norm_eq_abs,abs_of_pos ht]

theorem density_integrable {t : ℝ} (ht : 0<t) : Integrable (density (d:=d) t) := by
  apply Integrable.of_integral_ne_zero
  have one := density_kernel ht (0 : V d)
  simp only [phase_zero,mul_one,norm_zero,mul_zero,neg_zero,exp_zero,Complex.ofReal_one,integral_complex_ofReal] at one
  exact (show (∫ ξ : V d,density t ξ)=1 from by exact_mod_cast one).trans_ne one_ne_zero

theorem density_ge {t : ℝ} (ht : 0<t) (small : t≤1) (ξ : V d) :
    t*w ξ ≤ density t ξ := by
  have s : t^2+4*π^2*‖ξ‖^2 ≤ base ξ := by
    unfold base; nlinarith [mul_nonneg (sub_nonneg.mpr small) (show 0≤1+t by linarith)]
  have h := rpow_le_rpow_of_nonpos (by positivity : 0<t^2+4*π^2*‖ξ‖^2) s
    (show -((d+1:ℝ)/2)≤0 by exact neg_nonpos.mpr (by positivity))
  simpa only [w,density,←mul_assoc,mul_comm t (C d)] using
    mul_le_mul_of_nonneg_left h (mul_nonneg ht.le (C_pos d).le)

theorem density_le {t : ℝ} (ht : 0<t) (small : t≤1) (ξ : V d) :
    density t ξ ≤ (t^d)⁻¹*w ξ := by
  rw [density_dilate ht]; apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold w;apply mul_le_mul_of_nonneg_left _ (C_pos d).le
  apply rpow_le_rpow_of_nonpos (base_pos _) _ (neg_nonpos.mpr (by positivity))
  unfold base;gcongr
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht)]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_inv₀ ht |>.mpr small)

end MicroscopicWeight
end

section
namespace ChordalEquilibrium
open MeasureTheory Set Metric
open scoped Pointwise ENNReal
variable {ι : Type*} [Fintype ι] [Nonempty ι]
abbrev Space (ι : Type*) [Fintype ι] := EuclideanSpace ℝ ι
abbrev Sphere (ι : Type*) [Fintype ι] := Metric.sphere (0 : Space ι) 1
abbrev area (ι : Type*) [Fintype ι] : Measure (Sphere ι) := (volume : Measure (Space ι)).toSphere

def rotate (R : Space ι ≃ₗᵢ[ℝ] Space ι) : Sphere ι ≃ₜ Sphere ι :=
  R.toHomeomorph.subtype (p:=fun x => x∈Sphere ι) (q:=fun x => x∈Sphere ι) fun x => by
    change dist x 0=1 ↔ dist (R x) 0=1
    simp

theorem area_invariant (R : Space ι ≃ₗᵢ[ℝ] Space ι) :
    MeasurePreserving (rotate R) (area ι) (area ι) := by
  have mr := (rotate R).continuous.measurable
  refine ⟨mr,Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply mr hs,Measure.toSphere_apply' _ (mr hs),Measure.toSphere_apply' _ hs]
  congr 1
  let U := Set.Ioo (0:ℝ) 1
  have cone : U • ((↑) '' ((rotate R) ⁻¹' s)) = R ⁻¹' (U • ((↑) '' s)) := by
    ext x
    constructor
    · rintro ⟨r,hr,_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨r,hr,_,⟨rotate R y,hy,rfl⟩,(R.map_smul r (y:Space ι)).symm⟩
    · rintro ⟨r,hr,_,⟨y,hy,rfl⟩,he⟩
      refine ⟨r,hr,_,⟨(rotate R).symm y,?_,rfl⟩,?_⟩
      · simpa using hy
      · change r • R.symm (y:Space ι)=x
        change r • (y:Space ι) = R x at he
        rw [←R.symm.map_smul,he,R.symm_apply_apply]
  rw [cone]
  exact R.measurePreserving.measure_preimage_emb R.toMeasurableEquiv.measurableEmbedding _

/-- Unit mass with respect to the usual Euclidean surface area measure. -/
def uniformArea (ι : Type*) [Fintype ι] : Measure (Sphere ι) := ((area ι) univ)⁻¹ • area ι

instance : IsProbabilityMeasure (uniformArea ι) := by
  constructor
  simp only [uniformArea,Measure.smul_apply,smul_eq_mul]
  exact ENNReal.inv_mul_cancel ((Measure.measure_univ_ne_zero).mpr (Measure.toSphere_ne_zero _)) (measure_ne_top _ _)

theorem uniform_invariant (R : Space ι ≃ₗᵢ[ℝ] Space ι) :
    MeasurePreserving (rotate R) (uniformArea ι) (uniformArea ι) := by
  have h := area_invariant R
  refine ⟨h.measurable,Measure.ext (fun s hs => ?_)⟩
  rw [Measure.map_apply h.measurable hs]
  simp only [uniformArea,Measure.smul_apply]
  rw [h.measure_preimage hs.nullMeasurableSet]

def potential (μ : Measure (Sphere ι)) (x : Sphere ι) := ∫ y,dist (x:Space ι) (y:Space ι) ∂μ

/-- Normalized area on each round Euclidean sphere is a positive chordal
distance equilibrium with mass one. -/
theorem sphere_equilibrium (x z : Sphere ι) :
    potential (uniformArea ι) x=potential (uniformArea ι) z := by
  let R := (ℝ ∙ ((x:Space ι)-(z:Space ι)))ᗮ.reflection
  have eq : R (x:Space ι)=z := Submodule.reflection_sub (by
    obtain hx := x.property
    obtain hz := z.property
    simp only [Metric.mem_sphere,dist_zero_right] at hx hz
    exact hx.trans hz.symm)
  have h := (uniform_invariant R).integral_comp (rotate R).toMeasurableEquiv.measurableEmbedding
    (fun y : Sphere ι => dist (z:Space ι) (y:Space ι))
  unfold potential
  refine Eq.trans ?_ h
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun y => by change dist _ _=dist _ (R _);rw [←eq,R.dist_map])

end ChordalEquilibrium
end

section
namespace ChordalEquilibrium
open MeasureTheory Set Metric
open scoped RealInnerProductSpace
variable {ι : Type*} [Fintype ι] [Nonempty ι]

def projectionMean (z : Space ι) := ∫ u : Sphere ι,|⟪(u:Space ι),z⟫| ∂area ι

theorem mean_radial : Function.IsRadial (projectionMean (ι:=ι)) := by
  apply (Function.isRadial_iff_comp_linearIsometryEquiv _).mpr
  intro R
  funext z
  have eq := (area_invariant R).integral_comp (rotate R).toMeasurableEquiv.measurableEmbedding
    (fun u : Sphere ι => |⟪(u:Space ι),R z⟫|)
  change (∫ u : Sphere ι,|⟪(u:Space ι),R z⟫| ∂area ι)=_
  rw [←eq]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by change |⟪R _,R _⟫|=_;rw [R.inner_map_map]

theorem projectionMean_smul (c : ℝ) (z : Space ι) :
    projectionMean (c • z)=|c| *projectionMean z := by
  simp [projectionMean,real_inner_smul_right,abs_mul,integral_const_mul]

theorem projectionMean_pos (e : Sphere ι) : 0<projectionMean (e:Space ι) := by
  unfold projectionMean
  apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x:=e) (by fun_prop)
    (HasCompactSupport.of_compactSpace _) (fun _ => abs_nonneg _)
  have hn : ‖(e:Space ι)‖=1 := by simpa [Metric.mem_sphere] using e.property
  simp [real_inner_self_eq_norm_sq,hn]

/-- Euclidean norm as an average of one-dimensional projected distances
over the rotation-invariant Euclidean area measure. -/
theorem projectionMean_eq (e : Sphere ι) (z : Space ι) :
    projectionMean z=‖z‖*projectionMean (e:Space ι) := by
  have hn : ‖(e:Space ι)‖=1 := by simpa [Metric.mem_sphere] using e.property
  have eq := (mean_radial (ι:=ι)) (a:=z) (b:=‖z‖ • (e:Space ι)) (by simp [norm_smul,hn])
  simpa [projectionMean_smul] using eq

end ChordalEquilibrium
end

section
namespace FirstMagnitude
open Finset Set Filter Topology
variable {X : Type*} [PseudoMetricSpace X]
def energies (S : Set X) : Set ℝ := {r | ∃ (n : ℕ) (p : Fin n→X) (a : Fin n→ℝ),
  (∀ i,p i∈S) ∧ ∑ i,a i=1 ∧ r=energy (fun i j => dist (p i) (p j)) a}
def maxEnergy (S : Set X) := sSup (energies S)

theorem zero_mem_energies {S : Set X} (hn : S.Nonempty) : 0∈energies S := by
  obtain ⟨x,hx⟩ := hn
  exact ⟨1,fun _ => x,fun _ => 1,fun _ => hx,by simp,by simp [energy]⟩

theorem maximal_bound {S : Set X} {C : ℝ} (hC : energyBound S C) (hn : S.Nonempty) :
    energyBound S (maxEnergy S) := by
  have bd : BddAbove (energies S) := by
    refine ⟨C,?_⟩
    rintro _ ⟨n,p,a,hp,hm,rfl⟩
    simpa [hm] using hC n p a hp
  intro n p a hp
  let m := ∑ i,a i
  by_cases zero : m=0
  · have b := hC n p a hp
    change energy _ _≤C*m^2 at b
    change _≤maxEnergy S*m^2
    simpa [zero] using b
  · let b (i : Fin n) := a i/m
    have mass : ∑ i,b i=1 := by dsimp [b];rw [←Finset.sum_div];exact div_self zero
    let K (i j : Fin n) := dist (p i) (p j)
    have mem : energy K b∈energies S := ⟨n,p,b,hp,mass,rfl⟩
    have le : energy K b≤maxEnergy S := le_csSup bd mem
    have scale : energy K b=energy K a/m^2 := by
      simp only [energy,b,←Finset.sum_div]
      simp only [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intros
      ring
    rw [scale,div_le_iff₀ (sq_pos_of_ne_zero zero)] at le
    exact le

theorem fixed_derivative {n : ℕ} (p : Fin n→X) (a : Fin n→ℝ) (hm : ∑ i,a i=1) :
    HasDerivAt (fun t : ℝ => (energy (fun i j => Real.exp (-(t*dist (p i) (p j)))) a)⁻¹)
      (energy (fun i j => dist (p i) (p j)) a) 0 := by
  let d (i j : Fin n) := dist (p i) (p j)
  let f (t : ℝ) := energy (fun i j => Real.exp (-(t*d i j))) a
  have der (i j : Fin n) : HasDerivAt (fun t : ℝ => a i*a j*Real.exp (-(t*d i j))) (-(a i*a j*d i j)) 0 := by
    simpa [mul_assoc] using (((hasDerivAt_id (0:ℝ)).mul_const (d i j)).neg.exp.const_mul (a i*a j))
  have df := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ => der i j))
  have f0 : f 0=1 := by simp [f,energy_constant,hm]
  change HasDerivAt f _ 0 at df
  simp only [Finset.sum_neg_distrib] at df
  have di := df.inv (by rw [f0];norm_num)
  change HasDerivAt (fun t => (f t)⁻¹) _ 0
  simpa only [Pi.inv_def,f0,one_pow,div_one,neg_neg,d,energy] using di

/-- On any nonempty metric space admitting a uniform signed distance-energy
bound, the one-sided magnitude derivative equals maximal signed energy. -/
theorem derivative_eq_energy {S : Set X} (hn : S.Nonempty) {C : ℝ} (hC : energyBound S C) :
    Tendsto (fun t => (magnitude S t-1)/t) (𝓝[>] 0) (𝓝 (maxEnergy S)) := by
  let M := maxEnergy S
  have hM := maximal_bound hC hn
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨_,⟨n,p,a,hp,hm,rfl⟩,hlt⟩ := exists_lt_of_lt_csSup ⟨0,zero_mem_energies hn⟩ hl
    let f (t : ℝ) := energy (fun i j => Real.exp (-(t*dist (p i) (p j)))) a
    have f0 : f 0=1 := by simp [f,energy_constant,hm]
    have slope := (fixed_derivative p a hm).tendsto_slope_zero_right
    have sl : Tendsto (fun t => ((f t)⁻¹-1)/t) (𝓝[>] 0) (𝓝 (energy (fun i j => dist (p i) (p j)) a)) := by
      change Tendsto (fun t : ℝ => t⁻¹ • ((f (0+t))⁻¹-(f 0)⁻¹)) _ _ at slope
      simpa [f0,div_eq_mul_inv,mul_comm] using slope
    filter_upwards [sl.eventually_const_lt hlt,self_mem_nhdsWithin] with t hlt ht
    have e := exponential_bound hM (le_of_lt ht) p a hp
    rw [hm,one_pow] at e
    have ef : 0<f t := by
      have pos : 0 < Real.exp (t*M)*f t := zero_lt_one.trans_le e
      exact pos_of_mul_pos_right pos (Real.exp_pos _).le
    have bd : BddAbove (ratios S t) := by
      refine ⟨Real.exp (t*M),?_⟩
      rintro x (rfl|⟨k,q,b,hq,hb,he,rfl⟩)
      · exact (Real.exp_pos _).le
      · have eq := exponential_bound hM (le_of_lt ht) q b hq
        rw [hb,one_pow] at eq
        rwa [inv_eq_one_div,div_le_iff₀ he]
    have low : (f t)⁻¹≤magnitude S t := le_csSup bd (Or.inr ⟨n,p,a,hp,hm,ef,rfl⟩)
    exact hlt.trans_le (div_le_div_of_nonneg_right (sub_le_sub_right low 1) (le_of_lt ht))
  · intro u hu
    have sl := (((hasDerivAt_id (0:ℝ)).mul_const M).exp).tendsto_slope_zero_right
    have lim : Tendsto (fun t : ℝ => (Real.exp (t*M)-1)/t) (𝓝[>] 0) (𝓝 M) := by
      simpa [div_eq_mul_inv,mul_comm] using sl
    filter_upwards [lim.eventually_lt_const hu,self_mem_nhdsWithin] with t h ht
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (sub_le_sub_right (magnitude_upper hM (le_of_lt ht)) _) (le_of_lt ht)) h

end FirstMagnitude
end

section
namespace FirstMagnitude
open MeasureTheory Finset Set
variable {ι : Type*} [Fintype ι]
abbrev interval (a b : ℝ) := volume.restrict (Ioc a b)

def cut (x s : ℝ) : ℝ := if x<s then 1 else 0
def cumulative (w x : ι→ℝ) (s : ℝ) := ∑ i,w i*cut (x i) s

theorem cut_integrable (a b x : ℝ) : Integrable (cut x) (interval a b) := by
  exact (integrable_const (1:ℝ)).indicator measurableSet_Ioi

theorem separation {a b x y : ℝ} (hx : x∈Icc a b) (hy : y∈Icc a b) :
    (∫ s,(cut x s-cut y s)^2 ∂interval a b)=|x-y| := by
  have ordered {x y : ℝ} (ax : a≤x) (yb : y≤b) (xy : x≤y) :
      (∫ s,(cut x s-cut y s)^2 ∂interval a b)=y-x := by
    have eq : (fun s => (cut x s-cut y s)^2)=(Ioc x y).indicator (fun _ => (1:ℝ)) := by
      funext s
      by_cases l : x<s <;> by_cases r : y<s <;> simp [cut,Set.indicator,l,r,Set.mem_Ioc] <;> grind
    rw [eq,integral_indicator measurableSet_Ioc,setIntegral_const]
    simp only [smul_eq_mul,mul_one,Measure.real,Measure.restrict_apply measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc ax yb),Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr xy)]
  rcases le_total x y with h|h
  · rw [ordered hx.1 hy.2 h,abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
  · simp_rw [sub_sq_comm (cut x _) (cut y _)]
    rw [ordered hy.1 hx.2 h,abs_of_nonneg (sub_nonneg.mpr h)]

theorem cut_integral {a b x : ℝ} (hx : x∈Icc a b) :
    (∫ s,cut x s ∂interval a b)=b-x := by
  change (∫ s,(Ioi x).indicator (fun _ => (1:ℝ)) s ∂interval a b)=_
  rw [integral_indicator measurableSet_Ioi,setIntegral_const]
  have eq : Ioi x∩Ioc a b=Ioc x b := by ext; simp [Set.mem_Ioc]; grind
  simp [Measure.real,Measure.restrict_apply measurableSet_Ioi,eq,Real.volume_Ioc,sub_nonneg.mpr hx.2]

theorem cumulative_integrable (a b : ℝ) (w x : ι→ℝ) : Integrable (cumulative w x) (interval a b) :=
  integrable_finsetSum _ fun i _ => (cut_integrable _ _ _).const_mul _

theorem cumulative_integral {a b : ℝ} (w x : ι→ℝ) (hx : ∀ i,x i∈Icc a b) :
    (∫ s,cumulative w x s ∂interval a b)=b*(∑ i,w i)-∑ i,w i*x i := by
  unfold cumulative
  rw [integral_finsetSum _ fun i _ => (cut_integrable _ _ _).const_mul _]
  simp_rw [integral_const_mul,cut_integral (hx _),mul_sub]
  rw [Finset.sum_sub_distrib,←Finset.sum_mul,mul_comm]

theorem cumulative_sq_integrable (a b : ℝ) (w x : ι→ℝ) :
    Integrable (fun s => (cumulative w x s)^2) (interval a b) := by
  have h := cumulative_integrable a b w x
  simp_rw [pow_two]
  apply h.bdd_mul h.aestronglyMeasurable
  apply Filter.Eventually.of_forall (p:= fun s => ‖cumulative w x s‖ ≤ ∑ i,‖w i‖)
  intro s
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  by_cases e : x i<s <;> simp [cut,e]

theorem energy_cuts (w x : ι→ℝ) (s : ℝ) :
    energy (fun i j => (cut (x i) s-cut (x j) s)^2) w =
    2*((∑ i,w i)*cumulative w x s-(cumulative w x s)^2) := by
  have power (i : ι) : (cut (x i) s)^2=cut (x i) s := by by_cases h : x i<s <;> simp [cut,h]
  have term (i j : ι) : w i*w j*(cut (x i) s-cut (x j) s)^2 =
      (w i*cut (x i) s)*w j+w i*(w j*cut (x j) s)-2*(w i*cut (x i) s)*(w j*cut (x j) s) := by
    nlinarith only [congrArg (fun z : ℝ => w i*w j*z) (power i),congrArg (fun z : ℝ => w i*w j*z) (power j)]
  unfold energy cumulative
  simp_rw [term,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  simp only [←Finset.mul_sum,←Finset.sum_mul]
  ring

theorem line_energy {a b : ℝ} (w x : ι→ℝ) (hx : ∀ i,x i∈Icc a b) :
    energy (fun i j => |x i-x j|) w =
    2*((∑ i,w i)*(∫ s,cumulative w x s ∂interval a b)-
      ∫ s,(cumulative w x s)^2 ∂interval a b) := by
  let m := interval a b
  have hsep (i j : ι) : Integrable (fun s => (cut (x i) s-cut (x j) s)^2) m := by
    let f (s : ℝ) := cut (x i) s-cut (x j) s
    have hf : Integrable f m := (cut_integrable _ _ _).sub (cut_integrable _ _ _)
    simp only [pow_two]
    apply hf.bdd_mul hf.aestronglyMeasurable
    apply Filter.Eventually.of_forall (p:=fun s => ‖f s‖≤1)
    intro s
    by_cases l : x i<s <;> by_cases r : x j<s <;> simp [f,cut,l,r]
  have h (i j : ι) : Integrable (fun s => w i*w j*(cut (x i) s-cut (x j) s)^2) m := (hsep i j).const_mul _
  have swap :
      (∫ s, energy (fun i j => (cut (x i) s-cut (x j) s)^2) w ∂m) = energy (fun i j => |x i-x j|) w := by
    unfold energy
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h i j]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ fun j _ => h i j]
    dsimp only [m]
    simp_rw [integral_const_mul,separation (hx _) (hx _)]
  rw [←swap]
  simp_rw [energy_cuts]
  rw [integral_const_mul,integral_sub ((cumulative_integrable _ _ _ _).const_mul _) (cumulative_sq_integrable _ _ _ _),integral_const_mul]

/-- A projected signed finite mass loses energy at least in proportion to
the squared discrepancy between its first moment and the interval midpoint. -/
theorem first_moment_deficit {a b : ℝ} (hab : a<b) (w x : ι→ℝ) (hx : ∀ i,x i∈Icc a b) :
    2*((∑ i,w i*x i)-(∑ i,w i)*((a+b)/2))^2 ≤
      (b-a)*((b-a)/2*(∑ i,w i)^2 - energy (fun i j => |x i-x j|) w) := by
  let f := cumulative w x
  let μ := interval a b
  let c := (∫ s,f s ∂μ)/(b-a)
  have hf := cumulative_integrable a b w x
  have hf2 := cumulative_sq_integrable a b w x
  have nn := integral_nonneg (μ:=μ) (fun s => sq_nonneg (f s-c))
  have e (s : ℝ) : (f s-c)^2=(f s)^2-(2*c)*f s+c^2 := by ring
  simp_rw [e] at nn
  change Integrable f μ at hf
  change Integrable (fun s => (f s)^2) μ at hf2
  have hlin : Integrable (fun s => (2*c)*f s) μ := hf.const_mul _
  have hsub : Integrable (fun s => (f s)^2-(2*c)*f s) μ := hf2.sub hlin
  rw [integral_add hsub (integrable_const _),integral_sub hf2 hlin,
    integral_const_mul,integral_const] at nn
  have mu : μ.real univ=b-a := by simp [μ,interval,Measure.real,Real.volume_Ioc,hab.le]
  rw [mu,smul_eq_mul] at nn
  dsimp [c,f,μ] at nn
  rw [cumulative_integral w x hx] at nn
  rw [line_energy w x hx,cumulative_integral w x hx]
  field_simp [sub_ne_zero.mpr hab.ne'] at nn
  nlinarith only [nn,sub_pos.mpr hab]

end FirstMagnitude
end

section
namespace FirstMagnitude
open ChordalEquilibrium MeasureTheory Finset Set Filter Topology
open scoped RealInnerProductSpace NNReal
variable {ι : Type*} [Fintype ι] [Nonempty ι]
def supportValue (K : Set (Space ι)) (u : Space ι) := sSup ((fun x => ⟪u,x⟫) '' K)
def breadth (K : Set (Space ι)) (u : Sphere ι) := supportValue K u.val +supportValue K (-u.val)
def intrinsicOne (K : Set (Space ι)) (e : Sphere ι) := (∫ u,breadth K u ∂area ι)/projectionMean e.val

theorem support_mem {K : Set (Space ι)} (hc : IsCompact K) (hn : K.Nonempty) (u : Space ι) :
    ∃ x∈K,⟪u,x⟫=supportValue K u :=
  (hc.image (continuous_const.inner continuous_id)).sSup_mem (hn.image _)

theorem le_support {K : Set (Space ι)} (hc : IsCompact K) {x : Space ι} (hx : x∈K) (u : Space ι) :
    ⟪u,x⟫≤supportValue K u := le_csSup (hc.image (continuous_const.inner continuous_id)).bddAbove ⟨x,hx,rfl⟩

theorem continuous_support {K : Set (Space ι)} (hc : IsCompact K) (hn : K.Nonempty) :
    Continuous (supportValue K) := by
  obtain ⟨r,hr⟩ := (hc.image continuous_norm).bddAbove
  have ub (x : Space ι) (hx : x∈K) : ‖x‖≤r := hr ⟨x,hx,rfl⟩
  obtain ⟨x,hx⟩ := hn
  let R : ℝ≥0 := ⟨r,(norm_nonneg _).trans (ub x hx)⟩
  apply LipschitzWith.continuous (K:=R)
  apply LipschitzWith.of_dist_le_mul
  intro u v
  have upper (u v : Space ι) : supportValue K u-supportValue K v ≤ r*‖u-v‖ := by
    obtain ⟨y,hy,ey⟩ := support_mem hc ⟨x,hx⟩ u
    rw [←ey]
    have b := le_support hc hy v
    have i := real_inner_le_norm (u-v) y
    rw [inner_sub_left] at i
    linarith only [b,i,mul_le_mul_of_nonneg_left (ub y hy) (norm_nonneg (u-v))] 
  rw [Real.dist_eq,dist_eq_norm,abs_le]
  have b := upper v u
  rw [norm_sub_rev] at b
  exact ⟨by change -(r*_)≤_;linarith only [b],upper u v⟩

theorem general_width_bound {K : Set (Space ι)} (hc : IsCompact K) (hn : K.Nonempty) (e : Sphere ι) :
    energyBound K (intrinsicOne K e/2) := by
  intro n x w hx
  let μ := area ι
  let q (u : Sphere ι) := energy (fun i j => |⟪u.val,x i⟫-⟪u.val,x j⟫|) w
  have cont : Continuous q := by dsimp [q,energy];fun_prop
  have c := continuous_support hc hn
  have wd : Continuous (breadth K) := (c.comp continuous_subtype_val).add (c.comp continuous_subtype_val.neg)
  have point (u : Sphere ι) : q u ≤ breadth K u/2*(∑ i,w i)^2 := by
    let a := -(supportValue K (-u.val))
    let b := supportValue K u.val
    have inK (y : Space ι) (hy : y∈K) : ⟪u.val,y⟫∈Icc a b := by
      have h := le_support hc hy (-u.val)
      rw [inner_neg_left] at h
      exact ⟨neg_le.mp (by simpa using h),le_support hc hy _⟩
    obtain ⟨y,hy⟩ := hn
    have range : a≤b := (inK y hy).1.trans (inK y hy).2
    have eq : breadth K u=b-a := by dsimp [breadth,a,b];ring
    rw [eq]
    rcases range.eq_or_lt with same|lt
    · have all (i : Fin n) : ⟪u.val,x i⟫=b := le_antisymm (inK _ (hx i)).2 (same ▸ (inK _ (hx i)).1)
      simp [same,q,energy,all]
    · have h := first_moment_deficit lt w (fun i => ⟪u.val,x i⟫) (fun i => inK _ (hx i))
      change 2*_ ^2≤(b-a)*((b-a)/2*(∑ i,w i)^2-q u) at h
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ((by positivity : 0≤2*((∑ i,w i*⟪u.val,x i⟫)-(∑ i,w i)*((a+b)/2))^2).trans h) (sub_pos.mpr lt))
  have fi {f : Sphere ι→ℝ} (cf : Continuous f) : Integrable f μ := cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := integral_mono (fi cont) (fi ((wd.div_const 2).mul continuous_const)) point
  have m (i j : Fin n) : Integrable (fun u : Sphere ι => w i*w j*|⟪u.val,x i⟫-⟪u.val,x j⟫|) μ := fi (by fun_prop)
  have en : (∫ u,q u ∂μ) = projectionMean e.val * energy (fun i j => dist (x i) (x j)) w := by
    unfold q energy
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => m i j,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ fun j _ => m i j,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_const_mul]
    simp_rw [←inner_sub_right]
    change _*projectionMean (x i-x j)=_
    rw [projectionMean_eq e,dist_eq_norm]
    ring
  change (∫ u,q u ∂μ) ≤ ∫ u,(breadth K u/2)*(∑ i,w i)^2 ∂μ at h
  rw [en,integral_mul_const,integral_div] at h
  unfold intrinsicOne
  calc
    _ ≤ ((∫ u,breadth K u ∂area ι)/2*(∑ i,w i)^2)/projectionMean e.val := by
      apply (le_div_iff₀ (projectionMean_pos e)).mpr
      dsimp [μ] at h
      linarith only [h]
    _ = _ := by ring

/-- The right magnitude derivative of every nonempty compact Euclidean set exists
and is at most half the first intrinsic volume given by the mean-width formula. -/
theorem euclidean_upper {K : Set (Space ι)} (hc : IsCompact K) (hn : K.Nonempty) (e : Sphere ι) :
    Tendsto (fun t : ℝ => (magnitude K t-1)/t) (𝓝[>] 0) (𝓝 (maxEnergy K)) ∧
      maxEnergy K≤ intrinsicOne K e/2 := by
  have b := general_width_bound hc hn e
  refine ⟨derivative_eq_energy hn b,?_⟩
  apply csSup_le (s:=energies K) ⟨0,zero_mem_energies hn⟩
  rintro _ ⟨n,p,w,hp,hm,rfl⟩
  simpa [hm] using b n p w hp

end FirstMagnitude
end

section
namespace MicroscopicWeight
open BoxFourier MeasureTheory Set Real Finset Filter
open scoped Topology RealInnerProductSpace ComplexConjugate
variable {d : ℕ} {K : Set (V d)}
abbrev Atom (K : Set (V d)) := K →₀ ℝ
def mass (K : Set (V d)) : Atom K →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ (fun _ => 1)
def field (K : Set (V d)) (t : ℝ) : Atom K →ₗ[ℝ] H d :=
  Finsupp.linearCombination ℝ (fun x : K => feature (t • x.val))
def form (B : K → K → ℝ) : Atom K →ₗ[ℝ] Atom K →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ (fun x => Finsupp.linearCombination ℝ (B x))
def distanceForm (K : Set (V d)) := form (fun x y : K => dist x.val y.val)
def exponentialForm (K : Set (V d)) (t : ℝ) := form (fun x y : K => exp (-(t*dist x.val y.val)))
def bundle {ι : Type*} [Fintype ι] (p : ι → K) (a : ι → ℝ) : Atom K :=
  ∑ i, Finsupp.single (p i) (a i)
theorem mass_bundle {ι : Type*} [Fintype ι] (p : ι→K) (a : ι→ℝ) :
    mass K (bundle p a)=∑ i,a i := by simp [mass,bundle]
theorem form_bundle {ι : Type*} [Fintype ι] {κ : Type*} [Fintype κ]
    (B : K→K→ℝ) (p : ι→K) (a : ι→ℝ) (q : κ→K) (b : κ→ℝ) :
    form B (bundle p a) (bundle q b)=∑ i,∑ j,a i*b j*B (p i) (q j) := by
  simp only [form,bundle,map_sum,Finsupp.linearCombination_single,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul,mul_assoc]
  rw [Finset.sum_comm]
theorem bundle_exists (c : Atom K) :
    ∃ (n : ℕ) (p : Fin n→K) (a : Fin n→ℝ),c=bundle p a := by
  classical
  let e := (Fintype.equivFin c.support).symm
  refine ⟨_,fun i => (e i).val,fun i => c (e i).val,?_⟩
  unfold bundle
  rw [e.sum_comp (fun i : c.support => Finsupp.single i.val (c i.val))]
  rw [←Finset.attach_eq_univ,c.support.sum_attach (fun i => Finsupp.single i (c i))]
  exact (Finsupp.sum_single c).symm

theorem field_bundle {ι : Type*} [Fintype ι] (t : ℝ) (p : ι→K) (a : ι→ℝ) :
    field K t (bundle p a)=∑ i,a i • feature (t • (p i).val) := by simp [field,bundle]
theorem field_pair {t : ℝ} (ht : 0≤t) (c b : Atom K) :
    inner ℝ (field K t c) (field K t b)=exponentialForm K t c b := by
  obtain ⟨n,p,a,rfl⟩ := bundle_exists c
  obtain ⟨m,q,s,rfl⟩ := bundle_exists b
  rw [field_bundle,field_bundle,exponentialForm,form_bundle]
  simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,feature_inner,
    dist_smul₀,Real.norm_eq_abs,abs_of_nonneg ht,mul_assoc]
  rw [Finset.sum_comm];simp_rw [mul_left_comm]

theorem exponential_zero (c : Atom K) : exponentialForm K 0 c c=(mass K c)^2 := by
  obtain ⟨n,p,a,rfl⟩ := bundle_exists c
  rw [exponentialForm,form_bundle,mass_bundle]
  simp [pow_two,Finset.sum_mul,Finset.mul_sum];rw [Finset.sum_comm]

theorem exponential_derivative (c : Atom K) : HasDerivAt (fun t => exponentialForm K t c c)
    (-(distanceForm K c c)) 0 := by
  obtain ⟨n,p,a,rfl⟩ := bundle_exists c
  simp only [exponentialForm,distanceForm,form_bundle]
  have L (i j : Fin n) := (((hasDerivAt_id (0:ℝ)).mul_const (dist (p i).val (p j).val)).neg.exp).const_mul (a i*a j)
  simpa only [Pi.neg_apply,Pi.mul_apply,id_eq,zero_mul,neg_zero,Real.exp_zero,one_mul,
    mul_one,mul_neg,Finset.sum_neg_distrib] using
    HasDerivAt.fun_sum (u:=univ) (fun i _ => HasDerivAt.fun_sum (u:=univ) (fun j _ => L i j))

def transform {ι : Type*} [Fintype ι] (p : ι→V d) (a : ι→ℝ) (ξ : V d) :=
  ∑ i,(a i : ℂ)*phase (p i) ξ

theorem fourier_atomic {ι : Type*} [Fintype ι] {t : ℝ} (ht : 0<t) (p : ι→V d) (a : ι→ℝ) :
    (∫ ξ, density t ξ*‖transform p a ξ‖^2)=∑ i,∑ j,a i*a j*exp (-(t*dist (p i) (p j))) := by
  let g (i j : ι) (ξ : V d) := ((a i*a j:ℝ):ℂ)*((density t ξ:ℂ)*phase (p i-p j) ξ)
  have gi (i j : ι) : Integrable (g i j) := by
    apply Integrable.const_mul
    apply (density_integrable ht).norm.mono' (by unfold density;fun_prop)
    filter_upwards with ξ
    simp [norm_mul,phase_norm]
  have expansion (ξ : V d) : ((density t ξ*‖transform p a ξ‖^2:ℝ):ℂ) =
      ∑ i, ∑ j,g i j ξ := by
    simp only [Complex.ofReal_mul,Complex.sq_norm,
      Complex.normSq_eq_conj_mul_self,transform,map_sum,map_mul,Complex.conj_ofReal,
      Finset.sum_mul,Finset.mul_sum,g,phase_sub]
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _
    push_cast;ring
  apply Complex.ofReal_injective
  rw [←integral_complex_ofReal]
  simp_rw [expansion]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => gi i j))]
  simp_rw [integral_finsetSum _ (fun j _ => gi _ j)]
  simp only [g,integral_const_mul,density_kernel ht,dist_eq_norm]
  push_cast
  rfl
end MicroscopicWeight
end

section
namespace MicroscopicWeight
open BoxFourier MeasureTheory Finset Set Filter Real
open scoped Topology RealInnerProductSpace
variable {d : ℕ} {K : Set (V d)}

theorem transform_integrable {ι : Type*} [Fintype ι] {t : ℝ} (ht : 0<t) (p : ι→V d) (a : ι→ℝ) :
    Integrable (fun ξ => density t ξ*‖transform p a ξ‖^2) := by
  let M := ∑ i, |a i|
  have bound (ξ : V d) : ‖transform p a ξ‖ ≤ M := by
    simpa [transform,M,norm_mul,phase_norm,Real.norm_eq_abs] using
      norm_sum_le (univ : Finset ι) (fun i => (a i : ℂ)*phase (p i) ξ)
  apply ((density_integrable ht).mul_const (M^2)).mono' (by unfold density transform;fun_prop)
  filter_upwards with ξ
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (density_pos ht _).le (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (bound ξ) 2) (density_pos ht ξ).le

theorem scale_bounds {t : ℝ} (ht : 0<t) (ht1 : t≤1) (c : Atom K) :
    t*‖field K 1 c‖^2 ≤ ‖field K t c‖^2 ∧
      ‖field K t c‖^2 ≤ (t^d)⁻¹*‖field K 1 c‖^2 := by
  obtain ⟨n,p,a,rfl⟩ := bundle_exists c
  have eq {s : ℝ} (hs : 0<s) : ‖field K s (bundle p a)‖^2=
      ∫ ξ,density s ξ*‖transform (fun i=> (p i).val) a ξ‖^2 := by
    rw [←real_inner_self_eq_norm_sq,field_pair hs.le,exponentialForm,form_bundle,
      fourier_atomic hs]
  rw [eq ht,eq zero_lt_one,←integral_const_mul,←integral_const_mul]
  constructor
  · apply integral_mono ((transform_integrable zero_lt_one _ _).const_mul _) (transform_integrable ht _ _)
    intro ξ
    dsimp only
    rw [←mul_assoc,density_one]
    exact mul_le_mul_of_nonneg_right (density_ge ht ht1 ξ) (sq_nonneg _)
  · apply integral_mono (transform_integrable ht _ _) ((transform_integrable zero_lt_one _ _).const_mul _)
    intro ξ
    dsimp only
    rw [←mul_assoc,density_one]
    exact mul_le_mul_of_nonneg_right (density_le ht ht1 ξ) (sq_nonneg _)

theorem infinitesimal_coercive (c : Atom K) (hm : mass K c=0) :
    ‖field K 1 c‖^2 ≤ -distanceForm K c c := by
  have h := (exponential_derivative c).tendsto_slope_zero_right
  have h0 : exponentialForm K 0 c c=0 := by rw [exponential_zero,hm]; norm_num
  have limit : Tendsto (fun t : ℝ => exponentialForm K t c c/t) (𝓝[>] 0) (𝓝 (-(distanceForm K c c))) := by
    simpa [h0,div_eq_mul_inv,mul_comm] using h
  apply ge_of_tendsto limit
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))]
    with t (ht : 0<t) (small : t<1)
  apply (le_div_iff₀ ht).2
  rw [←field_pair ht.le,real_inner_self_eq_norm_sq,mul_comm]
  exact (scale_bounds ht small.le c).1

theorem energies_atomic :
    FirstMagnitude.energies K = {q | ∃ c : Atom K,mass K c=1 ∧ q=distanceForm K c c} := by
  ext q
  constructor
  · rintro ⟨n,p,a,hp,ha,rfl⟩
    let P (i : Fin n) : K := ⟨p i,hp i⟩
    exact ⟨bundle P a,(mass_bundle P a).trans ha,(form_bundle (fun x y : K => dist x.val y.val) P a P a).symm⟩
  · rintro ⟨c,hm,rfl⟩
    obtain ⟨n,p,a,rfl⟩ := bundle_exists c
    exact ⟨n,fun i => (p i).val,a,fun i => (p i).property,(mass_bundle p a).symm.trans hm,form_bundle (fun x y : K => dist x.val y.val) p a p a⟩

theorem compact_energy_bound (hc : IsCompact K) (hn : K.Nonempty) :
    ∃ C,FirstMagnitude.energyBound K C := by
  cases d with
  | zero =>
    refine ⟨0,fun n p a _ => ?_⟩
    have eq (i j : Fin n) : dist (p i) (p j)=0 := dist_eq_zero.mpr (Subsingleton.elim _ _)
    simp [FirstMagnitude.energy,eq]
  | succ n =>
    let e : ChordalEquilibrium.Sphere (Fin (n+1)) :=
      ⟨EuclideanSpace.single 0 1,by simp [Metric.mem_sphere,EuclideanSpace.single,PiLp.norm_single]⟩
    exact ⟨_,FirstMagnitude.general_width_bound hc hn e⟩

theorem compact_energy_bdd (hc : IsCompact K) (hn : K.Nonempty) : BddAbove (FirstMagnitude.energies K) := by
  obtain ⟨C,b⟩ := compact_energy_bound hc hn
  refine ⟨C,?_⟩
  rintro _ ⟨n,p,a,hp,ha,rfl⟩
  simpa [ha] using b n p a hp

theorem distance_le_max (hc : IsCompact K) (hn : K.Nonempty) {c : Atom K} (hm : mass K c=1) :
    distanceForm K c c ≤ FirstMagnitude.maxEnergy K :=
  le_csSup (compact_energy_bdd hc hn) (energies_atomic.symm ▸ ⟨c,hm,rfl⟩)

theorem atomic_distance_bound (hc : IsCompact K) (hn : K.Nonempty)
    (c b : Atom K) (mc : mass K c=1) (mb : mass K b=1) :
    dist (field K 1 c) (field K 1 b)^2 ≤
      4*FirstMagnitude.maxEnergy K-2*distanceForm K c c-2*distanceForm K b b := by
  have z := infinitesimal_coercive (c-b) (by simp [mc,mb])
  have l := distance_le_max hc hn (c:=(1/2:ℝ) • (c+b)) (by simp [mc,mb];norm_num)
  rw [dist_eq_norm]
  simp only [map_smul,map_add,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul] at l
  simp only [map_sub,LinearMap.sub_apply] at z
  linarith

end MicroscopicWeight
end

section
namespace MicroscopicWeight
open BoxFourier MeasureTheory Set Real Finset Topology Filter
open scoped FourierTransform SchwartzMap RealInnerProductSpace
variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem isolate_site (p : ι→V d) (hp : Function.Injective p) (i : ι) :
    ∃ v : H d,∀ j,inner ℝ v (feature (p j))=if j=i then 1 else 0 := by
  let S := (univ.erase i).image p
  have off : p i∉S := by
    rintro hi
    obtain ⟨j,hj,eq⟩ := mem_image.mp hi
    exact (mem_erase.mp hj).1 (hp eq)
  have openS := S.finite_toSet.isClosed.isOpen_compl
  obtain ⟨r,rp,ball⟩ := Metric.isOpen_iff.mp openS (p i) off
  let b : ContDiffBump (p i) := ⟨r/2,r,by positivity,by linarith⟩
  let g : SchwartzMap (V d) ℂ := (b.hasCompactSupport.comp_left (g:=Complex.ofRealCLM) rfl).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)
  let f := 𝓕 g
  let h := schwartz_spectrum f
  refine ⟨h.toLp _,fun j=>?_⟩
  rw [vec_eval f.integrable h]
  have inv := g.continuous.fourierInv_fourier_eq g.integrable f.integrable
  rw [show 𝓕⁻ (f : V d→ℂ) (p j)=g (p j) from congrFun inv _]
  change b (p j)=_
  by_cases hji : j=i
  · subst j;rw [if_pos rfl];exact b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  · rw [if_neg hji]; apply b.zero_of_le_dist
    apply le_of_not_gt;intro hdist
    exact (ball hdist) (mem_image.mpr ⟨j,mem_erase.mpr ⟨hji,mem_univ _⟩,rfl⟩)

theorem field_injective {K : Set (V d)} : Function.Injective (field K 1) := by
  classical
  apply (injective_iff_map_eq_zero _).2
  intro c hc
  let e := (Fintype.equivFin c.support).symm
  have bundle_eq : c = bundle (fun i => (e i).val) (fun i => c (e i).val) := by
    unfold bundle
    rw [e.sum_comp (fun i : c.support => Finsupp.single i.val (c i.val)),←Finset.attach_eq_univ,
      c.support.sum_attach (fun i => Finsupp.single i (c i))]
    exact (Finsupp.sum_single c).symm
  have pinj : Function.Injective (fun i => ((e i).val:K).val) := fun i j eq =>
    e.injective (Subtype.ext (Subtype.ext eq))
  ext x
  by_cases hx : x∈c.support
  · let i := e.symm (⟨x,hx⟩ : c.support)
    obtain ⟨v,test⟩ := isolate_site _ pinj i
    have h := congrArg (fun w : H d=>inner ℝ v w) hc
    rw [bundle_eq,field_bundle] at h
    simp only [inner_sum,real_inner_smul_right,one_smul,test,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq',mem_univ,ite_true,inner_zero_right] at h
    simpa [i] using h
  · exact Finsupp.notMem_support_iff.mp hx

theorem strictly_negative {K : Set (V d)} {c : Atom K} (hc : c≠0) (mc : mass K c=0) :
    distanceForm K c c<0 := by
  have h := infinitesimal_coercive c mc
  have ne : field K 1 c≠0 := by simpa only [←LinearMap.map_zero (field K 1)] using field_injective.ne hc
  linarith [sq_pos_of_pos (norm_pos_iff.mpr ne)]

end MicroscopicWeight
end

section
namespace EuclideanMeromorphic
open BoxFourier MicroscopicWeight MeasureTheory Set Filter Finset Real Matrix
open scoped Topology RealInnerProductSpace
variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
def realKernel (p : ι→V d) (t : ℝ) : Matrix ι ι ℝ := .of fun i j=>exp (-(t*dist (p i) (p j)))
def distances (p : ι→V d) : Matrix ι ι ℝ := .of fun i j=>dist (p i) (p j)
def realSystem (p : ι→V d) (o : ι) (t : ℝ) : Matrix ι ι ℝ := .of fun i j=>
  if i=o then realKernel p t o j else if t=0 then distances p o j-distances p i j else
    (realKernel p t i j-realKernel p t o j)/t
def sites (p : ι→V d) (i : ι) : Set.range p := ⟨p i,⟨i,rfl⟩⟩
theorem bundle_at (p : ι→V d) (hp : Function.Injective p) (a : ι→ℝ) (i : ι) :
    bundle (sites p) a (sites p i)=a i := by
  have inj : Function.Injective (sites p) := fun j k eq=>hp (congrArg Subtype.val eq)
  simp [bundle,Finsupp.finsetSum_apply,Finsupp.single_apply,inj.eq_iff]

theorem zero_system_kernel {p : ι→V d} (hp : Function.Injective p) (o : ι)
    (x : ι→ℝ) (hx : realSystem p o 0 *ᵥ x=0) : x=0 := by
  have row (i : ι) := congrFun hx i
  have m : (∑ j,x j)=0 := by simpa [realSystem,realKernel,Matrix.mulVec,dotProduct] using row o
  let b := (distances p *ᵥ x) o
  have constant (i : ι) : (distances p *ᵥ x) i=b := by
    by_cases eq : i=o
    · subst i;rfl
    · have e := row i
      simp only [realSystem,Matrix.mulVec,dotProduct,Matrix.of_apply,if_neg eq,ite_true,ite_false,Pi.zero_apply,
        sub_mul,Finset.sum_sub_distrib,sub_eq_zero] at e
      exact e.symm
  let c := bundle (sites p) x
  have z : mass _ c=0 := (mass_bundle _ _).trans m
  have dc : distanceForm _ c c=0 := by
    rw [distanceForm,form_bundle]
    change (∑ i,∑ j,x i*x j*dist (p i) (p j))=0
    calc
      _ = ∑ i,x i*(distances p *ᵥ x) i := by
        simp only [distances,Matrix.mulVec,dotProduct,Matrix.of_apply,Finset.mul_sum]
        apply sum_congr rfl;intro i _;apply sum_congr rfl;intros;ring
      _ = 0 := by simp_rw [constant,←Finset.sum_mul,m,zero_mul]
  have cz : c=0 := by
    by_contra! ne
    exact (strictly_negative ne z).ne dc
  funext i
  have e := congrArg (fun v : Atom (Set.range p)=>v (sites p i)) cz
  simpa [c,bundle_at p hp] using e

theorem positive_kernel {p : ι→V d} (hp : Function.Injective p) {t : ℝ} (ht : 0<t)
    (x : ι→ℝ) (hx : realKernel p t *ᵥ x=0) : x=0 := by
  let F := ∑ i,x i • feature (t • p i)
  have e : ‖F‖^2= x ⬝ᵥ (realKernel p t *ᵥ x) := by
    rw [←real_inner_self_eq_norm_sq]
    simp only [F,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,feature_inner,
      dist_smul₀,Real.norm_eq_abs,abs_of_pos ht,realKernel,Matrix.mulVec,dotProduct,Matrix.of_apply,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
  have z : F=0 := by rw [hx,dotProduct_zero] at e;exact norm_eq_zero.mp (by nlinarith [norm_nonneg F])
  have inj : Function.Injective (fun i=>t • p i) := fun i j eq=>hp ((smul_right_injective _ ht.ne') eq)
  funext i
  obtain ⟨v,test⟩ := isolate_site _ inj i
  have h := congrArg (fun w : H d=>inner ℝ v w) z
  simpa only [F,inner_sum,real_inner_smul_right,test,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,inner_zero_right,Pi.zero_apply] using h

theorem positive_system_rows (p : ι→V d) (o : ι) {t : ℝ} (ht : 0<t) (x : ι→ℝ) (c : ℝ) :
    realSystem p o t *ᵥ x = Pi.single o c ↔ realKernel p t *ᵥ x=fun _=>c := by
  have base : (realSystem p o t *ᵥ x) o=(realKernel p t *ᵥ x) o := by
    simp [realSystem,Matrix.mulVec,dotProduct]
  have row (i : ι) (hi : i≠o) : (realSystem p o t *ᵥ x) i=
      ((realKernel p t *ᵥ x) i-(realKernel p t *ᵥ x) o)/t := by
    change (∑ j,realSystem p o t i j*x j)=(_-_)/t
    simp only [realSystem,Matrix.of_apply,if_neg hi,if_neg ht.ne',ite_false,div_mul_eq_mul_div,
      ←Finset.sum_div,sub_mul,Finset.sum_sub_distrib]
    rfl
  constructor
  · intro H; funext i
    have h0 : (realKernel p t *ᵥ x) o=c := by simpa only [base,Pi.single_eq_same] using congrFun H o
    by_cases eq : i=o
    · simpa [eq] using h0
    · have h := congrFun H i
      rw [row i eq,Pi.single_eq_of_ne eq,div_eq_zero_iff] at h
      exact (sub_eq_zero.mp (h.resolve_right ht.ne')).trans h0
  · intro H;funext i
    by_cases eq : i=o
    · subst i;rw [base,Pi.single_eq_same];exact congrFun H o
    · rw [row i eq,Pi.single_eq_of_ne eq,H,sub_self,zero_div]

theorem system_det_nonzero {p : ι→V d} (hp : Function.Injective p) (o : ι) {t : ℝ} (ht : 0≤t) :
    (realSystem p o t).det≠0 := by
  apply IsUnit.ne_zero
  apply (Matrix.isUnit_iff_isUnit_det _).1
  apply Matrix.mulVec_injective_iff_isUnit.1
  intro x y h
  have z : realSystem p o t *ᵥ (x-y)=0 := by rw [Matrix.mulVec_sub,h,sub_self]
  apply sub_eq_zero.mp
  rcases ht.eq_or_lt with eq|pos
  · subst t;exact zero_system_kernel hp o _ z
  · apply positive_kernel hp pos
    apply (positive_system_rows p o pos (x-y) 0).1
    simpa using z
end EuclideanMeromorphic
end

section
namespace EuclideanMeromorphic
open BoxFourier MicroscopicWeight MeasureTheory Set Filter Finset Matrix Complex
open scoped Topology RealInnerProductSpace
variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
def entry (p : ι→V d) (i j : ι) (z : ℂ) : ℂ := exp (-(z*(dist (p i) (p j):ℝ)))
def system (p : ι→V d) (o : ι) (z : ℂ) : Matrix ι ι ℂ := Matrix.of fun i j=>
  if i=o then entry p o j z else dslope (fun u=>entry p i j u-entry p o j u) 0 z
def weights (p : ι→V d) (o : ι) (z : ℂ) (i : ι) : ℂ :=
  (system p o z).cramer (Pi.single o 1) i/(system p o z).det
def massFunction (p : ι→V d) (o : ι) (z : ℂ) := ∑ i,weights p o z i
def weightingFunction (p : ι→V d) (o : ι) (z : ℂ) : H d := ∑ i,weights p o z i • feature (p i)
def realWeights (p : ι→V d) (o : ι) (t : ℝ) (i : ι) : ℝ :=
  (realSystem p o t).cramer (Pi.single o 1) i/(realSystem p o t).det

theorem entry_differentiable (p : ι→V d) (i j : ι) : Differentiable ℂ (entry p i j) := by
  unfold entry;fun_prop
theorem system_analytic (p : ι→V d) (o i j : ι) (z : ℂ) :
    AnalyticAt ℂ (fun u=>system p o u i j) z := by
  by_cases eq : i=o
  · subst i;simp only [system,Matrix.of_apply,if_pos rfl]
    exact (entry_differentiable p _ _).analyticAt _
  · simp only [system,Matrix.of_apply,if_neg eq]
    have h := (Complex.differentiableOn_dslope (s:=Set.univ) (c:=(0:ℂ)) univ_mem).2
      ((entry_differentiable p i j).sub (entry_differentiable p o j)).differentiableOn
    exact (differentiableOn_univ.mp h).analyticAt _
theorem det_analytic (A : ℂ→Matrix ι ι ℂ) {z : ℂ}
    (h : ∀ i j,AnalyticAt ℂ (fun u=>A u i j) z) :
    AnalyticAt ℂ (fun u=>(A u).det) z := by
  simp only [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ (fun i _=>h _ _))
theorem numerator_analytic (p : ι→V d) (o i : ι) (z : ℂ) :
    AnalyticAt ℂ (fun u=>(system p o u).cramer (Pi.single o 1) i) z := by
  simp only [Matrix.cramer_apply]
  apply det_analytic; intro j k
  by_cases eq : k=i
  · subst k;simp [Matrix.updateCol_self];fun_prop
  · simpa only [Matrix.updateCol_ne eq] using system_analytic p o j k z

theorem real_system_eq (p : ι→V d) (o : ι) (t : ℝ) :
    system p o t = (realSystem p o t).map Complex.ofRealHom := by
  ext i j
  by_cases eq : i=o
  · subst i;simp [system,realSystem,entry,realKernel,Complex.ofReal_exp]
  · simp only [system,realSystem,Matrix.map_apply,Matrix.of_apply,if_neg eq,Complex.ofRealHom_eq_coe]
    by_cases z : t=0
    · subst t
      have D (i j : ι) : HasDerivAt (entry p i j) (-(dist (p i) (p j):ℂ)) 0 := by
        unfold entry
        simpa using (((hasDerivAt_id (0:ℂ)).mul_const ((dist (p i) (p j):ℝ):ℂ)).neg).cexp
      rw [Complex.ofReal_zero,dslope_same,if_pos rfl]
      change deriv (entry p i j - entry p o j) 0 = ↑(dist (p o) (p j)-dist (p i) (p j))
      rw [((D i j).sub (D o j)).deriv]; push_cast; ring
    · rw [dslope_of_ne _ (by exact_mod_cast z),slope_def_module]
      simp [z,entry,realKernel,Complex.ofReal_exp,div_eq_inv_mul]
theorem real_det_eq (p : ι→V d) (o : ι) (t : ℝ) :
    (system p o t).det=((realSystem p o t).det:ℂ) := by
  rw [real_system_eq]
  exact (Complex.ofRealHom.map_det _).symm
theorem real_weights_eq (p : ι→V d) (o : ι) (t : ℝ) (i : ι) :
    weights p o t i=((realWeights p o t i):ℂ) := by
  rw [weights,realWeights,Complex.ofReal_div,real_det_eq,Matrix.cramer_apply,Matrix.cramer_apply,
    real_system_eq]
  congr 1
  rw [show (((realSystem p o t).updateCol i (Pi.single o 1)).det:ℂ)=
    ((((realSystem p o t).updateCol i (Pi.single o 1)).map Complex.ofRealHom).det) from
      Complex.ofRealHom.map_det _]
  congr 1;ext j k
  by_cases eq : k=i
  · subst k;simp [Matrix.updateCol_self,Pi.single_apply]
  · simp [Matrix.updateCol_ne eq]

theorem continuation (p : ι→V d) (hp : Function.Injective p) (o : ι) :
    Meromorphic (massFunction p o) ∧ Meromorphic (weightingFunction p o) ∧
      AnalyticAt ℂ (massFunction p o) 0 ∧ AnalyticAt ℂ (weightingFunction p o) 0 := by
  have mh (i : ι) (z : ℂ) : MeromorphicAt (fun u=>weights p o u i) z :=
    (numerator_analytic p o i z).meromorphicAt.div (det_analytic _ (fun j k=>system_analytic p o j k z)).meromorphicAt
  have ne : (system p o 0).det≠0 := by
    have hz := real_det_eq p o 0
    rw [Complex.ofReal_zero] at hz
    rw [hz];exact_mod_cast system_det_nonzero hp o (le_refl (0:ℝ))
  have ah (i : ι) : AnalyticAt ℂ (fun u=>weights p o u i) 0 :=
    (numerator_analytic p o i 0).div (det_analytic _ (fun j k=>system_analytic p o j k 0)) ne
  refine ⟨fun z=>?_,fun z=>?_,?_,?_⟩
  · exact MeromorphicAt.fun_sum (fun i _=>mh i z)
  · exact MeromorphicAt.fun_sum (fun i _=>(mh i z).smul analyticAt_const.meromorphicAt)
  · exact Finset.analyticAt_fun_sum _ (fun i _=>ah i)
  · exact Finset.analyticAt_fun_sum _ (fun i _=>(ah i).smul analyticAt_const)

theorem real_rows (p : ι→V d) (hp : Function.Injective p) (o : ι) {t : ℝ} (ht : 0≤t) :
    (realSystem p o t) *ᵥ realWeights p o t=Pi.single o 1 := by
  let A := realSystem p o t
  have ne := system_det_nonzero hp o ht
  funext i
  have e := congrFun (A.mulVec_cramer (Pi.single o (1:ℝ))) i
  change (∑ j,A i j*(A.cramer (Pi.single o 1) j/A.det))=_
  simp only [←mul_div_assoc,←Finset.sum_div]
  rw [div_eq_iff ne]
  simpa only [Matrix.mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,mul_comm (Pi.single ..)] using e

theorem mass_zero (p : ι→V d) (hp : Function.Injective p) (o : ι) : massFunction p o 0=1 := by
  have S := congrFun (real_rows p hp o (le_refl (0:ℝ))) o
  simp [realSystem,realKernel,Matrix.mulVec,dotProduct] at S
  change (∑ i,weights p o ((0:ℝ):ℂ) i)=1
  simp only [real_weights_eq,←Complex.ofReal_sum,S,Complex.ofReal_one]

end EuclideanMeromorphic
end

section
namespace MicroscopicWeight
open BoxFourier MeasureTheory Set Filter Real Finset
open scoped Topology RealInnerProductSpace
variable {d : ℕ} {K : Set (V d)}

def unitFields (K : Set (V d)) (t : ℝ) : Set (H d) := field K t '' {c | mass K c=1}
def fixedSupport (K : Set (V d)) : Submodule ℝ (H d) := (field K 1).range.topologicalClosure

theorem maximizing_sequence (hc : IsCompact K) (hn : K.Nonempty) :
    ∃ c : ℕ → Atom K, (∀ n,mass K (c n)=1) ∧
      Tendsto (fun n => distanceForm K (c n) (c n)) atTop (𝓝 (FirstMagnitude.maxEnergy K)) := by
  obtain ⟨u,_,lim,mem⟩ := exists_seq_tendsto_sSup ⟨0,FirstMagnitude.zero_mem_energies hn⟩ (compact_energy_bdd hc hn)
  simp_rw [energies_atomic] at mem
  choose c hm eq using mem
  exact ⟨c,hm,lim.congr eq⟩

theorem mass_eval {v : H d} (hv : interpolate feature K v) (c : Atom K) :
    inner ℝ v (field K 1 c) = mass K c := by
  obtain ⟨n,p,a,rfl⟩ := bundle_exists c
  rw [field_bundle,mass_bundle]
  simp only [inner_sum,one_smul,real_inner_smul_right,fun i => hv _ (p i).property,mul_one]

theorem closure_mass {v h : H d} (hv : interpolate feature K v) (mem : h∈closure (unitFields K 1)) :
    inner ℝ v h=1 := by
  apply (closure_minimal (t:={u | inner ℝ v u=1}) _ (isClosed_eq (by fun_prop) continuous_const)) mem
  rintro _ ⟨c,hc,rfl⟩
  exact (mass_eval hv c).trans hc

theorem closure_support {h : H d} (mem : h∈closure (unitFields K 1)) : h∈fixedSupport K := by
  apply (closure_mono (t:=((field K 1).range : Set (H d))) _) mem
  rintro _ ⟨c,_,rfl⟩
  exact ⟨c,rfl⟩

/-- All finite signed mass-one sequences whose distance energies approach their supremum
have the same norm limit in the fixed Fourier realization of H^{-(d+1)/2}. -/
theorem maximizing_limit (hc : IsCompact K) (hn : K.Nonempty) :
    ∃! u : H d, u∈closure (unitFields K 1) ∧
      ∀ c : ℕ → Atom K, (∀ n,mass K (c n)=1) →
        Tendsto (fun n => distanceForm K (c n) (c n)) atTop (𝓝 (FirstMagnitude.maxEnergy K)) →
        Tendsto (fun n => field K 1 (c n)) atTop (𝓝 u) := by
  obtain ⟨c,mc,lim⟩ := maximizing_sequence hc hn
  let M := FirstMagnitude.maxEnergy K
  let D (n : ℕ) := distanceForm K (c n) (c n)
  have cauchy : CauchySeq (fun n => field K 1 (c n)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hp
    obtain ⟨N,hN⟩ := eventually_atTop.mp (lim.eventually_const_lt (show M-ε^2/4<M by nlinarith [sq_pos_of_pos hp]))
    refine ⟨N,fun m hm n hn' => ?_⟩
    have h := atomic_distance_bound hc hn _ _ (mc m) (mc n)
    have L := hN m hm
    have R := hN n hn'
    change M-ε^2/4 < D m at L
    change M-ε^2/4 < D n at R
    change _ ≤ 4*M-2*D m-2*D n at h
    nlinarith [show 0≤dist (field K 1 (c m)) (field K 1 (c n)) from dist_nonneg]
  obtain ⟨u,lu⟩ := cauchySeq_tendsto_of_complete cauchy
  have mem : u∈closure (unitFields K 1) := mem_closure_iff_seq_limit.mpr
    ⟨_,fun n => ⟨c n,mc n,rfl⟩,lu⟩
  have control (b : Atom K) (mb : mass K b=1) :
      dist (field K 1 b) u^2 ≤ 2*M-2*distanceForm K b b := by
    have H := le_of_tendsto_of_tendsto' ((tendsto_const_nhds.dist lu).pow 2)
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => 4*M-2*distanceForm K b b) atTop _).sub (lim.const_mul 2))
      (fun n => atomic_distance_bound hc hn b _ mb (mc n))
    linarith only [H]
  refine ⟨u,⟨mem,?_⟩,?_⟩
  · intro b mb limit
    apply Metric.tendsto_nhds.mpr
    intro ε hp
    filter_upwards [limit.eventually_const_lt (show M-ε^2/2<M by nlinarith [sq_pos_of_pos hp])] with n h
    have B := control _ (mb n)
    nlinarith [show 0≤dist (field K 1 (b n)) u from dist_nonneg]
  · rintro v ⟨_,prop⟩
    exact tendsto_nhds_unique (prop c mc lim) lu

end MicroscopicWeight
end

section
namespace MicroscopicWeight
open BoxFourier MeasureTheory Set Filter Real Finset
open scoped Topology RealInnerProductSpace
variable {d : ℕ} {K : Set (V d)}

def zeroDirections (K : Set (V d)) (t : ℝ) : Submodule ℝ (H d) :=
  ((mass K).ker.map (field K t)).topologicalClosure
def unitAtom (a : K) : Atom K := Finsupp.single a 1
@[simp] theorem mass_unit (x : K) : mass K (unitAtom x)=1 := by simp [mass,unitAtom]
@[simp] theorem field_unit (x : K) (t : ℝ) : field K t (unitAtom x)=feature (t • x.val) := by simp [field,unitAtom]
theorem direction_mem {c : Atom K} (hm : mass K c=0) (t : ℝ) : field K t c∈zeroDirections K t :=
  Submodule.le_topologicalClosure _ ⟨c,hm,rfl⟩

theorem normalized_minimizer (a : K) (t : ℝ) :
    ∃ q : H d, q∈closure (unitFields K t) ∧
      ∀ c : Atom K, mass K c=1 →
        inner ℝ q (field K t c)=‖q‖^2 ∧
        ‖field K t c-q‖^2=‖field K t c‖^2-‖q‖^2 := by
  let P := (mass K).ker.map (field K t)
  let Z := P.topologicalClosure
  have : CompleteSpace Z := P.isClosed_topologicalClosure.completeSpace_coe
  let p := field K t (unitAtom a)
  let z := Z.starProjection p
  let q := p-z
  have mz : z∈Z := Z.starProjection_apply_mem _
  have perp : q∈Zᗮ := Z.sub_starProjection_mem_orthogonal p
  have mem : q∈closure (unitFields K t) := by
    obtain ⟨s,ms,ls⟩ := mem_closure_iff_seq_limit.mp (show z∈closure (P : Set (H d)) from mz)
    refine mem_closure_iff_seq_limit.mpr ⟨fun n => p-s n,fun n => ?_,tendsto_const_nhds.sub ls⟩
    obtain ⟨c,mc,eq⟩ := ms n
    refine ⟨unitAtom a-c,?_,?_⟩
    · have h : mass K c=0 := mc
      simp [h]
    · simp only [map_sub,eq,p]
  refine ⟨q,mem,fun c mc => ?_⟩
  have mc' := direction_mem (K:=K) (c:=c-unitAtom a) (by simp [mc]) t
  change _∈Z at mc'
  have diff : field K t c-q ∈ Z := by
    convert Z.add_mem mc' mz using 1
    simp only [map_sub,p,q]; abel
  have orth := perp _ diff
  rw [real_inner_comm,inner_sub_right,real_inner_self_eq_norm_sq,sub_eq_zero] at orth
  refine ⟨orth,?_⟩
  rw [norm_sub_sq_real,real_inner_comm,orth];ring

theorem ratios_bdd (hc : IsCompact K) (hn : K.Nonempty) {t : ℝ} (ht : 0≤t) :
    BddAbove (FirstMagnitude.ratios K t) := by
  obtain ⟨C,hC⟩ := compact_energy_bound hc hn
  refine ⟨exp (t*C),?_⟩
  rintro r (rfl|⟨n,p,a,hp,hm,he,rfl⟩)
  · exact (exp_pos _).le
  · have h := FirstMagnitude.exponential_bound hC ht p a hp
    rw [hm,one_pow] at h
    rwa [inv_eq_one_div,div_le_iff₀ he]

theorem atomic_exp_pos (hc : IsCompact K) (hn : K.Nonempty) {t : ℝ} (ht : 0≤t)
    (c : Atom K) (mc : mass K c=1) : 0<exponentialForm K t c c := by
  obtain ⟨n,p,a,rfl⟩ := bundle_exists c
  have ⟨C,hC⟩ := compact_energy_bound hc hn
  have eq := FirstMagnitude.exponential_bound hC ht (fun i=> (p i).val) a (fun i=>(p i).property)
  rw [mass_bundle] at mc
  rw [mc,one_pow] at eq
  rw [exponentialForm,form_bundle]
  exact pos_of_mul_pos_right (zero_lt_one.trans_le eq) (exp_pos _).le

theorem reciprocal_test (hc : IsCompact K) (hn : K.Nonempty) {t : ℝ} (ht : 0≤t)
    (c : Atom K) (mc : mass K c=1) : (exponentialForm K t c c)⁻¹ ∈ FirstMagnitude.ratios K t := by
  have pos := atomic_exp_pos hc hn ht c mc
  obtain ⟨n,p,a,rfl⟩ := bundle_exists c
  rw [mass_bundle] at mc
  simp only [exponentialForm,form_bundle] at pos ⊢
  exact Or.inr ⟨n,fun i => (p i).val,a,fun i => (p i).property,mc,pos,rfl⟩

theorem minimized_magnitude (hc : IsCompact K) (hn : K.Nonempty) {t : ℝ} (ht : 0≤t)
    {q : H d} (mem : q∈closure (unitFields K t))
    (opt : ∀ c : Atom K,mass K c=1 →
      inner ℝ q (field K t c)=‖q‖^2 ∧ ‖field K t c-q‖^2=‖field K t c‖^2-‖q‖^2) :
    0<‖q‖^2 ∧ FirstMagnitude.magnitude K t=(‖q‖^2)⁻¹ := by
  obtain ⟨s,ms,ls⟩ := mem_closure_iff_seq_limit.mp mem
  choose c mc eq using ms
  have hE (n : ℕ) : exponentialForm K t (c n) (c n)=‖s n‖^2 := by
    rw [←field_pair ht,real_inner_self_eq_norm_sq,eq]
  have upperBound := ratios_bdd hc hn ht
  obtain ⟨B,hB⟩ := upperBound
  have low (n : ℕ) : 1≤B*‖s n‖^2 := by
    have h := hB (reciprocal_test hc hn ht _ (mc n))
    rw [←one_div,hE] at h
    exact (div_le_iff₀ ((hE n).symm ▸ atomic_exp_pos hc hn ht _ (mc n))).1 h
  have l := ge_of_tendsto' ((ls.norm.pow 2).const_mul B) low
  have qp : 0<‖q‖^2 := by by_contra! h;have eq0 := le_antisymm h (sq_nonneg ‖q‖);rw [eq0,mul_zero] at l;norm_num at l
  refine ⟨qp,le_antisymm ?_ ?_⟩
  · apply csSup_le (s:=FirstMagnitude.ratios K t) ⟨0,Or.inl rfl⟩
    rintro r (rfl|⟨n,p,a,hp,hm,he,rfl⟩)
    · exact (inv_pos.mpr qp).le
    · let P (i : Fin n) : K := ⟨p i,hp i⟩
      let b := bundle P a
      have D := (opt b ((mass_bundle P a).trans hm)).2
      have lower : ‖q‖^2≤‖field K t b‖^2 := by linarith [sq_nonneg ‖field K t b-q‖]
      rw [←real_inner_self_eq_norm_sq (x:=field K t b),field_pair ht,exponentialForm,form_bundle] at lower
      exact inv_anti₀ qp lower
  · apply le_of_tendsto' ((ls.norm.pow 2).inv₀ qp.ne')
    intro n
    rw [←hE]
    exact le_csSup ⟨B,hB⟩ (reciprocal_test hc hn ht _ (mc n))

end MicroscopicWeight
end

section
namespace MicroscopicWeight
open BoxFourier MeasureTheory Set Filter Real Finset
open scoped Topology RealInnerProductSpace
variable {d : ℕ} {K : Set (V d)}

/-- Closure of the pairs of coordinates of the same atomic signed distribution.
The first coordinate uses the fixed Sobolev norm, the second the kernel norm at scale t. -/
def transportGraph (K : Set (V d)) (t : ℝ) : Submodule ℝ (H d×H d) :=
  ((field K 1).prod (field K t)).range.topologicalClosure
def isWeighting (K : Set (V d)) (t : ℝ) (u : H d) : Prop :=
  ∃ v : H d,(u,v)∈transportGraph K t ∧ ∀ x : K,inner ℝ v (feature (t • x.val))=1

theorem graph_atom (t : ℝ) (c : Atom K) : (field K 1 c,field K t c)∈transportGraph K t :=
  Submodule.le_topologicalClosure _ ⟨c,rfl⟩

theorem graph_comparison {t : ℝ} (ht : 0<t) (small : t≤1) {p : H d×H d}
    (mem : p∈transportGraph K t) : t*‖p.1‖^2≤‖p.2‖^2 := by
  change p∈{p : H d×H d | t*‖p.1‖^2≤‖p.2‖^2}
  apply (closure_minimal (t:={p : H d×H d | t*‖p.1‖^2≤‖p.2‖^2}) _ (isClosed_le (by fun_prop) (by fun_prop))) mem
  rintro _ ⟨c,rfl⟩
  exact (scale_bounds ht small c).1

theorem graph_inner {t : ℝ} {p : H d×H d} (mem : p∈transportGraph K t) {v : H d}
    (h : ∀ x : K,inner ℝ v (feature (t • x.val))=0) : inner ℝ v p.2=0 := by
  apply (closure_minimal (t:={p : H d×H d | inner ℝ v p.2=0}) _ (isClosed_eq (by fun_prop) continuous_const)) mem
  rintro _ ⟨c,rfl⟩
  obtain ⟨n,s,a,rfl⟩ := bundle_exists c
  change inner ℝ v (field K t (bundle s a))=0
  simp [field_bundle,inner_sum,real_inner_smul_right,h]

theorem weighting_unique {t : ℝ} (ht : 0<t) (small : t≤1) {u z : H d}
    (hu : isWeighting K t u) (hz : isWeighting K t z) : u=z := by
  obtain ⟨v,hv,eval⟩ := hu
  obtain ⟨w,hw,other⟩ := hz
  have sub := (transportGraph K t).sub_mem hv hw
  have orth (x : K) : inner ℝ (v-w) (feature (t • x.val))=0 := by rw [inner_sub_left,eval,other,sub_self]
  have a := graph_inner sub orth
  change inner ℝ (v-w) (v-w)=0 at a
  rw [real_inner_self_eq_norm_sq] at a
  have b := graph_comparison ht small sub
  change t*‖u-z‖^2≤‖v-w‖^2 at b
  rw [a] at b
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [nonpos_of_mul_nonpos_right b ht,sq_nonneg ‖u-z‖,norm_nonneg (u-z)]))

theorem transport_normalized {t : ℝ} (ht : 0<t) (small : t≤1) {q : H d}
    (mem : q∈closure (unitFields K t)) :
    ∃ u : H d, (u,q)∈transportGraph K t ∧ u∈closure (unitFields K 1) := by
  obtain ⟨s,ms,ls⟩ := mem_closure_iff_seq_limit.mp mem
  choose c mc eq using ms
  have lc : CauchySeq (fun n => field K 1 (c n)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hp
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ls.cauchySeq (sqrt t*ε) (mul_pos (sqrt_pos.mpr ht) hp)
    refine ⟨N,fun n hn m hm => ?_⟩
    have b := (scale_bounds ht small (c n-c m)).1
    simp only [map_sub,eq,←dist_eq_norm] at b
    have h := hN n hn m hm
    have hsq := (sq_lt_sq₀ dist_nonneg (mul_pos (sqrt_pos.mpr ht) hp).le).mpr h
    rw [mul_pow,sq_sqrt ht.le] at hsq
    exact (sq_lt_sq₀ dist_nonneg hp.le).mp ((mul_lt_mul_iff_right₀ ht).mp (b.trans_lt hsq))
  obtain ⟨u,lu⟩ := cauchySeq_tendsto_of_complete lc
  refine ⟨u,?_,mem_closure_iff_seq_limit.mpr ⟨_,fun n=>⟨c n,mc n,rfl⟩,lu⟩⟩
  apply Submodule.isClosed_topologicalClosure _ |>.mem_of_tendsto (lu.prodMk_nhds ls)
  exact .of_forall fun n => eq n ▸ graph_atom t (c n)

theorem positive_fixed_weight (hc : IsCompact K) (hn : K.Nonempty) {t : ℝ} (ht : 0<t) (small : t≤1) :
    ∃ u q : H d,(u,q)∈transportGraph K t ∧ u∈closure (unitFields K 1) ∧
      0<‖q‖^2 ∧ FirstMagnitude.magnitude K t=(‖q‖^2)⁻¹ ∧
      isWeighting K t (FirstMagnitude.magnitude K t • u) ∧
      ∀ c : Atom K,mass K c=1 →
        t*dist (field K 1 c) u^2 ≤ exponentialForm K t c c-‖q‖^2 := by
  obtain ⟨q,mem,opt⟩ := normalized_minimizer (⟨hn.choose,hn.choose_spec⟩ : K) t
  obtain ⟨u,graph,mu⟩ := transport_normalized ht small mem
  obtain ⟨qp,mag⟩ := minimized_magnitude hc hn ht.le mem opt
  refine ⟨u,q,graph,mu,qp,mag,?_,?_⟩
  · let m := FirstMagnitude.magnitude K t
    refine ⟨m • q,(transportGraph K t).smul_mem m graph,fun x => ?_⟩
    have e := (opt (unitAtom x) (mass_unit x)).1
    rw [field_unit] at e
    rw [real_inner_smul_left,e,show m=(‖q‖^2)⁻¹ from mag,inv_mul_cancel₀ qp.ne']
  · intro c mc
    have b := graph_comparison ht small ((transportGraph K t).sub_mem (graph_atom t c) graph)
    change t*‖field K 1 c-u‖^2 ≤ ‖field K t c-q‖^2 at b
    rw [(opt c mc).2,←real_inner_self_eq_norm_sq (x:=field K t c),field_pair ht.le,←dist_eq_norm] at b
    exact b

end MicroscopicWeight
end

section
namespace EuclideanMeromorphic
open BoxFourier MicroscopicWeight MeasureTheory Set Filter Finset Matrix Complex
open scoped Topology RealInnerProductSpace
variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem positive_interpolation (p : ι→V d) (hp : Function.Injective p) (o : ι) {t : ℝ} (ht : 0<t) :
    realKernel p t *ᵥ realWeights p o t=fun _=>1 :=
  (positive_system_rows p o ht _ 1).1 (real_rows p hp o ht.le)

theorem positive_data (p : ι→V d) (hp : Function.Injective p) (o : ι) {t : ℝ} (ht : 0<t) :
    massFunction p o t=(FirstMagnitude.magnitude (Set.range p) t:ℂ) ∧
      isWeighting (Set.range p) t (weightingFunction p o t) := by
  let K := Set.range p
  let w := realWeights p o t
  let c : Atom K := bundle (sites p) w
  let v := field K t c
  let M := ∑ i,w i
  have evaluate (x : K) : inner ℝ v (feature (t • x.val))=1 := by
    obtain ⟨i,eq⟩ := x.property
    have h := congrFun (positive_interpolation p hp o ht) i
    change inner ℝ (field K t (bundle (sites p) w)) (feature _) = _
    rw [field_bundle,←eq]
    simp only [sum_inner,real_inner_smul_left,feature_inner,dist_smul₀,Real.norm_eq_abs,abs_of_pos ht,sites]
    simpa [realKernel,Matrix.mulVec,dotProduct,dist_comm (p i),mul_comm (w _),w] using h
  have any (b : Atom K) : inner ℝ v (field K t b)=mass K b := by
    obtain ⟨n,q,a,rfl⟩ := bundle_exists b
    rw [field_bundle,mass_bundle]
    simp only [inner_sum,real_inner_smul_right,evaluate,mul_one]
  have en : ‖v‖^2=M := (real_inner_self_eq_norm_sq v).symm.trans ((any c).trans (mass_bundle _ _))
  have vp : v≠0 := by intro eq;have e := evaluate (sites p o);simp [eq] at e
  have mp : 0<M := en ▸ sq_pos_of_pos (norm_pos_iff.mpr vp)
  have compact : IsCompact K := (Set.finite_range p).isCompact
  have ne : K.Nonempty := ⟨_,⟨o,rfl⟩⟩
  have upper : ∀ r∈FirstMagnitude.ratios K t,r≤M := by
    rintro r (rfl|⟨n,q,a,hq,hm,he,rfl⟩)
    · exact mp.le
    · let P (i : Fin n) : K := ⟨q i,hq i⟩
      let b := bundle P a
      have one : inner ℝ v (field K t b)=1 := (any _).trans ((mass_bundle _ _).trans hm)
      have cs := real_inner_le_norm v (field K t b)
      rw [one] at cs
      have sq := mul_self_le_mul_self zero_le_one cs
      have eb : ‖field K t b‖^2 = FirstMagnitude.energy (fun i j=>Real.exp (-(t*dist (q i) (q j)))) a := by
        rw [←real_inner_self_eq_norm_sq,field_pair ht.le,exponentialForm,form_bundle];rfl
      rw [inv_le_iff_one_le_mul₀ he]
      nlinarith only [show (‖v‖*‖field K t b‖)*(‖v‖*‖field K t b‖)=M*FirstMagnitude.energy (fun i j=>Real.exp (-(t*dist (q i) (q j)))) a by rw [←en,←eb];ring,sq]
  have actual : FirstMagnitude.magnitude K t=M := by
    apply le_antisymm (csSup_le (s:=FirstMagnitude.ratios K t) ⟨0,Or.inl rfl⟩ upper)
    let b := M⁻¹ • c
    have mb : mass K b=1 := by simp [b,c,mass_bundle,M,mp.ne']
    have h := reciprocal_test compact ne ht.le b mb
    have eb : exponentialForm K t b b=M⁻¹ := by
      rw [←field_pair ht.le,real_inner_self_eq_norm_sq]
      simp only [b,map_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
      change (M⁻¹)^2*‖v‖^2=_
      rw [en];field_simp
    apply le_csSup ⟨M,upper⟩
    simpa [eb] using h
  constructor
  · rw [actual]
    simp only [massFunction,real_weights_eq,←Complex.ofReal_sum,w,M]
  · have field_eq : weightingFunction p o t=field K 1 c := by
      change (∑ i,weights p o t i • feature (p i))=field K 1 (bundle (sites p) w)
      rw [field_bundle]; apply Finset.sum_congr rfl; intro i _
      rw [real_weights_eq,one_smul]
      exact Complex.coe_smul ..
    rw [field_eq]
    exact ⟨v,graph_atom t c,evaluate⟩

/-- Every finite nonempty Euclidean configuration has meromorphic fixed-coordinate weighting
and magnitude, with a removable zero-scale singularity in both and unit mass at zero. -/
theorem finite_support (p : ι→V d) (hp : Function.Injective p) (o : ι) :
    ∃ (M : ℂ→ℂ) (W : ℂ→H d), Meromorphic M ∧ Meromorphic W ∧ AnalyticAt ℂ M 0 ∧
      AnalyticAt ℂ W 0 ∧ M 0=1 ∧ ∀ t : ℝ,0<t→
      M t=(FirstMagnitude.magnitude (Set.range p) t:ℂ) ∧ isWeighting (Set.range p) t (W t) := by
  obtain ⟨m,w,am,aw⟩ := continuation p hp o
  exact ⟨_,_,m,w,am,aw,mass_zero p hp o,fun _ ht=>positive_data p hp o ht⟩

end EuclideanMeromorphic
end

section
namespace EuclideanMeromorphic
open BoxFourier MicroscopicWeight MeasureTheory Set Filter Finset Matrix Complex
open scoped Topology
variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Continuation in the canonical basis of point masses. Interpolation and mass characterize
the actual positive-scale data. Every vector realization of the point masses, in particular
their fixed-coordinate Sobolev realization, inherits the same meromorphic continuation. -/
theorem finite_distribution_continuation (p : ι→V d) (hp : Function.Injective p) (o : ι) :
    ∃ (M : ℂ→ℂ) (w : ℂ→ι→ℂ), Meromorphic M ∧ AnalyticAt ℂ M 0 ∧ M 0=1 ∧
      (∀ i,Meromorphic (fun z=>w z i) ∧ AnalyticAt ℂ (fun z=>w z i) 0) ∧
      (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (point : ι→E),
        Meromorphic (fun z=>∑ i,w z i • point i) ∧ AnalyticAt ℂ (fun z=>∑ i,w z i • point i) 0) ∧
      (∀ z,M z=∑ i,w z i) ∧
      ∀ t : ℝ,0<t→ M t=(FirstMagnitude.magnitude (Set.range p) t:ℂ) ∧
      (∀ i,(w t i).im=0) ∧ ∀ i,(∑ j,Complex.exp (-(t*dist (p i) (p j)):ℝ)*w t j)=1 := by
  obtain ⟨m,_,am,_⟩ := continuation p hp o
  have hz := real_det_eq p o 0
  rw [Complex.ofReal_zero] at hz
  have ne : (system p o 0).det≠0 := hz ▸ (by exact_mod_cast system_det_nonzero hp o (le_refl (0:ℝ)))
  have mer (i : ι) (z : ℂ) : MeromorphicAt (fun u=>weights p o u i) z :=
    (numerator_analytic p o i z).meromorphicAt.div (det_analytic _ (fun j k=>system_analytic p o j k z)).meromorphicAt
  have an (i : ι) : AnalyticAt ℂ (fun u=>weights p o u i) 0 :=
    (numerator_analytic p o i 0).div (det_analytic _ (fun j k=>system_analytic p o j k 0)) ne
  refine ⟨massFunction p o,weights p o,m,am,mass_zero p hp o,fun i=>⟨mer i,an i⟩,?_,fun _=>rfl,?_⟩
  · intro E _ _ point
    refine ⟨fun z=>MeromorphicAt.fun_sum (fun i _=>(mer i z).smul analyticAt_const.meromorphicAt),?_⟩
    exact Finset.analyticAt_fun_sum _ (fun i _=>(an i).smul analyticAt_const)
  · intro t ht
    refine ⟨(positive_data p hp o ht).1,fun i=>by rw [real_weights_eq];rfl,fun i=>?_⟩
    have h := congrFun (positive_interpolation p hp o ht) i
    change (∑ j,Real.exp (-(t*dist (p i) (p j)))*realWeights p o t j)=1 at h
    simpa only [real_weights_eq,←Complex.ofReal_exp,←Complex.ofReal_mul,←Complex.ofReal_sum,h,Complex.ofReal_one]
end EuclideanMeromorphic

end
