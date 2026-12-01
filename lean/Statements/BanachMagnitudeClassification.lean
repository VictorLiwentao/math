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
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Normed.Operator.Basic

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
namespace BanachMagnitude
open Set Real Finset
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {d : ℕ}

/-- Transfer a signed energy estimate on Euclidean coordinates to all finite tests in
a bounded subset of the original normed space, at any nonnegative distance scale. -/
theorem ratios_bdd_of_coordinate_energy (e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] X) (C : ℝ)
    (bound : ∀ {n : ℕ} (R : ℝ), 0≤R → ∀ (x : Fin n→EuclideanSpace ℝ (Fin d)),
      (∀ i,‖x i‖≤R) → ∀ a : Fin n→ℝ,
      exp (-(2*R*C))*(∑ i,a i)^2 ≤ ∑ i,∑ j,a i*a j*exp (-‖e (x i-x j)‖))
    {K : Set X} (hK : Bornology.IsBounded K) {t : ℝ} (ht : 0≤t) : BddAbove (ratios K t) := by
  obtain ⟨R,hR,sites⟩ := hK.exists_pos_norm_le
  let R' := t*‖e.symm.toContinuousLinearMap‖*R
  have radius : 0≤R' := by dsimp [R'];positivity
  refine ⟨(exp (-(2*R'*C)))⁻¹,?_⟩
  rintro r ⟨n,p,a,hp,mass,_,rfl⟩
  let x (i : Fin n) := t • e.symm (p i)
  have hx (i : Fin n) : ‖x i‖≤R' := by
    rw [show ‖x i‖=t*‖e.symm (p i)‖ by simp [x,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]]
    unfold R';rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ht
    exact (e.symm.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul_of_nonneg_left (sites _ (hp i)) (norm_nonneg _))
  have eq (i j : Fin n) : ‖e (x i-x j)‖=t*dist (p i) (p j) := by
    simp [x,←smul_sub,dist_eq_norm,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
  have q := bound R' radius x hx a
  simp only [mass,one_pow,mul_one,eq] at q
  exact inv_anti₀ (exp_pos _) q
end BanachMagnitude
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
namespace BanachMagnitude
open MeasureTheory Finset Matrix Real Set Filter Topology
open scoped RealInnerProductSpace MatrixOrder
abbrev Frequency (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Finite signed tests for conditional negative definiteness of the distance. -/
def distanceNegative (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ (n : ℕ) (p : Fin n → X) (a : Fin n → ℝ), (∑ i, a i) = 0 →
    ∑ i, ∑ j, a i * a j * dist (p i) (p j) ≤ 0

theorem exp_distance_positive {X : Type*} [PseudoMetricSpace X]
    (o : X) (negD : distanceNegative X) {n : ℕ} (p : Fin n → X) (a : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, a i * a j * exp (-dist (p i) (p j)) := by
  classical
  let H : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    dist (p i) o + dist (p j) o - dist (p i) (p j)
  have hH : H.PosSemidef := by
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    constructor
    · ext i j
      simp only [H, Matrix.conjTranspose_apply, Matrix.of_apply,star_trivial]
      rw [dist_comm (p j) (p i), add_comm (dist (p j) o)]
    · intro w
      rw [star_trivial, ← FirstMagnitude.energy_quad]
      let W := ∑ i, w i
      have h := negD (n+1) (Fin.cases o p) (Fin.cases (-W) w) (by simp [Fin.sum_univ_succ,W])
      simp only [Fin.sum_univ_succ,Fin.cases_zero,Fin.cases_succ,dist_self,mul_zero,
        zero_add,Finset.sum_add_distrib] at h
      change 0 ≤ ∑ i, ∑ j, w i*w j*(dist (p i) o + dist (p j) o - dist (p i) (p j))
      have A : (∑ i,∑ j,w i*w j*dist (p i) o) = ∑ i,w i*W*dist (p i) o := by
        apply sum_congr rfl; intro i _
        simp [W,Finset.mul_sum,Finset.sum_mul]
      have B : (∑ i,∑ j,w i*w j*dist (p j) o) = ∑ j,W*w j*dist o (p j) := by
        rw [sum_comm]
        apply sum_congr rfl; intro j _
        simp [W,Finset.sum_mul,dist_comm o]
      simp only [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,A,B]
      simp only [neg_mul,mul_neg,sum_neg_distrib] at h
      linarith
  let b (i : Fin n) := a i * exp (-dist (p i) o)
  have q := (FirstMagnitude.schur_exponential H hH).dotProduct_mulVec_nonneg b
  rw [star_trivial,←FirstMagnitude.energy_quad] at q
  change 0 ≤ ∑ i, ∑ j, b i*b j*(exp (H i j)-1) at q
  have exact_exp (i j : Fin n) :
      b i*b j*exp (H i j) = a i*a j*exp (-dist (p i) (p j)) := by
    dsimp [b,H]
    calc
      _ = (a i*a j)*(exp (-dist (p i) o)*exp (-dist (p j) o)*
            exp (dist (p i) o+dist (p j) o-dist (p i) (p j))) := by ring
      _ = _ := by rw [←exp_add,←exp_add]; congr 2; ring
  simp_rw [mul_sub,mul_one,exact_exp,Finset.sum_sub_distrib] at q
  have constant := FirstMagnitude.energy_constant 1 b
  simp only [FirstMagnitude.energy,mul_one,one_mul] at constant
  rw [constant] at q
  linarith [sq_nonneg (∑ i,b i)]

theorem cos_test_positive {d : ℕ} (f : Frequency d → ℝ)
    (h : ∀ (n : ℕ) (p : Fin n → Frequency d) (a : Fin n → ℝ),
      0 ≤ ∑ i,∑ j,a i*a j*f (p i-p j))
    {n : ℕ} (p : Fin n → Frequency d) (a : Fin n → ℝ) (z : Frequency d) :
    0 ≤ ∑ i, ∑ j, a i*a j*(f (p i-p j)*cos (2*π*inner ℝ (p i-p j) z)) := by
  have hc := h n p (fun i => a i*cos (2*π*inner ℝ (p i) z))
  have hs := h n p (fun i => a i*sin (2*π*inner ℝ (p i) z))
  convert add_nonneg hc hs using 1
  rw [←Finset.sum_add_distrib]
  apply sum_congr rfl; intro i _
  rw [←Finset.sum_add_distrib]
  apply sum_congr rfl; intro j _
  rw [inner_sub_left,mul_sub,cos_sub]
  ring

end BanachMagnitude
end

section
namespace BanachMagnitude
open MeasureTheory Finset Real Set Filter Topology
open scoped RealInnerProductSpace

theorem integral_simple_quadrature {X : Type*} [MeasurableSpace X] {B : Type*}
    (μ : Measure X) (s : SimpleFunc X B) (A : B → ℝ) (g : X → ℝ) (hg : Integrable g μ) :
    (∫ x, g x * A (s x) ∂μ) =
    ∑ i : s.range, (∫ x in s ⁻¹' {i.val},g x ∂μ) * A i.val := by
  classical
  let G (i : s.range) := (s ⁻¹' {i.val}).indicator (fun x => g x * A i.val)
  have eq (x : X) : g x * A (s x) = ∑ i : s.range, G i x := by
    rw [Finset.sum_eq_single ⟨s x,s.mem_range_self x⟩]
    · simp [G]
    · intro i _ h
      have ne : s x ≠ i.val := by intro he; apply h; exact Subtype.ext he.symm
      simp [G, ne]
    · simp
  have hG (i : s.range) : Integrable (G i) μ :=
    (hg.mul_const (A i.val)).indicator (s.measurableSet_fiber i.val)
  simp_rw [eq]
  rw [integral_finsetSum _ (fun i _ => hG i)]
  apply sum_congr rfl
  intro i _
  simp [G,integral_indicator,s.measurableSet_fiber,integral_mul_const]

theorem integral_quadratic_positive {d : ℕ}
    (q : EuclideanSpace ℝ (Fin d) → ℝ) (hq : Continuous q) (bound : ∀ x, |q x| ≤ 1)
    (pd : ∀ (n : ℕ) (p : Fin n → EuclideanSpace ℝ (Fin d)) (a : Fin n → ℝ),
      0 ≤ ∑ i,∑ j,a i*a j*q (p i-p j))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (hg : Integrable g) :
    0 ≤ ∫ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (g z.1*g z.2)*q (z.1-z.2) ∂volume.prod volume := by
  classical
  let V := EuclideanSpace ℝ (Fin d)
  let s := (stronglyMeasurable_id : StronglyMeasurable (id : V → V)).approx
  let A (n : ℕ) (z : V × V) := (g z.1*g z.2)*q (s n z.1-s n z.2)
  have meas (n : ℕ) : AEStronglyMeasurable (A n) (volume.prod volume) := by
    apply (hg.mul_prod hg).1.mul
    exact (hq.measurable.comp ((s n).measurable.comp measurable_fst |>.sub
      ((s n).measurable.comp measurable_snd))).aestronglyMeasurable
  have major (n : ℕ) (z : V×V) : ‖A n z‖ ≤ |g z.1*g z.2| := by
    simpa [A,Real.norm_eq_abs,abs_mul] using
      mul_le_mul_of_nonneg_left (bound (s n z.1-s n z.2)) (abs_nonneg (g z.1*g z.2))
  have integr (n : ℕ) : Integrable (A n) (volume.prod volume) :=
    (hg.mul_prod hg).abs.mono' (meas n) (.of_forall (major n))
  have pos (n : ℕ) : 0 ≤ ∫ z, A n z ∂volume.prod volume := by
    rw [integral_prod _ (integr n)]
    let w (i : (s n).range) := ∫ x in s n ⁻¹' {i.val},g x
    have inner (x : V) : (∫ y, A n (x,y)) =
        g x * ∑ j : (s n).range, w j * q (s n x-j.val) := by
      calc
        _ = g x * ∫ y, g y*q (s n x-s n y) := by
          rw [←integral_const_mul]; congr 1; funext y; dsimp [A]; ring
        _ = _ := by rw [integral_simple_quadrature volume (s n) (fun j => q (s n x-j)) g hg]
    simp_rw [inner]
    rw [integral_simple_quadrature volume (s n) (fun i => ∑ j : (s n).range, w j*q (i-j.val)) g hg]
    let e := (Fintype.equivFin (s n).range).symm
    have H := pd _ (fun k => (e k).val) (fun k => w (e k))
    let K (i j : (s n).range) := w i * w j * q (i.val-j.val)
    change 0 ≤ ∑ i,∑ j,K (e i) (e j) at H
    have row (i) : (∑ j,K (e i) (e j))=∑ j,K (e i) j := e.sum_comp (K (e i))
    simp_rw [row] at H
    rw [e.sum_comp (fun i => ∑ j,K i j)] at H
    simpa only [K,w,Finset.mul_sum,mul_assoc] using H
  have H := tendsto_integral_of_dominated_convergence
    (μ:=volume.prod volume) (F:=A) (f:=fun z : V×V => (g z.1*g z.2)*q (z.1-z.2))
    (bound:=fun z : V×V => |g z.1*g z.2|) meas (hg.mul_prod hg).abs
    (fun n => .of_forall (major n)) (Filter.Eventually.of_forall fun z => by
      have L (x : V) := (stronglyMeasurable_id : StronglyMeasurable (id : V → V)).tendsto_approx x
      exact tendsto_const_nhds.mul ((hq.tendsto _).comp ((L z.1).sub (L z.2))))
  exact ge_of_tendsto' H pos

end BanachMagnitude
end

section
namespace BanachMagnitude
open MeasureTheory Finset Real Set Filter Topology
open scoped RealInnerProductSpace
variable {d : ℕ}
abbrev GaussSpace (d : ℕ) := EuclideanSpace ℝ (Fin d)

theorem gaussian_positive_integral (a : ℝ) (ha : 0<a) :
    0 < ∫ x : GaussSpace d, exp (-a*‖x‖^2) := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm ha]
  positivity

theorem gaussian_quadratic_integral (q : GaussSpace d → ℝ) (cq : Continuous q)
    (bound : ∀ x, |q x|≤1) {a : ℝ} (ha : 0<a) :
    (∫ z : GaussSpace d × GaussSpace d,
      exp (-a*‖z.1‖^2)*exp (-a*‖z.2‖^2)*q (z.1-z.2) ∂volume.prod volume) =
      (∫ y : GaussSpace d, exp (-(2*a)*‖y‖^2))*(∫ x, q x*exp (-(a/2)*‖x‖^2)) := by
  let V := GaussSpace d
  let G (x : V) := exp (-a*‖x‖^2)
  let A (z : V×V) := (G z.1*G z.2)*q (z.1-z.2)
  let T (z : V×V) := (z.1+z.2,z.2)
  have cp : Continuous A := by unfold A G; fun_prop
  have hG : Integrable G := .of_integral_ne_zero (gaussian_positive_integral a ha).ne'
  have hA : Integrable A (volume.prod volume) := by
    apply (hG.mul_prod hG).abs.mono' cp.aestronglyMeasurable
    filter_upwards with z
    simpa only [A,Real.norm_eq_abs,abs_mul,mul_one] using
      mul_le_mul_of_nonneg_left (bound (z.1-z.2)) (abs_nonneg (G z.1*G z.2))
  have hm : MeasurePreserving T (volume.prod volume) (volume.prod volume) :=
    measurePreserving_add_prod volume volume
  have shift (x y : V) :
      ‖x+y‖^2+‖y‖^2 = 2*‖(1/2:ℝ) • x+y‖^2+‖x‖^2/2 := by
    simp only [norm_add_sq_real,norm_smul,Real.norm_eq_abs,real_inner_smul_left]
    norm_num
    ring
  have factor (x y : V) :
      A (T (x,y)) = (q x*exp (-(a/2)*‖x‖^2))*exp (-(2*a)*‖(1/2:ℝ) • x+y‖^2) := by
    dsimp [T,A,G]
    rw [add_sub_cancel_right]
    rw [←exp_add,mul_comm (exp _) (q x),mul_assoc,←exp_add]
    congr 2
    nlinarith only [congrArg (fun t : ℝ => -a*t) (shift x y)]
  change (∫ z, A z ∂volume.prod volume) = _
  calc
    _ = ∫ z, A (T z) ∂volume.prod volume := by
      rw [← integral_map hm.measurable.aemeasurable cp.aestronglyMeasurable,hm.map_eq]
    _ = ∫ x, ∫ y, A (T (x,y)) := integral_prod _ (hm.integrable_comp_of_integrable hA)
    _ = _ := by
      simp_rw [factor,integral_const_mul]
      simp_rw [integral_add_left_eq_self (μ:=(volume : Measure V))
        (f:=fun y : V => exp (-(2*a)*‖y‖^2))]
      rw [integral_mul_const,mul_comm]

theorem pd_integral_nonneg (q : GaussSpace d → ℝ) (cq : Continuous q)
    (iq : Integrable q) (bound : ∀ x, |q x| ≤ 1)
    (pd : ∀ (n : ℕ) (p : Fin n → GaussSpace d) (a : Fin n → ℝ),
      0 ≤ ∑ i,∑ j,a i*a j*q (p i-p j)) :
    0 ≤ ∫ x,q x := by
  have trial (a : ℝ) (ha : 0<a) : 0 ≤ ∫ x, q x*exp (-(a/2)*‖x‖^2) := by
    have raw := integral_quadratic_positive q cq bound pd (fun x => exp (-a*‖x‖^2))
      (.of_integral_ne_zero (gaussian_positive_integral a ha).ne')
    rw [gaussian_quadratic_integral q cq bound ha] at raw
    exact nonneg_of_mul_nonneg_right raw (gaussian_positive_integral _ (by positivity))
  let a (n : ℕ) := ((n:ℝ)+1)⁻¹
  have ap (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have az : Tendsto a atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have conv := tendsto_integral_of_dominated_convergence
    (F:=fun n x => q x*exp (-(a n/2)*‖x‖^2)) (f:=q) (bound:=fun x => |q x|) (fun n => by fun_prop) iq.abs (fun n => .of_forall fun x => by
      simp only [Real.norm_eq_abs,abs_mul,abs_exp]
      apply mul_le_of_le_one_right (abs_nonneg _)
      exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith [ap n]) (sq_nonneg _)))
    (.of_forall fun x => by
      have L := (az.div_const 2).neg.mul_const (‖x‖^2)
      simpa only [Function.comp_apply,zero_div,neg_zero,zero_mul,exp_zero,mul_one] using
        (Real.continuous_exp.continuousAt.tendsto.comp L).const_mul (q x))
  exact ge_of_tendsto' conv (fun n => trial _ (ap n))

end BanachMagnitude
end

section
namespace BanachMagnitude
open MeasureTheory Set Filter Topology Complex Module
open scoped FourierTransform RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

set_option backward.isDefEq.respectTransparency false in
/-- Gaussian regularization relates the total spectral mass to the value at the origin. -/
theorem regularized_spectral_mass (f : V → ℂ) (hf : Integrable f) (hc : ContinuousAt f 0) :
    Tendsto (fun c : ℝ => ∫ w : V, exp (-(c:ℂ)⁻¹*‖w‖^2) * 𝓕 f w)
      atTop (𝓝 (f 0)) := by
  have H := Real.tendsto_integral_gaussian_smul' hf hc
  apply H.congr'
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c (hp : 0<c)
  let g (w : V) := exp (-(c:ℂ)⁻¹*‖w‖^2+2*Real.pi*I*inner ℝ (0:V) w)
  have J : Integrable g := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (by simpa) _ _
  have B := VectorFourier.integral_fourierIntegral_smul_eq_flip (L:=innerₗ V)
    Real.continuous_fourierChar continuous_inner J hf
  calc
    _ = ∫ w, 𝓕 g w • f w := by
      congr with w
      unfold g
      rw [fourier_gaussian_innerProductSpace' (by simpa)]
      congr 2
      · simp
      · simp; ring
    _ = ∫ w, g w • 𝓕 f w := by simpa using! B
    _ = _ := by simp [g,smul_eq_mul]

theorem integrable_spectral_density (f : V → ℂ) (hf : Integrable f) (hc : ContinuousAt f 0)
    (p : V → ℝ) (cp : Continuous p) (hp : ∀ u, 0≤p u)
    (rep : ∀ u, 𝓕 f u = (p u : ℂ)) : Integrable p := by
  let C := ∫ x, ‖f x‖
  have hC : ∀ x, p x ≤ C := fun x => by
    simpa [rep,abs_of_nonneg (hp x),C] using Real.norm_fourier_le_integral_norm f x
  let c (n : ℕ) : ℝ := n+1
  have cn (n : ℕ) : 0<c n := by dsimp [c]; positivity
  have limc : Tendsto c atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  let Q (n : ℕ) (w : V) := Real.exp (-(c n)⁻¹*‖w‖^2)*p w
  have Qp (n : ℕ) (w : V) : 0 ≤ Q n w := mul_nonneg (Real.exp_pos _).le (hp _)
  have Qi (n : ℕ) : Integrable (Q n) := by
    have igauss : Integrable (fun w : V => Real.exp (-(c n)⁻¹*‖w‖^2)) :=
      .of_integral_ne_zero (by
        rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (inv_pos.mpr (cn n))]
        positivity)
    apply (igauss.mul_const C).mono' (by unfold Q; fun_prop)
    filter_upwards with w
    simpa only [Q,Real.norm_eq_abs,abs_of_nonneg (Qp n w)] using
      mul_le_mul_of_nonneg_left (hC w) (Real.exp_pos _).le
  have Qlim (w : V) : Tendsto (fun n => Q n w) atTop (𝓝 (p w)) := by
    have h := (tendsto_inv_atTop_zero.comp limc).neg.mul_const (‖w‖^2)
    simpa only [Function.comp_apply,Q,neg_zero,zero_mul,Real.exp_zero,one_mul,id_eq] using (Real.continuous_exp.continuousAt.tendsto.comp h).mul_const (p w)
  have L := (regularized_spectral_mass f hf hc).comp limc
  have R : Tendsto (fun n => ∫ w,Q n w) atTop (𝓝 ((f 0).re)) := by
    apply (Complex.continuous_re.continuousAt.tendsto.comp L).congr
    intro n
    change (∫ w, exp (-(c n:ℂ)⁻¹*‖w‖^2)*𝓕 f w).re = _
    have eq (w : V) : exp (-(c n:ℂ)⁻¹*‖w‖^2)*𝓕 f w = ((Q n w:ℝ):ℂ) := by
      rw [rep]; dsimp [Q]; push_cast; rfl
    simp_rw [eq]
    rw [integral_complex_ofReal,ofReal_re]
  let F (n : ℕ) (x : V) := ENNReal.ofReal (Q n x)
  have integ (n : ℕ) : (∫⁻ x,F n x) = ENNReal.ofReal (∫ x,Q n x) :=
    (ofReal_integral_eq_lintegral_ofReal (Qi n) (.of_forall (Qp n))).symm
  have lim_mass : Tendsto (fun n => ∫⁻ x,F n x) atTop (𝓝 (ENNReal.ofReal (f 0).re)) := by
    simp_rw [integ]; exact (ENNReal.continuous_ofReal.tendsto _).comp R
  refine ⟨cp.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (.of_forall hp)).2 ?_⟩
  calc
    _ = ∫⁻ x, liminf (fun n => F n x) atTop := by
      apply lintegral_congr; intro x
      exact ((ENNReal.continuous_ofReal.tendsto _).comp (Qlim x)).liminf_eq.symm
    _ ≤ _ := lintegral_liminf_le' (fun n => (Qi n).aemeasurable.ennreal_ofReal)
    _ = _ := lim_mass.liminf_eq
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- The inverse transform of a positive density yields a probability characteristic function,
in the angular-frequency convention of MeasureTheory.charFun. -/
theorem probability_of_spectral_density (f : V → ℂ) (hf : Integrable f) (hc : Continuous f)
    (unit : f 0=1) (p : V → ℝ) (cp : Continuous p) (hp : ∀ u, 0≤p u)
    (rep : ∀ u, 𝓕 f u = (p u : ℂ)) :
    ∃ ν : Measure V, IsProbabilityMeasure ν ∧ ∀ z, charFun ν z = f z := by
  have ip := integrable_spectral_density f hf hc.continuousAt p cp hp rep
  have hfi : Integrable (𝓕 f) := (funext rep) ▸ ip.ofReal
  have inv := hc.fourierInv_fourier_eq hf hfi
  have mass : (∫ u,p u)=1 := by
    have h := congrFun inv 0
    rw [Real.fourierInv_eq',unit] at h
    simp only [inner_zero_right,mul_zero,ofReal_zero,zero_mul,exp_zero,one_smul,rep,integral_complex_ofReal] at h
    exact_mod_cast h
  let μ : Measure V := volume.withDensity (fun u => ENNReal.ofReal (p u))
  haveI : IsProbabilityMeasure μ := ⟨by
    change volume.withDensity _ Set.univ=1
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,←ofReal_integral_eq_lintegral_ofReal ip (.of_forall hp),mass]
    simp⟩
  let T (u : V) := (2*Real.pi) • u
  have tm : Measurable T := by unfold T; fun_prop
  refine ⟨μ.map T,(Measure.isProbabilityMeasure_map_iff tm.aemeasurable).mpr inferInstance,fun z => ?_⟩
  rw [charFun_apply,integral_map tm.aemeasurable (by fun_prop)]
  change (∫ u, exp (↑(inner ℝ (T u) z)*I) ∂volume.withDensity _) = _
  rw [integral_withDensity_eq_integral_toReal_smul (cp.measurable.ennreal_ofReal)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [←congrFun inv z,Real.fourierInv_eq']
  apply integral_congr_ae; filter_upwards with u
  simp [T,real_inner_smul_left,ENNReal.toReal_ofReal (hp u),rep,Complex.real_smul,smul_eq_mul,mul_comm]

end BanachMagnitude
end

section
namespace BanachMagnitude
open MeasureTheory Filter Topology Real
open scoped FourierTransform
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

theorem cosine_transform_of_even (f : V → ℝ) (hf : Integrable f) (hc : Continuous f)
    (even : ∀ x, f (-x)=f x) (u : V) :
    𝓕 (fun x => ((f x):ℂ)) u = ((∫ x,f x*cos (2*π*inner ℝ x u) : ℝ):ℂ) := by
  let b (x : V) := -2*π*inner ℝ x u
  let G (x : V) := Complex.exp ((b x:ℂ)*Complex.I)*(f x:ℂ)
  have hi : Integrable G := by
    apply hf.abs.mono' (by unfold G b; fun_prop)
    filter_upwards with x
    simp [G,Complex.norm_exp_ofReal_mul_I,Real.norm_eq_abs]
  have realPart (x : V) : (G x).re=f x*cos (2*π*inner ℝ x u) := by
    simp only [G,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
      Complex.exp_ofReal_mul_I_re]
    simp [b,mul_comm (f x)]
  have imagPart (x : V) : (G x).im=f x*sin (b x) := by
    simp [G,Complex.mul_im,Complex.exp_ofReal_mul_I_im,mul_comm (f x)]
  let I (x : V) := f x*sin (b x)
  have odd (x : V) : I (-x) = -I x := by
    simp [I,b,inner_neg_left,even]
  have hodd := integral_neg_eq_self I volume
  simp_rw [odd,integral_neg] at hodd
  rw [Real.fourier_eq']
  change (∫ x,G x) = _
  apply Complex.ext
  · change RCLike.re (∫ x,G x) = _
    rw [←integral_re hi]
    simpa only [RCLike.re_eq_complex_re,realPart,Complex.ofReal_re]
  · change RCLike.im (∫ x,G x) = _
    rw [←integral_im hi]
    simp only [RCLike.im_eq_complex_im,imagPart,Complex.ofReal_im]
    change (∫ x,I x)=0
    linarith

end BanachMagnitude
end

section
namespace BanachMagnitude
open MeasureTheory Set Filter Topology Real
variable {d : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem integrable_exp_equiv_norm (e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] X) :
    Integrable (fun u => exp (-‖e u‖)) := by
  let V := EuclideanSpace ℝ (Fin d)
  cases subsingleton_or_nontrivial V with
  | inl h =>
    have eq (x : V) : x=0 := Subsingleton.elim _ _
    simpa only [eq,map_zero,norm_zero,neg_zero,exp_zero] using (integrable_const (μ:=(volume:Measure V)) (1:ℝ))
  | inr h =>
    let A := ‖e.symm.toContinuousLinearMap‖+1
    have hA : 0<A := by dsimp [A]; positivity
    have hrad : Integrable (fun u : V => exp (-A⁻¹*‖u‖)) := by
      apply (integrable_fun_norm_addHaar volume (f:=fun y => exp (-A⁻¹*y))).2
      have H := integrableOn_rpow_mul_exp_neg_mul_rpow
        (s:=((Module.finrank ℝ V-1 : ℕ):ℝ)) (p:=1) (b:=A⁻¹)
        (lt_of_lt_of_le (by norm_num : (-1:ℝ)<0) (Nat.cast_nonneg _)) zero_lt_one (inv_pos.mpr hA)
      simpa only [rpow_natCast,rpow_one,smul_eq_mul] using H
    apply hrad.mono' (by fun_prop)
    filter_upwards with u
    simp only [Real.norm_eq_abs,abs_exp,exp_le_exp]
    have hdist := e.symm.toContinuousLinearMap.le_opNorm (e u)
    have hdist' : ‖u‖ ≤ A*‖e u‖ := by
      simpa [A,add_mul] using hdist.trans (le_add_of_nonneg_right (norm_nonneg (e u)))
    have := (div_le_iff₀ hA).mpr (hdist'.trans_eq (mul_comm _ _))
    simpa only [neg_mul,neg_le_neg_iff,div_eq_inv_mul] using this

end BanachMagnitude
end

section
namespace BanachMagnitude
open MeasureTheory Finset Real Set Filter Topology
open scoped FourierTransform
variable {d : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The radial exponential of every finite-dimensional norm of negative type is a
characteristic function, with the Euclidean coordinates chosen by an arbitrary linear equivalence. -/
theorem spectral_probability (e : Frequency d ≃L[ℝ] X) (negD : distanceNegative X) :
    ∃ ν : Measure (Frequency d), IsProbabilityMeasure ν ∧
      ∀ z, charFun ν z = ((exp (-‖e z‖)):ℂ) := by
  let f (x : Frequency d) := exp (-‖e x‖)
  let F (x : Frequency d) := (f x : ℂ)
  have cf : Continuous f := by unfold f; fun_prop
  have ifr : Integrable f := integrable_exp_equiv_norm e
  have iF : Integrable F := ifr.ofReal
  have pd (n : ℕ) (p : Fin n → Frequency d) (a : Fin n → ℝ) :
      0 ≤ ∑ i,∑ j,a i*a j*f (p i-p j) := by
    simpa only [f,map_sub,dist_eq_norm] using exp_distance_positive 0 negD (fun i => e (p i)) a
  let P (u : Frequency d) := (𝓕 F u).re
  have cp : Continuous P := Complex.continuous_re.comp
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ iF)
  have rep (u : Frequency d) := cosine_transform_of_even f ifr cf
    (fun x => by simp [f]) u
  have dens (u : Frequency d) : P u = ∫ x, f x*cos (2*π*inner ℝ x u) := by
    change (𝓕 (fun x => (f x : ℂ)) u).re = _
    rw [rep,Complex.ofReal_re]
  apply probability_of_spectral_density F iF (by unfold F; fun_prop) (by simp [F,f]) P cp
  · intro u
    rw [dens]
    let q (x : Frequency d) := f x*cos (2*π*inner ℝ x u)
    have iq : Integrable q := by
      apply ifr.abs.mono' (by unfold q; fun_prop)
      filter_upwards with x
      simp only [q,Real.norm_eq_abs,abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
    apply pd_integral_nonneg q (by unfold q; fun_prop) iq
    · intro x
      simp only [q,f,abs_mul,abs_exp]
      exact mul_le_one₀ (exp_le_one_iff.mpr (neg_nonpos.mpr (norm_nonneg _)))
        (abs_nonneg _) (abs_cos_le_one _)
    · exact fun n p a => cos_test_positive f pd p a u
  · intro u
    rw [dens]
    exact rep u

end BanachMagnitude
end

section
namespace NagyStable
open MeasureTheory ProbabilityTheory Set Complex
open scoped FourierTransform
def spectral (t : ℝ) : ℂ := (Real.exp (-2*Real.pi*|t|) : ℝ)

theorem spectral_int : Integrable spectral := by
  let a := 2*Real.pi
  have ha : 0<a := by dsimp [a]; positivity
  have plus : EqOn spectral (fun t : ℝ => exp ((-a : ℂ)*t)) (Ioi 0) := by
    intro t ht; simp [spectral,a,abs_of_pos ht,Complex.ofReal_exp]
  have minus : EqOn spectral (fun t : ℝ => exp ((a : ℂ)*t)) (Iic 0) := by
    intro t ht; simp [spectral,a,abs_of_nonpos ht,Complex.ofReal_exp]
  apply (integrableOn_univ.mp ?_)
  rw [←Ioi_union_Iic (a:=0),integrableOn_union]
  refine ⟨(integrableOn_congr_fun plus measurableSet_Ioi).mpr (integrableOn_exp_mul_complex_Ioi ?_ _),
    (integrableOn_congr_fun minus measurableSet_Iic).mpr (integrableOn_exp_mul_complex_Iic ?_ _)⟩ <;> simp [ha]

theorem cauchy_spectral (w : ℝ) : 𝓕 spectral w = (cauchyPDFReal 0 1 w : ℝ) := by
  let a := 2*Real.pi
  have ha : 0<a := by dsimp [a]; positivity
  let h := fun t : ℝ => exp ((↑(-2*Real.pi*t*w))*I) • spectral t
  let A := (a:ℂ)*(1-w*I)
  let B := -(a:ℂ)*(1+w*I)
  have pa : 0<A.re := by simpa [A] using ha
  have pb : B.re<0 := by simpa [B] using (neg_neg_of_pos ha)
  have ip (t : ℝ) (ht : t∈Ioi 0) : h t=exp (B*t) := by
    simp only [h,spectral,smul_eq_mul,abs_of_pos ht,Complex.ofReal_exp,←Complex.exp_add]
    congr 1; unfold B a; push_cast; ring
  have im (t : ℝ) (ht : t∈Iic 0) : h t=exp (A*t) := by
    simp only [h,spectral,smul_eq_mul,abs_of_nonpos ht,Complex.ofReal_exp,←Complex.exp_add]
    congr 1; unfold A a; push_cast; ring
  have hi : Integrable h := by
    apply integrableOn_univ.mp
    rw [←Ioi_union_Iic (a:=0),integrableOn_union]
    exact ⟨(integrableOn_congr_fun ip measurableSet_Ioi).mpr (integrableOn_exp_mul_complex_Ioi pb _),
      (integrableOn_congr_fun im measurableSet_Iic).mpr (integrableOn_exp_mul_complex_Iic pa _)⟩
  rw [Real.fourier_real_eq_integral_exp_smul]
  change (∫ t,h t)=_
  rw [←integral_add_compl measurableSet_Ioi hi,compl_Ioi,setIntegral_congr_fun measurableSet_Ioi ip,
    setIntegral_congr_fun measurableSet_Iic im,integral_exp_mul_complex_Ioi pb,integral_exp_mul_complex_Iic pa]
  have hA : A≠0 := fun e => by rw [e] at pa; exact lt_irrefl 0 pa
  have hB : B≠0 := fun e => by rw [e] at pb; exact lt_irrefl 0 pb
  have hw : (w:ℂ)^2+1 ≠ 0 := by exact_mod_cast (by positivity : w^2+1≠0)
  simp only [ofReal_zero,mul_zero,exp_zero,cauchyPDFReal,NNReal.coe_one,mul_one,sub_zero,one_pow,ofReal_mul,ofReal_inv,ofReal_add,ofReal_pow,ofReal_one]
  field_simp [hA,hB,hw,Real.pi_ne_zero]
  unfold A B a; push_cast
  ring_nf; simp [I_sq] <;> ring

theorem char_cauchy (t : ℝ) : charFun (cauchyMeasure 0 1) t = (Real.exp (-|t|) : ℝ) := by
  let f := fun x : ℝ => (cauchyPDFReal 0 1 x : ℂ)
  have ff : 𝓕 spectral=f := funext cauchy_spectral
  have if' : Integrable f := (integrable_cauchyPDFReal 0).ofReal
  have cont : Continuous spectral := by unfold spectral; fun_prop
  have inv := congrFun (cont.fourierInv_fourier_eq spectral_int (ff ▸ if')) (t/(2*Real.pi))
  rw [ff,Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul] at inv
  rw [charFun_apply_real,cauchyMeasure_of_scale_ne_zero _ one_ne_zero,integral_withDensity_eq_integral_toReal_smul
    (measurable_cauchyPDF _ _) (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ x : ℝ,exp (↑(-2*Real.pi*x* -(t/(2*Real.pi))) * I) • f x := by
      apply integral_congr_ae; filter_upwards with x
      rw [cauchyPDF,ENNReal.toReal_ofReal (cauchyPDF_pos _ one_ne_zero x).le]
      simp only [f,Complex.real_smul,smul_eq_mul]
      have e : -2*Real.pi*x* -(t/(2*Real.pi))=t*x := by field_simp
      rw [e]; push_cast; ring_nf
    _ = spectral (t/(2*Real.pi)) := inv
    _ = _ := by
      unfold spectral
      rw [abs_div,abs_of_pos (by positivity : 0<2*Real.pi)]
      congr 2; field_simp

end NagyStable
end

section
namespace BanachMagnitude
open MeasureTheory ProbabilityTheory Set Real
open scoped InnerProductSpace Topology
abbrev standardCauchy : Measure ℝ := cauchyMeasure 0 1
def cauchyMoment (p : ℝ) : ℝ := ∫ x : ℝ,|x|^p ∂standardCauchy

theorem cauchy_weight_integrable {p : ℝ} (p0 : 0≤p) (p1 : p<1) :
    Integrable (fun x : ℝ => |x|^p*cauchyPDFReal 0 1 x) := by
  let f (r : ℝ) := r^p*(π⁻¹*(r^2+1)⁻¹)
  have cont : Continuous f := by
    have invc : Continuous (fun r : ℝ => (r^2+1)⁻¹) :=
      (show Continuous (fun r : ℝ => r^2+1) by fun_prop).inv₀ (fun r => by positivity)
    exact (continuous_rpow_const p0).mul (continuous_const.mul invc)
  have inn : IntegrableOn f (Ioc 0 1) :=
    (cont.continuousOn.integrableOn_compact (K := Icc 0 1) isCompact_Icc).mono_set Ioc_subset_Icc_self
  have out : IntegrableOn f (Ioi 1) := by
    have bound := (integrableOn_Ioi_rpow_of_lt (show p-2 < -1 by linarith) zero_lt_one).const_mul π⁻¹
    apply bound.mono' cont.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1:ℝ)))] with r hr
    have rp : 0<r := lt_trans zero_lt_one hr
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤f r from by dsimp [f];positivity)]
    change r^p*(π⁻¹*(r^2+1)⁻¹)≤π⁻¹*r^(p-2)
    rw [Real.rpow_sub rp,Real.rpow_two]
    have ii : (r^2+1)⁻¹≤(r^2)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    calc
      _ ≤ r^p*(π⁻¹*(r^2)⁻¹) := by gcongr
      _ = _ := by ring
  have pos : IntegrableOn f (Ioi 0) := by
    rw [←Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ),integrableOn_union];exact ⟨inn,out⟩
  have all : Integrable (fun x : ℝ => f ‖x‖) := by
    apply (integrable_fun_norm_addHaar volume (f := f)).2
    simpa using pos
  simpa [f,Real.norm_eq_abs,cauchyPDFReal] using all

theorem cauchy_moment_integrable {p : ℝ} (p0 : 0≤p) (p1 : p<1) :
    Integrable (fun x : ℝ => |x|^p) standardCauchy := by
  rw [standardCauchy,cauchyMeasure_of_scale_ne_zero _ one_ne_zero,
    integrable_withDensity_iff (measurable_cauchyPDF _ _) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simpa [cauchyPDF,ENNReal.toReal_ofReal (cauchyPDF_pos 0 one_ne_zero _).le] using cauchy_weight_integrable p0 p1

theorem cauchy_moment_pos {p : ℝ} (p0 : 0≤p) (p1 : p<1) : 0<cauchyMoment p := by
  unfold cauchyMoment standardCauchy
  rw [cauchyMeasure_of_scale_ne_zero _ one_ne_zero,integral_withDensity_eq_integral_toReal_smul
    (measurable_cauchyPDF _ _) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [cauchyPDF,ENNReal.toReal_ofReal (cauchyPDF_pos 0 one_ne_zero _).le,smul_eq_mul]
  simp_rw [mul_comm (cauchyPDFReal 0 1 _)]
  apply (integral_pos_iff_support_of_nonneg (fun x => mul_nonneg (Real.rpow_nonneg (abs_nonneg x) _) (cauchyPDF_pos 0 one_ne_zero x).le)
    (cauchy_weight_integrable p0 p1)).2
  apply (show 0<volume (Ioo (1:ℝ) 2) by simp).trans_le (measure_mono _)
  intro x hx
  exact (mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr (ne_of_gt (lt_trans zero_lt_one hx.1))) _) (cauchyPDF_pos 0 one_ne_zero x)).ne'

theorem abs_moment_of_char_cauchy (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : ∀ t : ℝ,charFun μ t=(Real.exp (-|t|):ℂ)) {p : ℝ} (p0 : 0≤p) (p1 : p<1) :
    Integrable (fun x : ℝ => |x|^p) μ ∧ 0<∫ x : ℝ,|x|^p ∂μ := by
  have eq : μ=standardCauchy := Measure.ext_of_charFun (funext fun t => (h t).trans (NagyStable.char_cauchy t).symm)
  rw [eq]
  exact ⟨cauchy_moment_integrable p0 p1,cauchy_moment_pos p0 p1⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem projection_law (ν : Measure E) [IsProbabilityMeasure ν] (N : E→ℝ)
    (hn : ∀ x,0≤N x) (hom : ∀ t x, N (t • x)=|t| * N x)
    (ch : ∀ x,charFun ν x=(Real.exp (-N x):ℂ)) (x : E) :
    ν.map (fun u => ⟪x,u⟫_ℝ)=standardCauchy.map (fun t : ℝ => N x*t) := by
  apply Measure.ext_of_charFun;funext t
  rw [charFun_map_mul,NagyStable.char_cauchy,abs_mul,abs_of_nonneg (hn x)]
  have q : charFun (ν.map (fun u => ⟪x,u⟫_ℝ)) t=charFun ν (t • x) := by
    rw [charFun_apply_real,charFun_apply,integral_map (by fun_prop) (by fun_prop)]
    apply integral_congr_ae;apply ae_of_all;intro u
    simp [real_inner_smul_right,real_inner_comm x u]
  rw [q,ch,hom,mul_comm]

theorem projection_moment (ν : Measure E) [IsProbabilityMeasure ν] (N : E→ℝ)
    (hn : ∀ x,0≤N x) (hom : ∀ t x,N (t • x)=|t| * N x)
    (ch : ∀ x,charFun ν x=(Real.exp (-N x):ℂ)) (x : E) {p : ℝ}
    (p0 : 0≤p) (p1 : p<1) :
    Integrable (fun u => |⟪x,u⟫_ℝ|^p) ν ∧
    (∫ u,|⟪x,u⟫_ℝ|^p ∂ν)=cauchyMoment p*(N x)^p := by
  let g (t : ℝ) := |t|^p
  have hN (t : ℝ) : g (N x*t)=(N x)^p*g t := by simp [g,abs_mul,abs_of_nonneg (hn x),Real.mul_rpow (hn x) (abs_nonneg t)]
  have law := projection_law ν N hn hom ch x
  have meas : AEStronglyMeasurable g (ν.map (fun u => ⟪x,u⟫_ℝ)) := by unfold g;fun_prop
  have meas' : AEStronglyMeasurable g (standardCauchy.map (fun t : ℝ => N x*t)) := by unfold g;fun_prop
  constructor
  · apply (integrable_map_measure meas (by fun_prop)).mp
    rw [law]
    apply (integrable_map_measure meas' (by fun_prop)).mpr
    change Integrable (fun t : ℝ => g (N x*t)) standardCauchy
    simp_rw [hN]
    exact (cauchy_moment_integrable p0 p1).const_mul ((N x)^p)
  · change (∫ u,g (⟪x,u⟫_ℝ) ∂ν)=_
    rw [←integral_map (by fun_prop) meas,law,integral_map (by fun_prop) meas']
    change (∫ t : ℝ,g (N x*t) ∂standardCauchy)=_
    simp_rw [hN]
    rw [integral_const_mul,mul_comm]
    rfl
end BanachMagnitude
end

section
namespace BanachMagnitude
open Finset MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace
variable {d : ℕ}
abbrev SpectralSpace (d : ℕ) := EuclideanSpace ℝ (Fin d)

def sphereDirection (u : SpectralSpace d) := ‖u‖⁻¹ • u
theorem direction_norm (u : SpectralSpace d) : ‖sphereDirection u‖ ≤ 1 := by
  by_cases h : u=0
  · simp [h,sphereDirection]
  · simp [sphereDirection,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,h]
theorem measurable_direction : Measurable (sphereDirection : SpectralSpace d → SpectralSpace d) := by
  unfold sphereDirection; fun_prop
theorem reconstruct_direction (u : SpectralSpace d) : ‖u‖ • sphereDirection u = u := by
  by_cases h : u=0
  · simp [h,sphereDirection]
  · simp [sphereDirection,smul_smul,h]
theorem pow_direction (x u : SpectralSpace d) {p : ℝ} (hp : 0<p) :
    |inner ℝ x (sphereDirection u)|^p * ‖u‖^p = |inner ℝ x u|^p := by
  have h := congrArg (fun v => |inner ℝ x v|^p) (reconstruct_direction u)
  rw [←Real.mul_rpow (abs_nonneg _) (norm_nonneg u)]
  simpa only [real_inner_smul_right,abs_mul,abs_norm,mul_comm] using h

theorem norm_rpow_coordinate_bound (u : SpectralSpace d) {p : ℝ} (hp : 0<p) (h1 : p≤1) :
    ‖u‖^p ≤ ∑ i, |u i|^p := by
  have iden : u = ∑ i, EuclideanSpace.single i (u i) := by
    ext j; simp [EuclideanSpace.single,PiLp.single_apply,PiLp.proj_apply,←map_sum]
  have first : ‖u‖ ≤ ∑ i, |u i| := by
    calc ‖u‖ = ‖∑ i,EuclideanSpace.single i (u i)‖ := congrArg norm iden
         _ ≤ ∑ i, ‖EuclideanSpace.single i (u i)‖ := norm_sum_le _ _
         _ = _ := by simp [EuclideanSpace.single,PiLp.norm_single,Real.norm_eq_abs]
  apply (Real.rpow_le_rpow (norm_nonneg _) first hp.le).trans
  generalize (univ : Finset (Fin d)) = S
  induction S using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp.ne']
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (Real.rpow_add_le_add_rpow (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _) hp.le h1).trans
      (add_le_add_right ih _)

theorem powers_uniform (M : ℝ) {ε : ℝ} (hε : 0<ε) :
    ∃ δ>0, ∀ t∈Icc (0:ℝ) M, ∀ p∈Icc (1/2:ℝ) 1, |p-1|<δ → |t^p-t|<ε := by
  let K := Icc (0:ℝ) M ×ˢ Icc (1/2:ℝ) 1
  have hc : ContinuousOn (fun z : ℝ×ℝ => z.1^z.2) K := fun z hz =>
    (Real.continuousAt_rpow_of_pos z (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hz.2.1)).continuousWithinAt
  obtain ⟨δ,hδ,H⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hc) ε hε
  refine ⟨δ,hδ,fun t ht p hp h => ?_⟩
  simpa only [Real.rpow_one,Real.dist_eq] using H (x:=(t,p)) ⟨ht,hp⟩
    (y:=(t,(1:ℝ))) ⟨ht,by norm_num⟩ (by simpa only [dist_prod_same_left,Real.dist_eq] using h)

end BanachMagnitude
end

section
namespace BanachMagnitude
open Finset MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace
variable {d : ℕ}

structure PowerProjections (ν : Measure (SpectralSpace d)) (N : SpectralSpace d → ℝ) where
  nonneg (x) : 0≤N x
  moment : ℝ → ℝ
  pos {p : ℝ} (p0 : 0<p) (p1 : p<1) : 0<moment p
  finite (x) {p : ℝ} (p0 : 0<p) (p1 : p<1) :
    Integrable (fun u => |inner ℝ x u|^p) ν
  value (x) {p : ℝ} (p0 : 0<p) (p1 : p<1) :
    ∫ u, |inner ℝ x u|^p ∂ν = moment p*(N x)^p

namespace PowerProjections
variable {ν : Measure (SpectralSpace d)} {N : SpectralSpace d → ℝ} (m : PowerProjections ν N)
def radialWeight (p : ℝ) (u : SpectralSpace d) := ‖u‖^p / m.moment p
def coordinateBudget (_m : PowerProjections ν N) := ∑ i : Fin d, (1 + N (EuclideanSpace.single i 1))
theorem budget_nonneg : 0≤m.coordinateBudget := sum_nonneg fun _ _ => add_nonneg zero_le_one (m.nonneg _)
theorem weight_nonneg {p : ℝ} (p0 : 0<p) (p1 : p<1) (u) : 0≤m.radialWeight p u :=
  div_nonneg (rpow_nonneg (norm_nonneg _) _) (m.pos p0 p1).le
theorem weight_measurable (p : ℝ) : Measurable (m.radialWeight p) := by unfold radialWeight; fun_prop
include m in
theorem coordinate_integrable (i : Fin d) {p : ℝ} (p0 : 0<p) (p1 : p<1) :
    Integrable (fun u : SpectralSpace d => |u i|^p) ν := by
  simpa only [EuclideanSpace.inner_single_left,starRingEnd_apply,star_trivial,one_mul] using
    m.finite (EuclideanSpace.single i 1) p0 p1
theorem weight_integrable {p : ℝ} (p0 : 0<p) (p1 : p<1) : Integrable (m.radialWeight p) ν := by
  have H : Integrable (fun u : SpectralSpace d => ‖u‖^p) ν := by
    apply (integrable_finsetSum univ (fun i _ => m.coordinate_integrable i p0 p1)).mono'
      (by fun_prop)
    exact ae_of_all _ fun u => by simpa only [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (norm_nonneg _) _)] using norm_rpow_coordinate_bound u p0 p1.le
  exact H.div_const _
theorem weight_budget {p : ℝ} (p0 : 0<p) (p1 : p<1) :
    ∫ u,m.radialWeight p u ∂ν ≤ m.coordinateBudget := by
  have ci i := m.coordinate_integrable i p0 p1
  have hp i : ∫ u : SpectralSpace d, |u i|^p ∂ν = m.moment p * (N (EuclideanSpace.single i 1))^p := by
    simpa only [EuclideanSpace.inner_single_left,starRingEnd_apply,star_trivial,one_mul] using
      m.value (EuclideanSpace.single i 1) p0 p1
  calc
    _ ≤ ∫ u : SpectralSpace d, (∑ i, |u i|^p) / m.moment p ∂ν :=
      integral_mono (m.weight_integrable p0 p1) ((integrable_finsetSum _ (fun i _ => ci i)).div_const _)
        (fun u => div_le_div_of_nonneg_right (norm_rpow_coordinate_bound u p0 p1.le) (m.pos p0 p1).le)
    _ = ∑ i, (N (EuclideanSpace.single i 1))^p := by
      rw [integral_div,integral_finsetSum _ (fun i _ => ci i)]
      simp_rw [hp]; rw [←mul_sum,mul_div_cancel_left₀ _ (m.pos p0 p1).ne']
    _ ≤ _ := by
      apply sum_le_sum; intro i _
      let b := N (EuclideanSpace.single i 1)
      change b^p ≤ 1+b
      rcases le_total b 1 with h|h
      · have := rpow_le_one (m.nonneg _) h p0.le; linarith [m.nonneg (EuclideanSpace.single i 1)]
      · linarith [rpow_le_self_of_one_le h p1.le]

def coordinateFeature (p : ℝ) (x u : SpectralSpace d) := inner ℝ x (sphereDirection u) * m.radialWeight p u
theorem feature_measurable (p : ℝ) (x : SpectralSpace d) : Measurable (m.coordinateFeature p x) := by
  unfold coordinateFeature; exact (measurable_const.inner measurable_direction).mul (m.weight_measurable _)
theorem feature_bound {p : ℝ} (p0 : 0<p) (p1 : p<1) (x u : SpectralSpace d) :
    |m.coordinateFeature p x u| ≤ ‖x‖ * m.radialWeight p u := by
  have nn := m.weight_nonneg p0 p1 u
  rw [coordinateFeature,abs_mul,abs_of_nonneg nn]
  apply mul_le_mul_of_nonneg_right _ nn
  exact (abs_real_inner_le_norm x _).trans (mul_le_of_le_one_right (norm_nonneg _) (direction_norm u))
theorem feature_integrable {p : ℝ} (p0 : 0<p) (p1 : p<1) (x : SpectralSpace d) :
    Integrable (m.coordinateFeature p x) ν :=
  ((m.weight_integrable p0 p1).const_mul ‖x‖).mono' (m.feature_measurable _ _).aestronglyMeasurable
    (ae_of_all _ fun u => m.feature_bound p0 p1 x u)

def exponent (n : ℕ) := 1 - 1/((n:ℝ)+2)
theorem exponent_mem (n : ℕ) : 1/2 ≤ exponent n ∧ exponent n < 1 := by
  unfold exponent; constructor
  · have h : 1 / ((n:ℝ)+2) ≤ 1/2 := by gcongr <;> linarith [Nat.cast_nonneg (α:=ℝ) n]
    linarith
  · have h : 0 < 1 / ((n:ℝ)+2) := by positivity
    linarith
theorem exponent_tendsto : Tendsto exponent atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop := tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  change Tendsto (fun n : ℕ => 1-1/((n:ℝ)+2)) atTop (𝓝 1)
  simpa only [one_div,sub_zero,Function.comp_apply] using (tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_inv_atTop_zero.comp h)

end PowerProjections
end BanachMagnitude
end

section
namespace BanachMagnitude
open Finset MeasureTheory Real
variable {I J : Type*} [Fintype I] [DecidableEq J]

def cutDistance (S : Finset J) (w : J→ℝ) (side : J→I→Bool) (i j : I) :=
  ∑ b∈S, if side b i=side b j then 0 else w b
def cutEnergy (S : Finset J) (w : J→ℝ) (side : J→I→Bool) (a : I→ℝ) :=
  ∑ i,∑ j,a i*a j*exp (-cutDistance S w side i j)

theorem cut_energy_bound (S : Finset J) (w : J→ℝ) (hw : ∀ b,0≤w b) (side : J→I→Bool) (a : I→ℝ) :
    exp (-(∑ b∈S,w b))*(∑ i,a i)^2 ≤ cutEnergy S w side a := by
  classical
  induction S using Finset.induction_on generalizing a with
  | empty =>
    simp only [sum_empty,neg_zero,Real.exp_zero,one_mul,cutEnergy,cutDistance,mul_one]
    rw [sq,sum_mul]; simp only [mul_sum]
    exact le_rfl
  | @insert b S hB ih =>
    let p := exp (-w b)
    let projection (t : Bool) := fun i => if side b i=t then a i else 0
    have hp : 0≤p := (exp_pos _).le
    have hq : 0≤1-p := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (hw b)))
    have nn (t) : 0≤cutEnergy S w side (projection t) :=
      (mul_nonneg (exp_pos _).le (sq_nonneg _)).trans (ih (projection t))
    have split : cutEnergy (insert b S) w side a = p*cutEnergy S w side a +
        (1-p)*(cutEnergy S w side (projection false)+cutEnergy S w side (projection true)) := by
      unfold cutEnergy
      simp only [mul_add,mul_sum,←sum_add_distrib]
      apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro j _
      simp only [cutDistance,sum_insert hB,neg_add,Real.exp_add]
      cases h1 : side b i <;> cases h2 : side b j <;> simp [h1,h2,projection,p] <;> ring
    rw [sum_insert hB,neg_add,Real.exp_add,split,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih a) hp).trans (le_add_of_nonneg_right (mul_nonneg hq (add_nonneg (nn false) (nn true))))

theorem measurable_cut_bound {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] (flags : Ω → I → Bool) (hm : Measurable flags) (a : I → ℝ) :
    exp (-ν.real Set.univ)*(∑ i,a i)^2 ≤
      ∑ i, ∑ j, a i*a j*exp (-ν.real {z | flags z i ≠ flags z j}) := by
  classical
  let w (b : I → Bool) := ν.real (flags ⁻¹' {b})
  have parts (S : Finset (I → Bool)) : ∑ b∈S, w b = ν.real (flags ⁻¹' (S : Set (I → Bool))) :=
    sum_measureReal_preimage_singleton S (fun b _ => hm (measurableSet_singleton b))
  have total : ∑ b, w b = ν.real Set.univ := by simpa using parts univ
  have dis (i j : I) : cutDistance univ w id i j = ν.real {z | flags z i ≠ flags z j} := by
    unfold cutDistance
    simpa [sum_filter] using parts (univ.filter (fun b : I → Bool => b i ≠ b j))
  simpa only [cutEnergy,total,dis] using cut_energy_bound univ w (fun _ => measureReal_nonneg) id a

end BanachMagnitude
end

section
namespace BanachMagnitude
open Finset MeasureTheory Real Set Filter
open scoped ENNReal
variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]

def cutStrip (f g : Ω → ℝ) := {z : Ω × ℝ | f z.1 < z.2 ∧ z.2 ≤ g z.1}
theorem cutStrip_meas {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet (cutStrip f g) :=
  (measurableSet_lt (hf.comp measurable_fst) measurable_snd).inter
    (measurableSet_le measurable_snd (hg.comp measurable_fst))

theorem cutStrip_volume (μ : Measure Ω) {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hi : Integrable (g-f) μ) (hfg : f ≤ g) :
    μ.prod volume (cutStrip f g) = ENNReal.ofReal (∫ z, (g z - f z) ∂μ) := by
  change μ.prod volume (cutStrip f g) = ENNReal.ofReal (∫ z, (g-f) z ∂μ)
  rw [Measure.prod_apply (cutStrip_meas hf hg),ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun z => sub_nonneg.mpr (hfg z))]
  apply lintegral_congr; intro z
  have h : Prod.mk z ⁻¹' cutStrip f g = Ioc (f z) (g z) := by ext y; rfl
  rw [h,Real.volume_Ioc]; rfl

theorem layer_energy_bound (μ : Measure Ω) (f : I → Ω → ℝ) (g : Ω → ℝ)
    (hf : ∀ i, Measurable (f i)) (hfi : ∀ i, Integrable (f i) μ)
    (hg : Measurable g) (hgi : Integrable g μ) (hn : ∀ z, 0 ≤ g z)
    (bound : ∀ i z, |f i z| ≤ g z) (a : I → ℝ) :
    exp (-(2*∫ z,g z ∂μ))*(∑ i,a i)^2 ≤
      ∑ i, ∑ j, a i*a j*exp (-(∫ z, |f i z-f j z| ∂μ)) := by
  classical
  let ν := (μ.prod volume).restrict (cutStrip (-g) g)
  have total : ν univ = ENNReal.ofReal (2*∫ z,g z ∂μ) := by
    change (μ.prod volume).restrict _ univ = _
    rw [Measure.restrict_apply_univ,cutStrip_volume μ hg.neg hg (hgi.sub hgi.neg)
      (fun z => neg_le_self (hn z))]
    congr 1
    simp_rw [Pi.neg_apply,sub_neg_eq_add]
    rw [integral_add hgi hgi]; ring
  letI : IsFiniteMeasure ν := ⟨by rw [total]; exact ENNReal.ofReal_lt_top⟩
  let flags (z : Ω × ℝ) (i : I) : Bool := decide (z.2 ≤ f i z.1)
  have hm : Measurable flags := Measurable.of_eval fun i => measurable_to_bool (by
    have eq : (fun z : Ω × ℝ => flags z i) ⁻¹' {true} = {z | z.2 ≤ f i z.1} := by ext; simp [flags]
    rw [eq]
    exact measurableSet_le measurable_snd ((hf i).comp measurable_fst))
  have cut (i j : I) : ν.real {z | flags z i ≠ flags z j} = ∫ z, |f i z-f j z| ∂μ := by
    let lo := f i ⊓ f j
    let hi := f i ⊔ f j
    have eqset : {z | flags z i ≠ flags z j} = cutStrip lo hi := by
      ext z
      change (decide (z.2 ≤ f i z.1) ≠ decide (z.2 ≤ f j z.1)) ↔
        min (f i z.1) (f j z.1) < z.2 ∧ z.2 ≤ max (f i z.1) (f j z.1)
      by_cases hi' : z.2 ≤ f i z.1 <;> by_cases hj' : z.2 ≤ f j z.1 <;>
        simp [hi',hj',min_lt_iff,le_max_iff,lt_iff_not_ge,-not_le]
    have sub : cutStrip lo hi ⊆ cutStrip (-g) g := by
      intro z hz
      obtain ⟨hl,hu⟩ := hz
      have bi := abs_le.mp (bound i z.1)
      have bj := abs_le.mp (bound j z.1)
      exact ⟨lt_of_le_of_lt (le_min bi.1 bj.1) hl,hu.trans (max_le bi.2 bj.2)⟩
    have diff : hi - lo = fun z => |f i z-f j z| := by
      funext z
      change max (f i z) (f j z) - min (f i z) (f j z) = |f i z-f j z|
      cases le_total (f i z) (f j z) with
      | inl h => simp [max_eq_right h,min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
      | inr h => simp [max_eq_left h,min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
    have it : Integrable (hi-lo) μ := diff ▸ ((hfi i).sub (hfi j)).abs
    rw [eqset,measureReal_def]
    change (((μ.prod volume).restrict (cutStrip (-g) g)) (cutStrip lo hi)).toReal = _
    rw [Measure.restrict_apply (cutStrip_meas (f:=lo) (g:=hi) ((hf i).min (hf j)) ((hf i).max (hf j))),
      inter_eq_left.mpr sub,cutStrip_volume (f:=lo) (g:=hi) μ ((hf i).min (hf j)) ((hf i).max (hf j)) it
        (inf_le_left.trans le_sup_left)]
    change (ENNReal.ofReal (∫ z,(hi-lo) z ∂μ)).toReal = _
    rw [diff,ENNReal.toReal_ofReal (integral_nonneg (fun z => abs_nonneg _))]
  have mass : ν.real univ = 2*∫ z,g z ∂μ := by
    rw [measureReal_def,total,ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (integral_nonneg hn))]
  simpa only [mass,cut] using measurable_cut_bound ν flags hm a
end BanachMagnitude
end

section
namespace BanachMagnitude.PowerProjections
open Finset MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace
variable {d : ℕ} {ν : Measure (SpectralSpace d)} {N : SpectralSpace d → ℝ} (m : PowerProjections ν N)

theorem feature_error (x : SpectralSpace d) {p η : ℝ} (p0 : 0<p) (p1 : p<1) (hη : 0≤η)
    (uniform : ∀ t∈Icc (0:ℝ) ‖x‖, |t^p-t|≤η) :
    |(∫ u, |m.coordinateFeature p x u| ∂ν) - (N x)^p| ≤ η * m.coordinateBudget := by
  let q (u : SpectralSpace d) := |inner ℝ x u|^p /m.moment p
  have qi : Integrable q ν := (m.finite x p0 p1).div_const _
  have qv : ∫ u,q u ∂ν = (N x)^p := by
    simp only [q,integral_div,m.value x p0 p1,mul_div_cancel_left₀ _ (m.pos p0 p1).ne']
  have bound (u : SpectralSpace d) :
      ‖|m.coordinateFeature p x u| - q u‖ ≤ η*m.radialWeight p u := by
    let t := |inner ℝ x (sphereDirection u)|
    have ht : t∈Icc (0:ℝ) ‖x‖ := ⟨abs_nonneg _,(abs_real_inner_le_norm x _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (direction_norm u))⟩
    have hq : q u = t^p*m.radialWeight p u := by
      unfold q radialWeight t; rw [←pow_direction x u p0]; ring
    rw [hq,coordinateFeature,abs_mul,abs_of_nonneg (m.weight_nonneg p0 p1 u)]
    change |t*m.radialWeight p u-t^p*m.radialWeight p u| ≤ _
    rw [←sub_mul,abs_mul,abs_of_nonneg (m.weight_nonneg p0 p1 u),abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (uniform _ ht) (m.weight_nonneg p0 p1 u)
  have h := norm_integral_le_of_norm_le ((m.weight_integrable p0 p1).const_mul η)
    (ae_of_all _ bound)
  rw [integral_sub (m.feature_integrable p0 p1 x).abs qi,qv,Real.norm_eq_abs,integral_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left (m.weight_budget p0 p1) hη)

theorem feature_convergence (x : SpectralSpace d) :
    Tendsto (fun n => ∫ u, |m.coordinateFeature (exponent n) x u| ∂ν) atTop (𝓝 (N x)) := by
  have ep (n) : 0<exponent n := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (exponent_mem n).1
  have approx : Tendsto (fun n => (∫ u, |m.coordinateFeature (exponent n) x u| ∂ν) - (N x)^(exponent n))
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let η := ε/(m.coordinateBudget+1)
    have hη : 0<η := div_pos hε (by linarith [m.budget_nonneg])
    obtain ⟨δ,hδ,H⟩ := powers_uniform ‖x‖ hη
    filter_upwards [Metric.tendsto_nhds.mp exponent_tendsto δ hδ] with n hn
    rw [Real.dist_eq,sub_zero]
    have hb := m.feature_error x (ep n) (exponent_mem n).2 hη.le (fun t ht =>
      (H t ht (exponent n) ⟨(exponent_mem n).1,(exponent_mem n).2.le⟩ hn).le)
    apply hb.trans_lt
    have : η*(m.coordinateBudget+1)=ε := div_mul_cancel₀ _ (by linarith [m.budget_nonneg])
    linarith
  have hh := (tendsto_const_nhds (x:=N x)).rpow exponent_tendsto (Or.inr zero_lt_one)
  simpa only [sub_add_cancel,zero_add,Real.rpow_one] using approx.add hh

theorem bounded_signed_energy {n : ℕ} (R : ℝ) (hR : 0≤R) (x : Fin n → SpectralSpace d)
    (hx : ∀ i, ‖x i‖ ≤ R) (a : Fin n → ℝ) :
    exp (-(2*R*m.coordinateBudget))*(∑ i,a i)^2 ≤ ∑ i,∑ j,a i*a j*exp (-(N (x i-x j))) := by
  have one (k) :
      exp (-(2*R*m.coordinateBudget))*(∑ i,a i)^2 ≤
        ∑ i,∑ j,a i*a j*exp (-(∫ u, |m.coordinateFeature (exponent k) (x i-x j) u| ∂ν)) := by
    let p := exponent k
    have hp : 0<p := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (exponent_mem k).1
    have hp' : p<1 := (exponent_mem k).2
    have H := layer_energy_bound ν (fun i => m.coordinateFeature p (x i)) (fun u => R*m.radialWeight p u)
      (fun i => m.feature_measurable p _) (fun i => m.feature_integrable hp hp' _)
      (measurable_const.mul (m.weight_measurable p)) ((m.weight_integrable hp hp').const_mul R)
      (fun u => mul_nonneg hR (m.weight_nonneg hp hp' u))
      (fun i u => (m.feature_bound hp hp' _ _).trans (mul_le_mul_of_nonneg_right (hx i) (m.weight_nonneg hp hp' u))) a
    simp only [integral_const_mul] at H
    have hleft := mul_le_mul_of_nonneg_left (m.weight_budget hp hp') (mul_nonneg (by norm_num : (0:ℝ)≤2) hR)
    apply (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hleft)) (sq_nonneg _)).trans
    simpa only [p,coordinateFeature,inner_sub_left,sub_mul,mul_assoc] using H
  refine le_of_tendsto_of_tendsto' (b:=atTop (α:=ℕ)) tendsto_const_nhds ?_ one
  apply tendsto_finsetSum; intro i _
  apply tendsto_finsetSum; intro j _
  exact tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp (m.feature_convergence (x i-x j)).neg)

end BanachMagnitude.PowerProjections
end

section
namespace BanachMagnitude
open Set MeasureTheory Finset Real
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {d : ℕ}

def powerProjectionsOfNorm (e : SpectralSpace d ≃L[ℝ] X)
    (ν : Measure (SpectralSpace d)) [IsProbabilityMeasure ν]
    (ch : ∀ z,charFun ν z=(exp (-‖e z‖):ℂ)) : PowerProjections ν (fun z => ‖e z‖) := by
  have hom (t : ℝ) (z : SpectralSpace d) : ‖e (t • z)‖=|t| * ‖e z‖ := by simp [norm_smul,Real.norm_eq_abs]
  have M := projection_moment ν (fun x => ‖e x‖) (fun _ => norm_nonneg _) hom ch
  exact ⟨fun _ => norm_nonneg _,cauchyMoment,
    fun {_p} p0 p1 => cauchy_moment_pos p0.le p1,
    fun x {_p} p0 p1 => (M x p0.le p1).1,fun x {_p} p0 p1 => (M x p0.le p1).2⟩

/-- In finite dimensions, every bounded subset of a real space of negative type has
bounded positive reciprocal finite-test energies, at every nonnegative distance scale. -/
theorem finite_dimensional_bounded_magnitude [FiniteDimensional ℝ X] (hn : distanceNegative X)
    {K : Set X} (hK : Bornology.IsBounded K) {t : ℝ} (ht : 0≤t) :
    BddAbove (ratios K t) := by
  let e : SpectralSpace (Module.finrank ℝ X) ≃L[ℝ] X := (toEuclidean : X ≃L[ℝ] _).symm
  obtain ⟨ν,hν,ch⟩ := spectral_probability e hn
  let : IsProbabilityMeasure ν := hν
  let m := powerProjectionsOfNorm e ν ch
  exact ratios_bdd_of_coordinate_energy e m.coordinateBudget
    (fun R hR x hx a => m.bounded_signed_energy R hR x hx a) hK ht

theorem finite_dimensional_compact_magnitude [FiniteDimensional ℝ X] (hn : distanceNegative X)
    {K : Set X} (hK : IsCompact K) {t : ℝ} (ht : 0<t) : BddAbove (ratios K t) :=
  finite_dimensional_bounded_magnitude hn hK.isBounded ht.le

end BanachMagnitude
end

section
namespace BanachEuclidean
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
abbrev Cum (n : ℕ) := Fin n → ℝ
abbrev Hn (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev law (n : ℕ) : Measure (Cum n) := Measure.pi fun _ => gaussianReal 0 1

def signFlip {n : ℕ} (i : Fin n) (x : Cum n) (j : Fin n) : ℝ := if j=i then -x j else x j

theorem flip_preserves {n : ℕ} (i : Fin n) : MeasurePreserving (signFlip i) (law n) (law n) := by
  apply measurePreserving_pi (fun _ => gaussianReal 0 1) (fun _ => gaussianReal 0 1)
    (f:=fun j x => if j=i then -x else x)
  intro j
  by_cases h : j=i
  · simp only [h,ite_true]
    exact ⟨measurable_neg,by simp [gaussianReal_map_neg]⟩
  · simp only [h,ite_false]
    exact MeasurePreserving.id _

def flipEquiv {n : ℕ} (i : Fin n) : Cum n ≃ᵐ Cum n where
  toFun := signFlip i
  invFun := signFlip i
  left_inv x := by ext j; by_cases h : j=i <;> simp [signFlip,h]
  right_inv x := by ext j; by_cases h : j=i <;> simp [signFlip,h]
  measurable_toFun := (flip_preserves i).measurable
  measurable_invFun := (flip_preserves i).measurable

def firstLarge {n : ℕ} (T : ℝ) (i : Fin n) : Set (Cum n) :=
  {x | T< |x i| ∧ ∀ j < i, |x j|≤T}

theorem firstLarge_measurable {n : ℕ} (T : ℝ) (i : Fin n) : MeasurableSet (firstLarge T i) := by
  have eq : firstLarge T i = {x : Cum n | T< |x i|} ∩ ⋂ j : Fin n, ⋂ (_ : j < i), {x : Cum n | |x j|≤T} := by ext; simp [firstLarge]
  rw [eq]
  exact (measurableSet_lt measurable_const (continuous_abs.comp (continuous_apply i)).measurable).inter
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => measurableSet_le (continuous_abs.comp (continuous_apply j)).measurable measurable_const)

theorem firstLarge_disjoint {n : ℕ} (T : ℝ) : Pairwise (Function.onFun Disjoint (firstLarge (n:=n) T)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  rcases lt_or_gt_of_ne hij with h|h
  · exact (hj.2 i h).not_gt hi.1
  · exact (hi.2 j h).not_gt hj.1

theorem firstLarge_preimage {n : ℕ} (T : ℝ) (i : Fin n) :
    signFlip i ⁻¹' firstLarge T i = firstLarge T i := by
  have a (x : Cum n) (j : Fin n) : |signFlip i x j|=|x j| := by by_cases h : j=i <;> simp [signFlip,h]
  ext x
  simp [firstLarge,a]

theorem firstLarge_union {n : ℕ} (T : ℝ) :
    (⋃ i : Fin n,firstLarge T i) = (Set.pi univ fun _ : Fin n => Icc (-T) T)ᶜ := by
  classical
  ext x
  simp only [mem_iUnion,mem_compl_iff,Set.mem_pi,mem_univ,true_implies,mem_Icc]
  constructor
  · rintro ⟨i,hi⟩ h
    exact (abs_le.mpr (h i)).not_gt hi.1
  · intro h
    let S := Finset.univ.filter fun i => T< |x i|
    have ne : S.Nonempty := by
      by_contra nh
      apply h
      intro i
      apply abs_le.mp
      by_contra! big
      exact nh ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,big⟩⟩
    let i := S.min' ne
    refine ⟨i,(Finset.mem_filter.mp (S.min'_mem ne)).2,?_⟩
    intro j hj
    by_contra! big
    exact (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,big⟩)).not_gt hj

theorem firstLarge_prob (T : ℝ) :
    ∃ n : ℕ, 1/2 ≤ (law n).real (⋃ i : Fin n,firstLarge T i) := by
  let μ := gaussianReal 0 1
  let q := μ.real (Icc (-T) T)
  have q0 : 0≤q := ENNReal.toReal_nonneg
  have tail : 0<μ (Ioi T) := by
    apply pos_iff_ne_zero.mpr
    intro h
    have hvol : volume (Ioi T)=0 := gaussianReal_absolutelyContinuous' 0 one_ne_zero h
    exact (isOpen_Ioi.measure_pos volume Set.nonempty_Ioi).ne' hvol
  have incl : Ioi T ⊆ (Icc (-T) T)ᶜ := fun x hx hx' => hx.not_ge hx'.2
  have q1 : q<1 := by
    have hp : 0<μ.real (Icc (-T) T)ᶜ := ENNReal.toReal_pos (tail.trans_le (measure_mono incl)).ne' (measure_ne_top _ _)
    rw [probReal_compl_eq_one_sub measurableSet_Icc] at hp
    dsimp [q]; linarith
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one q0 q1).eventually
    (eventually_lt_nhds (show (0:ℝ)<1/2 by norm_num))).exists
  refine ⟨n,?_⟩
  rw [firstLarge_union,probReal_compl_eq_one_sub (MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Icc))]
  have val : (law n).real (Set.pi univ fun _ : Fin n => Icc (-T) T)=q^n := by
    change ((Measure.pi fun _ : Fin n => μ) (Set.pi univ fun _ => Icc (-T) T)).toReal = _
    rw [Measure.pi_pi]; simp [q,Measure.real]
  rw [val]
  linarith

end BanachEuclidean

namespace BanachEuclidean
open MeasureTheory ProbabilityTheory Set Filter Topology
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem reflection_width {n : ℕ} (B : Hn n →L[ℝ] X) (hb : ∀ i : Fin n,1/2 < ‖B (EuclideanSpace.single i 1)‖)
    {T : ℝ} (hT : 0≤T) :
    (law n).real (⋃ i : Fin n,firstLarge T i)*T ≤ 2*(∫ x, ‖B x‖ ∂stdGaussian (Hn n)) := by
  let F (x : Cum n) := ‖B (WithLp.toLp 2 x)‖
  have pres : MeasurePreserving (WithLp.toLp 2 : Cum n→ Hn n) (law n) (stdGaussian _) :=
    ⟨by fun_prop,map_pi_eq_stdGaussian⟩
  have ni : Integrable (fun x => ‖B x‖) (stdGaussian (Hn n)) := by
    apply Integrable.mono' ((IsGaussian.integrable_id (μ:=stdGaussian (Hn n))).norm.const_mul ‖B‖)
      B.continuous.norm.measurable.aestronglyMeasurable
    filter_upwards with x
    simpa [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using B.le_opNorm x
  have fi : Integrable F (law n) := pres.integrable_comp_of_integrable ni
  have toInt : (∫ x,F x ∂law n) = (∫ x, ‖B x‖ ∂stdGaussian (Hn n)) := by
    rw [← pres.map_eq,integral_map pres.measurable.aemeasurable B.continuous.norm.measurable.aestronglyMeasurable]
  let S (i : Fin n) := firstLarge T i
  have bound (i : Fin n) : (∫ _ in S i,T ∂law n) ≤ 2*(∫ x in S i,F x ∂law n) := by
    let r := signFlip i
    have rem (x : Cum n) : (WithLp.toLp 2 x : Hn n)-WithLp.toLp 2 (r x) = (2*x i) • EuclideanSpace.single i 1 := by
      ext j
      by_cases h : j=i
      · subst j; simp [r,signFlip]; ring
      · simp [r,signFlip,h,PiLp.single_apply,Ne.symm h]
    have point (x : Cum n) (hx : x∈S i) : T≤ F x+F (r x) := by
      have tri := norm_sub_le (B (WithLp.toLp 2 x)) (B (WithLp.toLp 2 (r x)))
      rw [← map_sub,rem,map_smul,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)] at tri
      have big : T < |x i| := hx.1
      have := mul_le_mul_of_nonneg_left (hb i).le (mul_nonneg (show (0:ℝ)≤2 by norm_num) (abs_nonneg (x i)))
      dsimp [F]
      linarith
    have fr : Integrable (fun x => F (r x)) (law n) := (flip_preserves i).integrable_comp_of_integrable fi
    have m := setIntegral_mono_on (μ:=law n) (integrable_const T).integrableOn
      (fi.add fr).integrableOn (firstLarge_measurable T i) point
    have inv : (∫ x in S i,F (r x) ∂law n) = ∫ x in S i,F x ∂law n := by
      simpa only [S,firstLarge_preimage] using
        (flip_preserves i).setIntegral_preimage_emb (flipEquiv i).measurableEmbedding F (firstLarge T i)
    change (∫ _ in S i,T ∂law n) ≤ (∫ x in S i,F x+F (r x) ∂law n) at m
    rw [integral_add fi.integrableOn fr.integrableOn,inv] at m
    linarith
  have union (g : Cum n→ℝ) (hg : Integrable g (law n)) := integral_iUnion_fintype (μ:=law n)
    (f:=g) (firstLarge_measurable T) (firstLarge_disjoint T) (fun _ => hg.integrableOn)
  have summed := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => bound i)
  rw [← Finset.mul_sum,← union _ fi,← union (fun _ => T) (integrable_const T),setIntegral_const,smul_eq_mul] at summed
  have total := setIntegral_le_integral (s:=⋃ i : Fin n,S i) fi (ae_of_all _ fun x => norm_nonneg _)
  rw [← toInt]
  linarith

end BanachEuclidean

namespace BanachEuclidean
open Module Filter Topology
open scoped RealInnerProductSpace

/-- An infinitesimal expansion on the larger summand increases the volume. -/
theorem volume_increases {k l : ℕ} (h : k < l) :
    ∃ t : ℝ, 0<t ∧ t<1 ∧ 1<(1-t)^k*(1+t)^l := by
  let F := fun t : ℝ => (1-t)^k*(1+t)^l
  have d : HasDerivAt F ((l:ℝ)-k) 0 := by
    have d₁ := ((hasDerivAt_const (0:ℝ) (1:ℝ)).sub (hasDerivAt_id' (0:ℝ))).pow k
    have d₂ := ((hasDerivAt_const (0:ℝ) (1:ℝ)).add (hasDerivAt_id' (0:ℝ))).pow l
    convert d₁.mul d₂ using 1 <;> simp [F] <;> ring
  have hl : (0:ℝ)<l-k := sub_pos.mpr (by exact_mod_cast h)
  have pos := d.tendsto_slope_zero_right.eventually (eventually_gt_nhds hl)
  have lo : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t := self_mem_nhdsWithin
  have hi : ∀ᶠ t : ℝ in 𝓝[>] 0, t<1 := (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,ht',hpos⟩ := (Filter.Eventually.and lo (Filter.Eventually.and hi pos)).exists
  refine ⟨t,ht,ht',?_⟩
  simp only [F, zero_add, sub_zero, add_zero, one_pow, mul_one, smul_eq_mul] at hpos
  have := (mul_pos_iff_of_pos_left (inv_pos.mpr ht)).mp hpos
  linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Shrink a given subspace and expand its orthogonal complement. -/
def deformation (K : Submodule ℝ H) (t : ℝ) : H →L[ℝ] H :=
  let e := K.prodEquivOfIsCompl _ K.isCompl_orthogonal
  let B := ((1-t) • (LinearMap.id : K →ₗ[ℝ] K)).prodMap
    ((1+t) • (LinearMap.id : Kᗮ →ₗ[ℝ] Kᗮ))
  (e.toLinearMap ∘ₗ B ∘ₗ e.symm.toLinearMap).toContinuousLinearMap

theorem deformation_det (K : Submodule ℝ H) (t : ℝ) :
    (deformation K t).det = (1-t)^(finrank ℝ K)*(1+t)^(finrank ℝ Kᗮ) := by
  change LinearMap.det (_ ∘ₗ _ ∘ₗ _) = _
  rw [LinearMap.det_conj,LinearMap.det_prodMap,LinearMap.det_smul,LinearMap.det_smul]
  simp

theorem deformation_norm (K : Submodule ℝ H) (A : H →L[ℝ] Y) (hA : ‖A‖≤1)
    (hK : ∀ y∈Kᗮ, ‖A y‖≤‖y‖/2) {t : ℝ} (ht : 0≤t) (ht' : t≤1) :
    ‖A.comp (deformation K t)‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  let e := K.prodEquivOfIsCompl _ K.isCompl_orthogonal
  intro x
  obtain ⟨⟨u,v⟩,rfl⟩ := e.surjective x
  have eapp (u : K) (v : Kᗮ) : e (u,v) = (u:H)+(v:H) := rfl
  have D : deformation K t (e (u,v)) = (1-t) • (u:H)+(1+t) • (v:H) := by
    change e (((1-t) • (LinearMap.id : K →ₗ[ℝ] K)).prodMap
      ((1+t) • (LinearMap.id : Kᗮ →ₗ[ℝ] Kᗮ)) (e.symm (e (u,v)))) = _
    rw [e.symm_apply_apply]
    rfl
  have orth : inner ℝ (u:H) (v:H) = 0 := v.property u u.property
  have nv : ‖(v:H)‖ ≤ ‖(u:H)+(v:H)‖ := by
    nlinarith [norm_add_sq_eq_norm_sq_add_norm_sq_real orth, sq_nonneg ‖(u:H)‖,
      norm_nonneg ((u:H)+(v:H)),norm_nonneg (v:H)]
  have ha := A.le_opNorm ((u:H)+(v:H))
  have hb := hK (v:H) v.property
  rw [ContinuousLinearMap.comp_apply,D,eapp,one_mul]
  have sep : (1-t) • (u:H)+(1+t) • (v:H) = (1-t) • ((u:H)+(v:H))+(2*t) • (v:H) := by module
  rw [sep,map_add,map_smul,map_smul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht'),
    abs_of_nonneg (mul_nonneg (by norm_num) ht)]
  have h1 := mul_le_mul_of_nonneg_right hA (norm_nonneg ((u:H)+(v:H)))
  nlinarith [mul_le_mul_of_nonneg_left (ha.trans (by simpa using h1)) (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left (hb.trans (show ‖(v:H)‖/2 ≤ ‖(u:H)+(v:H)‖/2 by linarith)) (mul_nonneg (show (0:ℝ)≤2 by norm_num) ht)]

end BanachEuclidean

namespace BanachEuclidean
open Module
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Maximize determinant among all contractions into an arbitrary finite dimensional norm. -/
theorem maximal_contraction (C : H ≃L[ℝ] Y) :
    ∃ A : H →L[ℝ] Y, ‖A‖ ≤ 1 ∧
      ∀ K : Submodule ℝ H, 2*finrank ℝ K < finrank ℝ H →
        ∃ y∈Kᗮ, ‖y‖/2 < ‖A y‖ := by
  classical
  let V (B : H →L[ℝ] Y) := |(C.symm.toContinuousLinearMap.comp B).det|
  have cv : Continuous V := Continuous.abs <| ContinuousLinearMap.continuous_det.comp
    ((ContinuousLinearMap.compL ℝ H Y H C.symm.toContinuousLinearMap).continuous)
  let S := Metric.closedBall (0 : H →L[ℝ] Y) 1
  have mem (B : H →L[ℝ] Y) : B∈S ↔ ‖B‖≤1 := by simp [S,Metric.mem_closedBall]
  obtain ⟨A,hA,M⟩ := (isCompact_closedBall (0 : H →L[ℝ] Y) 1).exists_isMaxOn
    (show S.Nonempty from ⟨0,(mem 0).2 (by simp)⟩) cv.continuousOn
  have maxB (B : H →L[ℝ] Y) (h : ‖B‖≤1) : V B ≤ V A := M ((mem B).2 h)
  have hp : 0 < V A := by
    let c := (1+‖C.toContinuousLinearMap‖)⁻¹
    have hn := norm_nonneg C.toContinuousLinearMap
    have hc : 0<c := inv_pos.mpr (by linarith)
    have hnC : ‖c • C.toContinuousLinearMap‖≤1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc]
      change (1+‖C.toContinuousLinearMap‖)⁻¹ * ‖C.toContinuousLinearMap‖ ≤ 1
      rw [inv_mul_le_iff₀ (by linarith)]
      linarith
    apply lt_of_lt_of_le _ (maxB _ hnC)
    have eq : C.symm.toContinuousLinearMap.comp (c • C.toContinuousLinearMap) =
        c • (ContinuousLinearMap.id ℝ H) := by ext x; simp
    simp only [V,eq]
    change 0 < |LinearMap.det (c • (LinearMap.id : H →ₗ[ℝ] H))|
    rw [LinearMap.det_smul,LinearMap.det_id,mul_one,abs_of_pos (pow_pos hc _)]
    exact pow_pos hc _
  refine ⟨A,(mem A).1 hA,fun K hdim => ?_⟩
  by_contra! hK
  have hd := K.finrank_add_finrank_orthogonal
  obtain ⟨t,ht,ht',hD⟩ := volume_increases (k:=finrank ℝ K) (l:=finrank ℝ Kᗮ) (by omega)
  have bound := maxB _ (deformation_norm K A ((mem A).1 hA) hK ht.le ht'.le)
  have factor : V (A.comp (deformation K t)) = V A * |(deformation K t).det| := by
    unfold V
    change |LinearMap.det ((C.symm.toLinearMap ∘ₗ A.toLinearMap) ∘ₗ (deformation K t).toLinearMap)| = _
    rw [LinearMap.det_comp,abs_mul]
    rfl
  rw [factor,deformation_det,abs_of_pos (by linarith)] at bound
  nlinarith

end BanachEuclidean

namespace BanachEuclidean
open Module Submodule
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem extract_frame {A : H →L[ℝ] Y}
    (maximal : ∀ K : Submodule ℝ H, 2*finrank ℝ K < finrank ℝ H →
        ∃ y∈Kᗮ, ‖y‖/2 < ‖A y‖) (m : ℕ) (dim : 2*m≤finrank ℝ H) :
    ∃ v : Fin m→H, Orthonormal ℝ v ∧ ∀ i,1/2 < ‖A (v i)‖ := by
  induction m with
  | zero => exact ⟨Fin.elim0,Orthonormal.of_isEmpty _,fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨v,hv,hb⟩ := ih (by omega)
    let K := span ℝ (Set.range v)
    have Kdim : finrank ℝ K = m := by simpa [K] using finrank_span_eq_card hv.linearIndependent
    obtain ⟨y,hy,hy'⟩ := maximal K (by omega)
    have nz : y≠0 := by intro h; simp [h] at hy'
    have p : 0<‖y‖ := norm_pos_iff.mpr nz
    let z := ‖y‖⁻¹ • y
    have zn : ‖z‖=1 := by simp [z,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),p.ne']
    have zi (i : Fin m) : inner ℝ z (v i)=0 := by
      have h : inner ℝ (v i) y=0 := hy (v i) (subset_span (Set.mem_range_self i))
      rw [real_inner_comm] at h
      simp [z,real_inner_smul_left,h]
    refine ⟨Matrix.vecCons z v,orthonormal_vecCons_iff.mpr ⟨zn,zi,hv⟩,?_⟩
    rw [Fin.forall_fin_succ]
    refine ⟨?_,by simpa using hb⟩
    simp only [Matrix.cons_val_zero,z,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p)]
    rw [lt_inv_mul_iff₀ p]
    linarith

/-- Every infinite-dimensional real normed space admits contractions with arbitrarily many
orthogonal coordinate directions of norm exceeding one half. -/
theorem thick_coordinates {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (inf : ¬FiniteDimensional ℝ X) (n : ℕ) :
    ∃ B : EuclideanSpace ℝ (Fin n) →L[ℝ] X, ‖B‖≤1 ∧
      ∀ i : Fin n,1/2 < ‖B (EuclideanSpace.single i 1)‖ := by
  classical
  let H := EuclideanSpace ℝ (Fin (2*n))
  have rank : Cardinal.aleph0 ≤ Module.rank ℝ X := by
    apply le_of_not_gt
    exact fun h => inf (Module.rank_lt_aleph0_iff.mp h)
  obtain ⟨w,hw⟩ := exists_linearIndependent_of_le_rank
    ((Cardinal.natCast_lt_aleph0 (n:=2*n)).le.trans rank)
  let Y := span ℝ (Set.range w)
  letI : FiniteDimensional ℝ Y := Module.Finite.span_of_finite _ (Set.finite_range w)
  have hy : finrank ℝ Y = 2*n := by simpa [Y] using finrank_span_eq_card hw
  have hh : finrank ℝ H = 2*n := by simp [H]
  let C := (LinearEquiv.ofFinrankEq H Y (hh.trans hy.symm)).toContinuousLinearEquiv
  obtain ⟨A,hA,hm⟩ := maximal_contraction C
  obtain ⟨v,hv,hb⟩ := extract_frame hm n hh.ge
  let K := span ℝ (Set.range v)
  let b := Basis.span hv.linearIndependent
  have beq : ⇑b = fun i => (⟨v i,subset_span (Set.mem_range_self i)⟩ : K) := by funext i; exact Basis.span_apply _ i
  have orth : Orthonormal ℝ b := by rw [beq]; exact orthonormal_span hv
  let c := b.toOrthonormalBasis orth
  let emb := K.subtypeₗᵢ.comp c.repr.symm.toLinearIsometry
  let B := Y.subtypeL.comp (A.comp emb.toContinuousLinearMap)
  refine ⟨B,?_,?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖A (emb x)‖ ≤ 1*‖x‖
    simpa using (A.le_opNorm (emb x)).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  · intro i
    have ei : emb (EuclideanSpace.single i 1) = v i := by
      change (c.repr.symm (EuclideanSpace.single i 1) : H) = v i
      rw [c.repr_symm_single]
      change (((b.toOrthonormalBasis orth) i : K) : H)=_
      rw [show ⇑(b.toOrthonormalBasis orth)=b by exact b.coe_toOrthonormalBasis orth]
      simp [b,Basis.span_apply]
    change 1/2 < ‖A (emb _)‖
    rw [ei]
    exact hb i

end BanachEuclidean

namespace BanachEuclidean
open MeasureTheory ProbabilityTheory Set Filter Topology
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Infinite dimensionality alone supplies arbitrarily large Gaussian mean-to-Lipschitz ratios. -/
theorem unbounded_gaussian_width (inf : ¬FiniteDimensional ℝ X) {R : ℝ} (positive : 0<R) :
    ∃ n : ℕ, ∃ A : EuclideanSpace ℝ (Fin n)→L[ℝ] X,
      R*‖A‖ < ∫ x, ‖A x‖ ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  let T := 4*R+1
  have ht : 0<T := by dsimp [T]; linarith
  obtain ⟨n,hn⟩ := firstLarge_prob T
  obtain ⟨A,hA,ha⟩ := thick_coordinates inf n
  refine ⟨n,A,?_⟩
  have B := reflection_width A ha ht.le
  have C := mul_le_mul_of_nonneg_right hn ht.le
  have D := mul_le_mul_of_nonneg_left hA positive.le
  dsimp [T] at C B
  linarith

end BanachEuclidean
end

section
namespace BanachMagnitude.Dvoretzky
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup X] [NormedSpace ℝ X]

def width (A : E →L[ℝ] X) := ∫ x,‖A x‖ ∂stdGaussian E

theorem norm_integrable (A : E →L[ℝ] X) : Integrable (fun x => ‖A x‖) (stdGaussian E) := by
  apply Integrable.mono' ((IsGaussian.integrable_id (μ:=stdGaussian E)).norm.const_mul ‖A‖)
    A.continuous.norm.measurable.aestronglyMeasurable
  filter_upwards with x;simpa [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using A.le_opNorm x

theorem dual_abs (L : StrongDual ℝ E) : (∫ y,|L y| ∂stdGaussian E)≤‖L‖ := by
  let μ := stdGaussian E
  have lp : MemLp (fun x => L x) 2 μ := L.lipschitzWith.comp_memLp (map_zero L) IsGaussian.memLp_two_id
  have lpa : MemLp (fun x => |L x|) 2 μ := lp.norm
  have mn : (∫ x,L x ∂μ)=0 := by rw [IsGaussian.integral_dual];simp [μ]
  have va := variance_dual_stdGaussian L
  rw [variance_eq_sub lp,mn,zero_pow (by decide),sub_zero] at va
  have vb := variance_nonneg (fun x => |L x|) μ
  rw [variance_eq_sub lpa] at vb
  change 0≤(∫ x,|L x|^2 ∂μ)-(∫ y,|L y| ∂μ)^2 at vb
  change (∫ x,(L x)^2 ∂μ)=‖L‖^2 at va
  simp only [sq_abs,va] at vb
  exact le_of_sq_le_sq (by linarith) (norm_nonneg _)

def rot (t : ℝ) (p : E×E) := ContinuousLinearMap.rotation t p
theorem rot_preserving (t : ℝ) :
    MeasurePreserving (rot t) ((stdGaussian E).prod (stdGaussian E)) ((stdGaussian E).prod (stdGaussian E)) :=
  ⟨(ContinuousLinearMap.rotation t).continuous.measurable,IsGaussian.map_rotation_eq_self (by simp) t⟩

theorem rot_add (s t : ℝ) (p : E×E) : rot (s+t) p = rot t (rot s p) := by
  apply Prod.ext <;> simp only [rot,ContinuousLinearMap.rotation_apply,Real.sin_add,Real.cos_add,smul_add,add_smul,sub_smul,mul_smul,neg_smul,smul_neg] <;> module

theorem rotated_integrable (A : E →L[ℝ] X) (t : ℝ) :
    Integrable (fun p : E×E => ‖A (rot t p).1‖) ((stdGaussian E).prod (stdGaussian E)) := by
  have h : Integrable ((fun x => ‖A x‖) ∘ Prod.fst) ((stdGaussian E).prod (stdGaussian E)) :=
    (norm_integrable A).comp_fst (ν:=stdGaussian E)
  exact (rot_preserving t).integrable_comp_of_integrable h

theorem rot_test (t : ℝ) (F : E×E → ℝ) (hF : Measurable F) :
    (∫ p, F (rot t p) ∂(stdGaussian E).prod (stdGaussian E)) =
      ∫ p,F p ∂(stdGaussian E).prod (stdGaussian E) := by
  rw [← integral_map (rot_preserving t).measurable.aemeasurable hF.aestronglyMeasurable,
    (rot_preserving t).map_eq]

theorem rot_integral (A : E →L[ℝ] X) (t : ℝ) :
    (∫ p : E×E,‖A (rot t p).1‖ ∂(stdGaussian E).prod (stdGaussian E))=width A := by
  rw [rot_test t (fun p : E×E => ‖A p.1‖) (A.continuous.comp continuous_fst).norm.measurable, integral_fun_fst (fun x => ‖A x‖)]
  simp [width]

theorem conditional_loss (A : E →L[ℝ] X) (t : ℝ) (x : E) :
    (∫ y,max (‖A x‖-‖A (Real.cos t • x + Real.sin t • y)‖) 0 ∂stdGaussian E)
      ≤ (1-Real.cos t)*‖A x‖ + |Real.sin t| *‖A‖ := by
  obtain ⟨g,ng,gx⟩ := exists_dual_vector'' ℝ (A x)
  let L := g.comp A
  have nl : ‖L‖≤‖A‖ := (ContinuousLinearMap.opNorm_comp_le ..).trans (by nlinarith [mul_le_mul_of_nonneg_right ng (norm_nonneg A)])
  have dom (z : E) : L z≤‖A z‖ := by
    apply (le_abs_self _).trans ((g.le_opNorm _).trans _)
    simpa using mul_le_mul_of_nonneg_right ng (norm_nonneg (A z))
  have eq : L x=‖A x‖ := by simpa [L] using gx
  have h0 : 0≤(1-Real.cos t)*‖A x‖ := mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (norm_nonneg _)
  have ig : Integrable (fun y => |L y|) (stdGaussian E) := norm_integrable L
  let f := fun y : E => max (‖A x‖-‖A (Real.cos t • x + Real.sin t • y)‖) 0
  let h := fun y : E => (1-Real.cos t)*‖A x‖ + |Real.sin t| *|L y|
  have major (y : E) : f y ≤ h y := by
    have H := dom (Real.cos t • x+Real.sin t • y)
    rw [map_add,map_smul,map_smul,eq,smul_eq_mul,smul_eq_mul] at H
    apply max_le
    · have ha := (neg_abs_le (Real.sin t*L y))
      rw [abs_mul] at ha
      dsimp [h];linarith
    · exact add_nonneg h0 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have ih : Integrable h (stdGaussian E) := (integrable_const _).add (ig.const_mul _)
  have ib : Integrable f (stdGaussian E) := ih.mono' (by dsimp [f];fun_prop)
    (Filter.Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs,abs_of_nonneg (show 0≤f y from le_max_right ..)] using major y)
  apply (integral_mono ib ih major).trans
  unfold h;rw [integral_add (integrable_const _) (ig.const_mul _),integral_const_mul];simp
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left ((dual_abs L).trans nl) (abs_nonneg _)


local notation "γ" => stdGaussian E
local notation "Γ" => Measure.prod (stdGaussian E) (stdGaussian E)

def oscillation (A : E →L[ℝ] X) (t : ℝ) :=
  ∫ p : E×E, |‖A p.1‖ - ‖A (rot t p).1‖| ∂Γ

theorem oscillation_step (A : E →L[ℝ] X) (t : ℝ) :
    oscillation A t ≤ 2*((1-cos t)*width A + |sin t| *‖A‖) := by
  let D := fun p : E×E => ‖A p.1‖-‖A (rot t p).1‖
  let P := fun p : E×E => max (D p) 0
  have i₁ : Integrable (fun p : E×E => ‖A p.1‖) Γ := (norm_integrable A).comp_fst _
  have i₂ := rotated_integrable A t
  have iD : Integrable D Γ := i₁.sub i₂
  have iP : Integrable P Γ := iD.abs.mono' (by dsimp [P,D,rot]; fun_prop)
    (Filter.Eventually.of_forall fun p => by
      change |max (D p) 0| ≤ |D p|
      rw [abs_of_nonneg (le_max_right (D p) 0)]
      exact max_le (le_abs_self _) (abs_nonneg _))
  have d0 : (∫ p,D p ∂Γ)=0 := by
    dsimp [D]; rw [integral_sub i₁ i₂,rot_integral,integral_fun_fst (fun x => ‖A x‖)];simp [width]
  have loss : (∫ p,P p ∂Γ) ≤ (1-cos t)*width A + |sin t| *‖A‖ := by
    rw [integral_prod P iP]
    calc
      _ ≤ ∫ x, ((1-cos t)*‖A x‖ + |sin t| *‖A‖) ∂γ := by
        apply integral_mono iP.integral_prod_left
          (((norm_integrable A).const_mul _).add (integrable_const _))
        exact conditional_loss A t
      _ = _ := by rw [integral_add ((norm_integrable A).const_mul _) (integrable_const _),
                                  integral_const_mul];simp [width]
  have eq (p) : |D p|=2*P p-D p := by dsimp [P]; rw [max_def]; split <;> rename_i h <;> cases le_total (D p) 0 with
    | inl hn => rw [abs_of_nonpos hn] <;> linarith
    | inr hn => rw [abs_of_nonneg hn] <;> linarith
  change (∫p,|D p| ∂Γ) ≤ _
  simp_rw [eq];rw [integral_sub (iP.const_mul 2) iD,integral_const_mul,d0];linarith

theorem oscillation_chain (A : E →L[ℝ] X) (N : ℕ) (h : ℝ) :
    oscillation A (N*h) ≤ N*oscillation A h := by
  let f := fun p : E×E => ‖A p.1‖
  have i (a : ℝ) : Integrable (fun p => f (rot a p)) Γ := rotated_integrable A a
  have i₀ : Integrable f Γ := (norm_integrable A).comp_fst _
  induction N with
  | zero => simp [oscillation,rot,ContinuousLinearMap.rotation_apply]
  | succ k ih =>
    let a : ℝ := k*h
    have step : (∫p,|f (rot a p) - f (rot (a+h) p)| ∂Γ) = oscillation A h := by
      simp_rw [rot_add a h]
      exact rot_test a (fun p => |f p - f (rot h p)|) (by dsimp [f,rot];fun_prop)
    rw [Nat.cast_succ,add_mul,one_mul]
    calc
      _ ≤ (∫p, (|f p - f (rot a p)| + |f (rot a p) - f (rot (a+h) p)|) ∂Γ) := by
        apply integral_mono ((i₀.sub (i (a+h))).abs)
          (((i₀.sub (i a)).abs).add (((i a).sub (i (a+h))).abs))
        intro p; exact abs_sub_le .. 
      _ = oscillation A a + oscillation A h := by
        rw [integral_add (f:=fun p => |f p - f (rot a p)|) (g:=fun p => |f (rot a p) - f (rot (a+h) p)|)
          ((i₀.sub (i a)).abs) (((i a).sub (i (a+h))).abs),step];rfl
      _ ≤ _ := by dsimp [a];linarith

theorem oscillation_quarter (A : E →L[ℝ] X) : oscillation A (π/2) ≤ π*‖A‖ := by
  have w : 0≤width A := integral_nonneg fun _ => norm_nonneg _
  by_contra! h
  obtain ⟨k,hk⟩ := exists_nat_gt (π^2*width A / (oscillation A (π/2)-π*‖A‖))
  let n : ℕ := k+1
  have n0 : 0<(n:ℝ) := by dsimp [n];positivity
  let t := π/(2*n)
  have t0 : 0≤t := by dsimp [t];positivity
  have nt : (n:ℝ)*t=π/2 := by dsimp [t];field_simp <;> ring
  have cs : 1-cos t ≤ t^2/2 := by
    have H := Real.cos_two_mul_eq_one_sub (t/2)
    rw [show 2*(t/2)=t by ring] at H
    nlinarith [Real.sin_sq_le_sq (x:=t/2)]
  have sn : |sin t|≤t := by simpa [abs_of_nonneg t0] using (Real.abs_sin_le_abs (x:=t))
  have ch := (oscillation_chain A n t).trans
    (mul_le_mul_of_nonneg_left (oscillation_step A t) n0.le)
  rw [nt] at ch
  have cap := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right cs w) (mul_le_mul_of_nonneg_right sn (norm_nonneg A))) (by positivity : 0≤(n:ℝ)*2)
  have main : oscillation A (π/2) ≤ (n:ℝ)*2*(t^2/2*width A+t*‖A‖) := by linarith [mul_assoc (n:ℝ) 2 ((1-cos t)*width A+|sin t| *‖A‖)]
  have form : (n:ℝ)*2*(t^2/2*width A +t*‖A‖)=π*‖A‖+π^2*width A/(4*n) := by
    dsimp [t];field_simp <;> ring
  rw [form] at main
  have a := (div_lt_iff₀ (sub_pos.mpr h)).mp hk
  have b := (le_div_iff₀ (show 0<4*(n:ℝ) by positivity)).mp (sub_le_iff_le_add'.mpr main)
  dsimp [n] at b;push_cast at b
  nlinarith [mul_pos (by positivity : 0<(k:ℝ)+1) (sub_pos.mpr h)]

theorem gaussian_width_deviation (A : E →L[ℝ] X) :
    (∫ x, |‖A x‖-width A| ∂γ) ≤ π*‖A‖ := by
  have i := norm_integrable A
  have ij : Integrable (fun p : E×E => |‖A p.1‖-‖A p.2‖|) Γ :=
    ((i.comp_fst _).sub (i.comp_snd _)).abs
  apply le_trans _ (oscillation_quarter A)
  simp only [oscillation,rot,ContinuousLinearMap.rotation_apply,Real.cos_pi_div_two,
    zero_smul,Real.sin_pi_div_two,one_smul,zero_add]
  rw [integral_prod _ ij]
  apply integral_mono ((i.sub (integrable_const _)).abs) ij.integral_prod_left
  intro x
  have H := norm_integral_le_integral_norm (μ:=γ) (fun y => ‖A x‖-‖A y‖)
  simpa [integral_sub (integrable_const _) i,width,Real.norm_eq_abs] using H

end BanachMagnitude.Dvoretzky
end

section
namespace BanachMagnitude.Dvoretzky
open MeasureTheory ProbabilityTheory Real Set Filter Complex
open scoped Topology RealInnerProductSpace BigOperators
variable {E X ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι]

def gaussianSum (v : EuclideanSpace ℝ ι) (g : ι → E) := ∑ i, v i • g i

theorem gaussianSum_measurable (v : EuclideanSpace ℝ ι) :
    Measurable (gaussianSum (E:=E) v) := by unfold gaussianSum;fun_prop

theorem gaussianSum_law (v : EuclideanSpace ℝ ι) (hv : ‖v‖=1) :
    MeasurePreserving (gaussianSum v) (Measure.pi (fun _ : ι => stdGaussian E)) (stdGaussian E) := by
  classical
  refine ⟨gaussianSum_measurable v, Measure.ext_of_charFun ?_⟩
  funext t
  rw [charFun_apply, integral_map (gaussianSum_measurable v).aemeasurable
      (Measurable.aestronglyMeasurable (by fun_prop))]
  simp only [gaussianSum,sum_inner,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
  rw [integral_fintype_prod_eq_prod (f:=fun i (x : E) =>
    Complex.exp ((⟪v i • x,t⟫ : ℂ)*Complex.I))]
  have hi (i : ι) : (∫ x : E,Complex.exp ((⟪v i • x,t⟫ : ℂ)*Complex.I) ∂stdGaussian E) =
      Complex.exp (- (‖v i • t‖ : ℂ)^2 / 2) := by
    simpa [charFun_apply,real_inner_smul_left,real_inner_smul_right] using charFun_stdGaussian (v i • t)
  simp_rw [hi,← Complex.exp_sum,charFun_stdGaussian, norm_smul,Real.norm_eq_abs,Complex.ofReal_mul,
    mul_pow,← Complex.ofReal_pow,sq_abs,neg_div,Finset.sum_neg_distrib,← Finset.sum_div,← Finset.sum_mul,
    ← Complex.ofReal_sum,← EuclideanSpace.real_norm_sq_eq,hv]
  simp

def gaussianLinear (A : E →L[ℝ] X) (g : ι → E) : EuclideanSpace ℝ ι →L[ℝ] X :=
  ∑ i, (PiLp.proj 2 (fun _ : ι => ℝ) i).smulRight (A (g i))

theorem gaussianLinear_apply (A : E →L[ℝ] X) (g : ι → E) (v : EuclideanSpace ℝ ι) :
    gaussianLinear A g v = A (gaussianSum v g) := by simp [gaussianLinear,gaussianSum]

end BanachMagnitude.Dvoretzky
end

section
namespace BanachMagnitude.Dvoretzky
open Set Filter Metric
open scoped Topology
variable {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem finite_sphere_net (δ : ℝ) (hδ : 0<δ) :
    ∃ T : Finset V, (∀ u∈T,‖u‖=1) ∧ ∀ x : V,‖x‖=1 → ∃u∈T,‖x-u‖<δ := by
  classical
  obtain ⟨s,hs,hfin,hcover⟩ := (isCompact_sphere (0:V) 1).finite_cover_balls hδ
  refine ⟨hfin.toFinset, fun u hu => ?_,fun x hx => ?_⟩
  · have := hs (hfin.mem_toFinset.mp hu)
    simpa [Metric.mem_sphere,dist_zero_right] using this
  · have hin : x∈Metric.sphere (0:V) 1 := by simpa [Metric.mem_sphere] using hx
    obtain ⟨u,hu,h⟩ := Set.mem_iUnion₂.mp (hcover hin)
    exact ⟨u,hfin.mem_toFinset.mpr hu,by simpa [Metric.mem_ball,dist_eq_norm] using h⟩

theorem extend_sphere_net {δ : ℝ} (h0 : 0<δ) (hs : δ<1/4)
    (T : Finset V) (cover : ∀x : V, ‖x‖=1 → ∃u∈T, ‖x-u‖<δ)
    (B : V →L[ℝ] X) (good : ∀u∈T, |‖B u‖-1|≤δ) :
    ∃ S : V →L[ℝ] X, (∀x, ‖S x‖≤‖x‖) ∧ ∀x,(1-6*δ)*‖x‖≤‖S x‖ := by
  have unit (x : V) (hx : ‖x‖=1) : |‖B x‖ - 1| ≤ δ + ‖B‖*δ := by
    obtain ⟨u,hu,hxu⟩ := cover x hx
    have H := abs_norm_sub_norm_le (B x) (B u)
    rw [←map_sub] at H
    have L := (B.le_opNorm (x-u)).trans (mul_le_mul_of_nonneg_left hxu.le (norm_nonneg _))
    exact (abs_sub_le (‖B x‖) (‖B u‖) 1).trans (by linarith [good u hu])
  have iu : ‖B‖≤1+δ+‖B‖*δ := ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    fun x hx => by linarith [(abs_le.mp (unit x hx)).2]
  have C : ‖B‖≤2 := by
    have H := mul_le_mul_of_nonneg_left hs.le (norm_nonneg B)
    linarith
  have Cd := mul_le_mul_of_nonneg_right C h0.le
  have op : ‖B‖≤1+3*δ := by linarith
  have lo (x : V) : (1-3*δ)*‖x‖≤‖B x‖ := by
    by_cases hx : x=0
    · simp [hx]
    have nz := norm_pos_iff.mpr hx
    have hu : ‖(‖x‖⁻¹ : ℝ) • x‖=1 := by simp [norm_smul, inv_mul_cancel₀ nz.ne']
    have H := (abs_le.mp (unit _ hu)).1
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr nz)] at H
    have h' : 1-3*δ≤ ‖B x‖ / ‖x‖ := by rw [div_eq_inv_mul];linarith
    exact (le_div_iff₀ nz).mp h'
  let S := (1+3*δ)⁻¹ • B
  have den : 0<1+3*δ := by linarith
  have sn (x : V) : ‖S x‖ = ‖B x‖ / (1+3*δ) := by
    simp [S, norm_smul,Real.norm_eq_abs,abs_of_pos den,div_eq_inv_mul]
  refine ⟨S,fun x => ?_,fun x => ?_⟩
  · rw [sn,div_le_iff₀ den]
    exact (B.le_opNorm _).trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_right op (norm_nonneg x))
  · rw [sn,le_div_iff₀ den]
    apply le_trans _ (lo x)
    calc
      _ = ((1-6*δ)*(1+3*δ))*‖x‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg δ]) (norm_nonneg x)

end BanachMagnitude.Dvoretzky
end

section
namespace BanachMagnitude.Dvoretzky
open MeasureTheory ProbabilityTheory Real Filter
open scoped Topology
variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι]

/-- The Gaussian mean can exceed any prescribed multiple of the operator norm. -/
def LargeWidth (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ R : ℝ, 0<R → ∃ (n : ℕ) (A : EuclideanSpace ℝ (Fin n) →L[ℝ] X), R*‖A‖<width A

theorem contractive_section (hw : LargeWidth X) {δ : ℝ} (hδ : 0<δ) (hs : δ<1/4) :
    ∃ S : EuclideanSpace ℝ ι →L[ℝ] X, (∀x,‖S x‖≤‖x‖) ∧ ∀x,(1-6*δ)*‖x‖≤‖S x‖ := by
  classical
  obtain ⟨T,unit,cover⟩ := finite_sphere_net (V:=EuclideanSpace ℝ ι) δ hδ
  obtain ⟨n,A,large⟩ := hw (((T.card:ℝ)+1)*π/δ) (by positivity)
  let E := EuclideanSpace ℝ (Fin n)
  let μ := Measure.pi fun _ : ι => stdGaussian E
  let F := fun (u : EuclideanSpace ℝ ι) (g : ι→E) => |‖gaussianLinear A g u‖-width A|
  have i : Integrable (fun x => |‖A x‖-width A|) (stdGaussian E) :=
    ((norm_integrable A).sub (integrable_const _)).abs
  have int (u) (hu : u∈T) : Integrable (F u) μ := by
    simp only [F,gaussianLinear_apply]
    exact (gaussianSum_law u (unit u hu)).integrable_comp_of_integrable i
  have mean (u) (hu : u∈T) : (∫g,F u g ∂μ) ≤ π*‖A‖ := by
    dsimp [F]; simp only [gaussianLinear_apply]
    have H := gaussianSum_law (E:=E) u (unit u hu)
    have im := i.aestronglyMeasurable
    rw [←H.map_eq] at im
    rw [←integral_map H.measurable.aemeasurable im,H.map_eq]
    exact gaussian_width_deviation A
  have positive : 0<width A := (mul_nonneg (by positivity) (norm_nonneg A)).trans_lt large
  have total : (∫g,∑ u∈T,F u g ∂μ)<δ*width A := by
    rw [integral_finsetSum _ int]
    calc
      _ ≤ ∑ _u∈T,π*‖A‖ := Finset.sum_le_sum mean
      _ = (T.card:ℝ)*(π*‖A‖) := by simp
      _ < _ := by
        rw [div_mul_eq_mul_div,div_lt_iff₀ hδ] at large
        nlinarith [mul_nonneg pi_pos.le (norm_nonneg A)]
  obtain ⟨g,hg⟩ : ∃g : ι→E, (∑ u∈T,F u g)<δ*width A := by
    by_contra! hn
    have H := integral_mono (μ:=μ) (integrable_const (δ*width A))
      (integrable_finsetSum T int) hn
    have hconst : (∫ _ : ι→E, δ*width A ∂μ) = δ*width A := by simp [μ]
    rw [hconst] at H
    exact H.not_gt total
  let B := (width A)⁻¹ • gaussianLinear A g
  apply extend_sphere_net hδ hs T cover B
  intro u hu
  have one := (Finset.single_le_sum (f:=fun v => F v g) (fun v _ => abs_nonneg _) hu).trans hg.le
  have eq : ‖B u‖-1 = (‖gaussianLinear A g u‖-width A)/width A := by
    simp [B,norm_smul,Real.norm_eq_abs,abs_of_pos positive]
    field_simp
  rw [eq,abs_div,abs_of_pos positive,div_le_iff₀ positive]
  exact one

theorem euclideanSections_of_largeWidth (h : LargeWidth X) : BanachMagnitude.EuclideanSections X := by
  intro d m
  let δ (k : ℕ) : ℝ := 1/((k:ℝ)+10)
  have pos (k) : 0<δ k := by dsimp [δ];positivity
  have small (k) : δ k<1/4 := by
    dsimp [δ];apply (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr;push_cast;linarith
  choose S upper lower using fun k => contractive_section (ι:=Fin d × Fin m) h (pos k) (small k)
  refine ⟨fun k => (S k).toLinearMap,upper,fun x y => ?_⟩
  have z : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using ((tendsto_add_atTop_iff_nat 10).2 (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)))
  have hc : Tendsto (fun k => (1-6*δ k)*‖x-y‖) atTop (𝓝 ‖x-y‖) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub (z.const_mul 6)).mul_const ‖x-y‖
  simp only [dist_eq_norm,ContinuousLinearMap.coe_coe,←map_sub]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hc tendsto_const_nhds
    (fun k => lower k _) (fun k => upper k _)

end BanachMagnitude.Dvoretzky
end

section
namespace BanachMagnitude
open Set
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- A single compact convex set containing zero has unbounded reciprocal finite-test
energies at every positive distance scale in any infinite-dimensional real Banach space. -/
theorem infinite_dimensional_compact_convex (h : ¬FiniteDimensional ℝ X) :
    ∃ K : Set X, 0∈K ∧ IsCompact K ∧ Convex ℝ K ∧ ∀ t>0, ¬BddAbove (ratios K t) :=
  sections_compact_obstruction (Dvoretzky.euclideanSections_of_largeWidth
    (fun _ hR => BanachEuclidean.unbounded_gaussian_width (X := X) h hR))

end BanachMagnitude
end

section
namespace BanachMagnitude
open Set
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- The three assertions of the dimensional characterization for a real Banach space of
negative type, stated using its signed finite-test definition of magnitude. -/
theorem compact_magnitude_classification (hn : distanceNegative X) :
    (FiniteDimensional ℝ X ↔ ∀ K : Set X,K.Nonempty → IsCompact K → BddAbove (ratios K 1)) ∧
    (FiniteDimensional ℝ X ↔ ∀ K : Set X,K.Nonempty → IsCompact K → Convex ℝ K → BddAbove (ratios K 1)) := by
  have finite (h : FiniteDimensional ℝ X) (K : Set X) (hk : IsCompact K) : BddAbove (ratios K 1) := by
    let := h
    exact finite_dimensional_compact_magnitude hn hk zero_lt_one
  have conv (h : ∀ K : Set X,K.Nonempty → IsCompact K → Convex ℝ K → BddAbove (ratios K 1)) :
      FiniteDimensional ℝ X := by
    by_contra inf
    obtain ⟨K,zero,hk,hc,diverges⟩ := infinite_dimensional_compact_convex inf
    exact diverges 1 zero_lt_one (h K ⟨0,zero⟩ hk hc)
  exact ⟨⟨fun h K _ hk => finite h K hk,fun h => conv (fun K ne hk _ => h K ne hk)⟩,
    ⟨fun h K _ hk _ => finite h K hk,conv⟩⟩
end BanachMagnitude
end
