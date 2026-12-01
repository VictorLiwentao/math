module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace IsotropicRadius
open Real Set MeasureTheory Finset
abbrev radius : ℝ := √3
def coordDensity := (Set.Icc (-radius) radius).indicator (fun _ : ℝ => (2*radius)⁻¹)
def cube (d : ℕ) := {x : Fin d→ℝ | ∀ i, x i∈Set.Icc (-radius) radius}
def density (d : ℕ) := (cube d).indicator (fun _ : Fin d→ℝ => ((2*radius)⁻¹)^d)
def euclideanNorm {d : ℕ} (x : Fin d→ℝ) := √(∑ i,(x i)^2)
def logConcave {d : ℕ} (f : (Fin d→ℝ)→ℝ) := ∀ (x y : Fin d→ℝ) (a b : ℝ), 0<a→0<b→a+b=1→
    (f x)^a*(f y)^b≤f (a • x+b • y)

theorem coord_moment (k : ℕ) :
    (∫ x : ℝ, x^k*coordDensity x)= (radius^(k+1)-(-radius)^(k+1))/(k+1)*(2*radius)⁻¹ := by
  have eq (x:ℝ) : x^k*coordDensity x=(Set.Icc (-radius) radius).indicator (fun y=>y^k*(2*radius)⁻¹) x := by
    by_cases hx : x∈Set.Icc (-radius) radius <;> simp [coordDensity,hx]
  simp_rw [eq]
  rw [integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (show -radius≤radius by linarith [Real.sqrt_nonneg 3]),
    intervalIntegral.integral_mul_const,integral_pow]

theorem coord_moments : (∫ x,coordDensity x)=1 ∧ (∫ x : ℝ,x*coordDensity x)=0 ∧ (∫ x : ℝ,x^2*coordDensity x)=1 := by
  have R : 0<radius := by dsimp [radius];positivity
  have s := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  change radius^2=3 at s
  have a:=coord_moment 0
  have b:=coord_moment 1
  have c:=coord_moment 2
  norm_num at a b c
  constructor
  · rw [a];field_simp [R.ne'];ring
  constructor
  · exact b
  · rw [c];field_simp [R.ne'];nlinarith only [s]

theorem product_density {d : ℕ} (x : Fin d→ℝ) : density d x=∏ i,coordDensity (x i) := by
  classical
  by_cases hx : x∈cube d
  · rw [density,Set.indicator_of_mem hx]
    simp only [coordDensity,Set.indicator_of_mem (hx _)]
    simp
  · obtain ⟨j,hj⟩ := Classical.not_forall.mp hx
    rw [density,Set.indicator_of_notMem hx,Finset.prod_eq_zero (Finset.mem_univ j) (by simp [coordDensity,hj])]
    
theorem cube_moment {d : ℕ} (k : Fin d→ℕ) :
    (∫ x : Fin d→ℝ, (∏ i, (x i)^(k i))*density d x)=∏ i,∫ x : ℝ,x^(k i)*coordDensity x := by
  simp_rw [product_density,←Finset.prod_mul_distrib]
  exact integral_fintype_prod_volume_eq_prod (fun i x=>x^(k i)*coordDensity x)

/-- Polynomial moments are absolutely integrable for every multi-index. -/
theorem integrable_moments {d : ℕ} (k : Fin d→ℕ) :
    Integrable (fun x : Fin d→ℝ=>(∏ i,(x i)^(k i))*density d x) := by
  have scalar (n : ℕ) : Integrable (fun x : ℝ=>x^n*coordDensity x) := by
    have eq : (fun x : ℝ=>x^n*coordDensity x)=(Set.Icc (-radius) radius).indicator (fun x=>x^n*(2*radius)⁻¹) := by
      funext x;by_cases hx:x∈Set.Icc (-radius) radius <;> simp [coordDensity,hx]
    rw [eq,integrable_indicator_iff measurableSet_Icc]
    exact (show Continuous (fun x : ℝ=>x^n*(2*radius)⁻¹) by fun_prop).continuousOn.integrableOn_compact isCompact_Icc
  simp_rw [product_density,←Finset.prod_mul_distrib]
  exact Integrable.fintype_prod (fun i=>scalar (k i))

theorem cube_mass (d : ℕ) : (∫ x,density d x)=1 := by
  simpa [coord_moments.1] using (cube_moment (d:=d) fun _=>0)

theorem cube_mean {d : ℕ} (i : Fin d) : (∫ x : Fin d→ℝ, x i*density d x)=0 := by
  classical
  have eq (x : Fin d→ℝ) : (∏ j,(x j)^(if i=j then 1 else 0))=x i := by simp
  have h:=cube_moment (d:=d) (fun j=>if i=j then 1 else 0)
  simp_rw [eq] at h
  rw [h,Finset.prod_eq_zero (Finset.mem_univ i) (by simp [coord_moments.2.1])]

theorem cube_covariance {d : ℕ} (i j : Fin d) :
    (∫ x : Fin d→ℝ,x i*x j*density d x)=if i=j then 1 else 0 := by
  classical
  let k:=fun l : Fin d=>(if i=l then 1 else 0)+(if j=l then 1 else 0)
  have eq (x : Fin d→ℝ) : (∏ l, (x l)^(k l))=x i*x j := by
    simp only [k,pow_add,Finset.prod_mul_distrib];simp
  have h:=cube_moment k
  simp_rw [eq] at h
  rw [h]
  by_cases hij : i=j
  · subst j
    simp only [if_true]
    apply Finset.prod_eq_one
    intro l _
    by_cases hl:i=l <;> simp [k,hl,coord_moments.1,coord_moments.2.2]
  · rw [if_neg hij]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [k,Ne.symm hij,coord_moments.2.1])

theorem cube_closed (d : ℕ) : IsClosed (cube d) := by
  change IsClosed {x : Fin d→ℝ | ∀ i,x i∈Set.Icc (-radius) radius}
  rw [show {x : Fin d→ℝ | ∀ i,x i∈Set.Icc (-radius) radius}=(⋂ i,(fun x : Fin d→ℝ=>x i) ⁻¹' Set.Icc (-radius) radius) by ext x;simp]
  exact isClosed_iInter (f:=fun i=>(fun x : Fin d→ℝ=>x i) ⁻¹' Set.Icc (-radius) radius)
    (fun i=>isClosed_Icc.preimage (continuous_apply i))

theorem cube_convex (d : ℕ) : Convex ℝ (cube d) := by
  intro x hx y hy a b ha hb hab i
  exact (convex_Icc (-radius) radius) (hx i) (hy i) ha hb hab

theorem cube_regular (d : ℕ) : UpperSemicontinuous (density d) ∧ Measurable (density d) ∧
    (∀ x,0≤density d x) ∧ (∀ x,density d (-x)=density d x) ∧ logConcave (density d) := by
  have C : 0<((2*radius)⁻¹)^d := by dsimp [radius];positivity
  refine ⟨(cube_closed d).upperSemicontinuous_indicator C.le,measurable_const.indicator (cube_closed d).measurableSet,?_,?_,?_⟩
  · intro x;by_cases hx : x∈cube d <;> simp [density,hx,C.le]
  · have sym (x:Fin d→ℝ) (hx : x∈cube d) : -x∈cube d := by intro i;exact ⟨by simpa using neg_le_neg (hx i).2,by simpa using neg_le_neg (hx i).1⟩
    intro x
    by_cases hx : x∈cube d
    · simp [density,hx,sym x hx]
    · have hn : -x∉cube d := fun h=>hx (by simpa using sym (-x) h)
      simp [density,hx,hn]
  · intro x y a b ha hb hab
    have nn : 0≤density d (a • x+b • y) := by apply Set.indicator_nonneg;exact fun _ _=>C.le
    by_cases hx : x∈cube d
    · by_cases hy : y∈cube d
      · have hxy := cube_convex d hx hy ha.le hb.le hab
        simp only [density,Set.indicator_of_mem hx,Set.indicator_of_mem hy,Set.indicator_of_mem hxy,←Real.rpow_add C,hab,Real.rpow_one,le_refl]
      · simpa [density,hy,Real.zero_rpow hb.ne'] using nn
    · simpa [density,hx,Real.zero_rpow ha.ne'] using nn

/-- In every positive dimension the even, upper semicontinuous log-concave unit-covariance
probability density of the cube vanishes at a point of any prescribed radius above √3. -/
theorem sharpness (d : ℕ) (i : Fin d) (R : ℝ) (hR : radius<R) :
    UpperSemicontinuous (density d) ∧ Measurable (density d) ∧ (∀ x,0≤density d x) ∧
    (∀ x,density d (-x)=density d x) ∧ logConcave (density d) ∧
    (∫ x,density d x)=1 ∧ (∀ j, (∫ x : Fin d→ℝ,x j*density d x)=0) ∧
    (∀ j k, (∫ x : Fin d→ℝ,x j*x k*density d x)=if j=k then 1 else 0) ∧
    0<density d 0 ∧ ∃ x : Fin d→ℝ, euclideanNorm x=R ∧ density d x=0 := by
  obtain ⟨u,m,n,s,c⟩:=cube_regular d
  refine ⟨u,m,n,s,c,cube_mass d,cube_mean,cube_covariance,?_,?_⟩
  · have h0 : (0:Fin d→ℝ)∈cube d := fun j=>⟨by simp [radius],by simp [radius]⟩
    simp [density,h0,radius]
  · let x:=fun j : Fin d=>if i=j then R else 0
    refine ⟨x,?_,?_⟩
    · simp [euclideanNorm,x,Real.sqrt_sq (show 0≤R by linarith [Real.sqrt_nonneg 3])]
    · exact Set.indicator_of_notMem (fun h=> (not_le.mpr hR) (by simpa [x] using (h i).2)) _

/-- Coordinate sections of the product cube, parametrized by the translated d-plane coordinate. -/
def cubeSection (d k : ℕ) (x : Fin d→ℝ) := {z : Fin k→ℝ | (x,z)∈cube d ×ˢ cube k}

theorem cube_volume (d : ℕ) : volume (cube d)=ENNReal.ofReal (2*radius)^d := by
  have eq : cube d=Set.univ.pi (fun _ : Fin d=>Set.Icc (-radius) radius) := by
    ext x;simp only [cube,Set.mem_setOf_eq,Set.mem_pi,Set.mem_univ,true_implies]
  rw [eq,volume_pi_pi]
  simp [Real.volume_Icc,two_mul,sub_neg_eq_add]

theorem section_sharpness (d k : ℕ) (i : Fin d) (R : ℝ) (hR : radius<R) :
    volume (cubeSection d k 0)=ENNReal.ofReal (2*radius)^k ∧
    ∃ x : Fin d→ℝ, euclideanNorm x=R ∧ cubeSection d k x=∅ ∧ volume (cubeSection d k x)=0 := by
  have h0 : (0:Fin d→ℝ)∈cube d := fun j=>⟨by simp [radius],by simp [radius]⟩
  have cs : cubeSection d k 0=cube k := by ext z;simp [cubeSection,h0]
  refine ⟨cs ▸ cube_volume k,?_⟩
  obtain ⟨x,hr,hx⟩:=(sharpness d i R hR).2.2.2.2.2.2.2.2.2
  have outside : x∉cube d := by
    intro h
    rw [density,Set.indicator_of_mem h] at hx
    exact (ne_of_gt (by dsimp [radius];positivity : 0<((2*radius)⁻¹)^d)) hx
  have cs' : cubeSection d k x=∅ := by ext z;simp [cubeSection,outside]
  exact ⟨x,hr,cs',by simp [cs']⟩

end IsotropicRadius
