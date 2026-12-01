module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Convex.TotallyBounded
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section
noncomputable section

section
namespace ProbabilityWidthKernel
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

end ProbabilityWidthKernel

namespace ProbabilityWidthKernel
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

end ProbabilityWidthKernel

namespace ProbabilitySimplexMagnitude
open ProbabilityWidthKernel MeasureTheory Set Finset Filter Topology Real
open scoped ENNReal

abbrev Space := lp (fun _ : ℕ => ℝ) 1
def laws : Set Space := {x | (∀ k,0≤x k) ∧ ‖x‖=1}

theorem abs_sum (x : Space) : HasSum (fun k => |x k|) ‖x‖ := by
  simpa [Real.norm_eq_abs] using lp.hasSum_norm (p:=1) (by simp) x
theorem law_sum {x : Space} (hx : x∈laws) : HasSum (fun k => x k) 1 := by
  simpa only [abs_of_nonneg (hx.1 _),hx.2] using abs_sum x

theorem law_coord {x : Space} (hx : x∈laws) (k : ℕ) : x k∈Set.Icc 0 1 := by
  refine ⟨hx.1 k,?_⟩
  have h := lp.norm_apply_le_norm one_ne_zero x k
  simpa [Real.norm_eq_abs,abs_of_nonneg (hx.1 k),hx.2] using h

theorem laws_closed : IsClosed laws := by
  have coord (k : ℕ) : Continuous (fun x : Space => x k) := (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 k).continuous
  have eq : laws=(⋂ k : ℕ,{x : Space | 0≤x k}) ∩ {x : Space | ‖x‖=1} := by ext; simp [laws]
  rw [eq]
  exact (isClosed_iInter (fun k => isClosed_le continuous_const (coord k))).inter (isClosed_eq continuous_norm continuous_const)

theorem laws_convex : Convex ℝ laws := by
  intro x hx y hy a b ha hb hab
  have coord (k : ℕ) : (a • x+b • y) k=a*x k+b*y k := rfl
  have pos (k : ℕ) : 0≤(a • x+b • y) k := by rw [coord]; positivity [hx.1 k,hy.1 k]
  refine ⟨pos,?_⟩
  have A := ((law_sum hx).mul_left a).add ((law_sum hy).mul_left b)
  have B := abs_sum (a • x+b • y)
  have z (k : ℕ) : |(a • x+b • y) k|=a*x k+b*y k := (abs_of_nonneg (pos k)).trans (coord k)
  simp only [z] at B
  simpa only [mul_one,hab] using B.unique A

theorem coordinate_energy {ι : Type*} [Fintype ι] [DecidableEq ι] (a x : ι→ℝ) (hx : ∀ i,x i∈Set.Icc 0 1) :
    energy (fun i j => |x i-x j|) a ≤ 2*(∑ i,a i)*(∑ i,a i*x i) := by
  let y (i : ι) := -x i
  have hy (i : ι) : y i∈Set.Icc (-1) 0 := ⟨by dsimp [y]; linarith [(hx i).2], neg_nonpos.mpr (hx i).1⟩
  have eq := line_energy a y hy
  rw [cumulative_integral a y hy] at eq
  have distEq (i j : ι) : |y i-y j|=|x i-x j| := by dsimp [y]; rw [show -x i- -x j= -(x i-x j) by ring,abs_neg]
  simp only [distEq,y,mul_neg,Finset.sum_neg_distrib,zero_mul,zero_sub,neg_neg] at eq
  linarith only [eq,integral_nonneg (μ:=interval (-1) 0) (fun s => sq_nonneg (cumulative a y s))]

theorem law_energy {S : Set Space} (hS : S⊆laws) : energyBound S 2 := by
  intro n x a hx
  have pairs (i j : Fin n) : HasSum (fun k => |x i k-x j k|) (dist (x i) (x j)) := by
    simpa [dist_eq_norm,lp.coeFn_sub] using abs_sum (x i-x j)
  have left := hasSum_sum (s:=univ) (fun i _ => hasSum_sum (s:=univ) (fun j _ => (pairs i j).mul_left (a i*a j)))
  have right := (hasSum_sum (s:=univ) (fun i _ => (law_sum (hS (hx i))).mul_left (a i))).mul_left (2*∑ i,a i)
  have H := hasSum_le (fun k => coordinate_energy a (fun i => x i k) (fun i => law_coord (hS (hx i)) k)) left right
  simpa [energy,pow_two,mul_assoc] using H

theorem probability_bounds {S : Set Space} (hS : S⊆laws) (hne : S.Nonempty) {t : ℝ} (ht : 0≤t) :
    BddAbove (ratios S t) ∧ 1≤magnitude S t ∧ magnitude S t≤exp (2*t) := by
  have upper : exp (t*2)∈upperBounds (ratios S t) := by
    rintro r (rfl|⟨n,x,a,hx,hm,he,rfl⟩)
    · exact (Real.exp_pos _).le
    · have h := exponential_bound (law_energy hS) ht x a hx
      rw [hm,one_pow] at h
      rwa [inv_eq_one_div,div_le_iff₀ he]
  obtain ⟨x,hx⟩ := hne
  have oneMem : 1∈ratios S t := by
    refine Or.inr ⟨1,fun _ => x,fun _ => 1,fun _ => hx,?_,?_,?_⟩ <;> simp [energy]
  exact ⟨⟨_,upper⟩,le_csSup ⟨_,upper⟩ oneMem,by simpa [mul_comm] using magnitude_upper (law_energy hS) ht⟩

end ProbabilitySimplexMagnitude

namespace ProbabilitySimplexMagnitude
open ProbabilityWidthKernel Set Finset Filter Topology Real
open scoped ENNReal Classical

def weight (n : ℕ) : ℝ := 1/((n:ℝ)+1)
def basis (n : ℕ) : Space := lp.single 1 n 1
def vertex (n : ℕ) : Space := (1-weight n) • basis 0 + weight n • basis (n+1)
def generators := insert (basis 0) (Set.range vertex)
def K := closure (convexHull ℝ generators)

theorem weight_pos (n : ℕ) : 0<weight n := by unfold weight; positivity
theorem weight_le (n : ℕ) : weight n≤1 := by unfold weight; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α:=ℝ) n]
theorem weight_zero : Tendsto weight atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem basis_norm (n : ℕ) : ‖basis n‖ = 1 := by rw [basis,lp.norm_single (by simp)]; norm_num

theorem basis_law (n : ℕ) : basis n∈laws := by
  refine ⟨fun k => ?_,basis_norm _⟩
  by_cases eq : k=n
  · subst k; simp [basis]
  · rw [basis,lp.single_apply_ne (E:=fun _ : ℕ => ℝ) 1 n 1 eq]

theorem vertex_law (n : ℕ) : vertex n∈laws :=
  laws_convex (basis_law 0) (basis_law _) (sub_nonneg.mpr (weight_le _)) (weight_pos _).le (by ring)

theorem limit_vertex : Tendsto vertex atTop (𝓝 (basis 0)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have bound (n : ℕ) : dist (vertex n) (basis 0) ≤ 2*weight n := by
    rw [dist_eq_norm]
    have eq : vertex n-basis 0 = weight n • (basis (n+1)-basis 0) := by unfold vertex; module
    rw [eq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (weight_pos _).le]
    have h := norm_sub_le (basis (n+1)) (basis 0)
    rw [basis_norm,basis_norm] at h
    nlinarith [mul_le_mul_of_nonneg_left h (weight_pos n).le]
  apply squeeze_zero (fun _ => dist_nonneg) bound
  simpa using weight_zero.const_mul 2

theorem compact_K : IsCompact K :=
  limit_vertex.isCompact_insert_range.totallyBounded.convexHull.closure.isCompact_of_isComplete isClosed_closure.isComplete
theorem convex_K : Convex ℝ K := (convex_convexHull ℝ _).closure
theorem vertices_K : generators ⊆ K := (subset_convexHull ℝ _).trans subset_closure
theorem base_K : basis 0∈K := vertices_K (Or.inl rfl)
theorem vertex_K (n : ℕ) : vertex n∈K := vertices_K (Or.inr ⟨n,rfl⟩)
theorem K_laws : K⊆laws := by
  apply closure_minimal _ laws_closed
  apply convexHull_min _ laws_convex
  rintro x (rfl|⟨n,rfl⟩)
  · exact basis_law 0
  · exact vertex_law n

/-- Coordinate range of a subset, valued in the extended nonnegative reals. -/
def coordWidth (S : Set Space) (j : ℕ) : ℝ≥0∞ :=
  ⨆ x : S, ⨆ y : S, ENNReal.ofReal (x.1 j-y.1 j)

/-- Every affine finite-dimensional section is specified by a translate of a finite span. -/
def sectionAt (S : Set Space) (o : Space) (V : Finset Space) : Set Space :=
  {x | x∈S ∧ x-o∈Submodule.span ℝ (↑V:Set Space)}

/-- First Holmes–Thompson intrinsic volume via its generating-measure width formula.
The ℓ¹ norm on any finite-dimensional section is the sum of the absolute values of
the restricted coordinate forms, so each restricted coordinate contributes twice its width. -/
def intrinsicVolume (S : Set Space) : ℝ≥0∞ :=
  ⨆ (o : Space) (V : Finset Space), 2*∑' j,coordWidth (sectionAt S o V) j

def directions (N : ℕ) : Finset Space := (Finset.range N).image (fun n => vertex n-basis 0)
def finiteSection (N : ℕ) := sectionAt K (basis 0) (directions N)

theorem base_section (N : ℕ) : basis 0∈finiteSection N :=
  ⟨base_K,by rw [sub_self]; exact Submodule.zero_mem _⟩
theorem vertex_section {n N : ℕ} (hn : n<N) : vertex n∈finiteSection N :=
  ⟨vertex_K _,Submodule.subset_span (Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr hn,rfl⟩)⟩
theorem width_ge {S : Set Space} {x y : Space} (hx : x∈S) (hy : y∈S) (j : ℕ) :
    ENNReal.ofReal (x j-y j) ≤ coordWidth S j :=
  le_iSup_of_le (⟨x,hx⟩ : S) (le_iSup_of_le (⟨y,hy⟩ : S) le_rfl)

theorem direction_width {n N : ℕ} (hn : n<N) :
    ENNReal.ofReal (weight n) ≤ coordWidth (finiteSection N) (n+1) := by
  have h := width_ge (vertex_section hn) (base_section N) (n+1)
  have V : vertex n (n+1)=weight n := by
    change (1-weight n)*basis 0 (n+1)+weight n*basis (n+1) (n+1)=_
    rw [basis,basis,lp.single_apply_self,lp.single_apply_ne _ _ _ (Nat.succ_ne_zero n)]; ring
  simpa only [V,basis,lp.single_apply_ne _ _ _ (Nat.succ_ne_zero n),sub_zero] using h

theorem finite_section_bound (N : ℕ) :
    ∑ n∈Finset.range N, ENNReal.ofReal (weight n) ≤ intrinsicVolume K := by
  let f := coordWidth (finiteSection N)
  have h : (∑ n∈Finset.range N,f (n+1)) ≤ ∑' j, f j := by
    let e : ℕ ↪ ℕ := ⟨Nat.succ,Nat.succ_injective⟩
    have I := ENNReal.sum_le_tsum (s:=(Finset.range N).map e) (f:=f)
    simpa [e] using I
  apply le_trans (Finset.sum_le_sum (fun n hn => direction_width (Finset.mem_range.mp hn)))
  apply h.trans
  apply le_trans _ (le_iSup_of_le (basis 0) (le_iSup_of_le (directions N) le_rfl))
  change (∑' j,f j) ≤ 2*(∑' j,f j)
  exact le_mul_of_one_le_left' (by norm_num)

theorem infinite_volume : intrinsicVolume K=⊤ := by
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro r
  obtain ⟨N,hN⟩ := (tendsto_atTop.mp Real.tendsto_sum_range_one_div_nat_succ_atTop (r:ℝ)).exists
  have H := finite_section_bound N
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => (weight_pos i).le)] at H
  apply le_trans _ H
  rw [←ENNReal.ofReal_coe_nnreal]
  apply ENNReal.ofReal_le_ofReal
  simpa [weight] using hN

theorem counterexample :
    IsCompact K ∧ Convex ℝ K ∧ intrinsicVolume K=⊤ ∧
      (∀ t>0, BddAbove (ratios K t) ∧ 1≤magnitude K t ∧ magnitude K t≤exp (2*t)) ∧
      Tendsto (magnitude K) (𝓝[>] 0) (𝓝 1) := by
  have bounds {t : ℝ} (ht : 0≤t) := probability_bounds K_laws ⟨basis 0,base_K⟩ ht
  refine ⟨compact_K,convex_K,infinite_volume,fun _ ht => bounds ht.le,?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ : ℝ => (1:ℝ)) (h:=fun t : ℝ => exp (2*t))
  · exact tendsto_const_nhds
  · have C : Continuous (fun t : ℝ => exp (2*t)) := by fun_prop
    simpa using (C.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  · filter_upwards [self_mem_nhdsWithin] with t ht; exact (bounds (le_of_lt ht)).2.1
  · filter_upwards [self_mem_nhdsWithin] with t ht; exact (bounds (le_of_lt ht)).2.2

end ProbabilitySimplexMagnitude
end

section
namespace ProbabilitySimplexMagnitude
open ProbabilityWidthKernel Real Finset Set Filter Topology
open scoped Classical

/-- Fix the coordinate group structure used by the ℓ¹ operations. -/
theorem coordinateAddClass : AddSubmonoidClass (AddSubgroup (PreLp (fun _ : ℕ=>ℝ))) (PreLp (fun _ : ℕ=>ℝ)) :=
  inferInstance

attribute [local instance 2000] coordinateAddClass

/-- Retain the mass in coordinate zero with weight ε; weight zero removes
the unused mass from the distance. -/
def record (ε : ℝ) (x : Space) : Space := x+((ε-1)*x 0) • basis 0

@[simp] theorem record_zero (ε : ℝ) (x : Space) : record ε x 0=ε*x 0 := by
  change x 0+((ε-1)*x 0)*basis 0 0=_
  simp [basis];ring

@[simp] theorem record_ne {k : ℕ} (hk : k≠0) (ε : ℝ) (x : Space) : record ε x k=x k := by
  change x k+((ε-1)*x 0)*basis 0 k=_
  rw [basis,lp.single_apply_ne (E:=fun _ : ℕ=>ℝ) 1 0 1 hk];ring

theorem record_sum {x : Space} (hx : x∈laws) : HasSum (fun k=>record 0 x k) (1-x 0) := by
  apply ((law_sum hx).sub (hasSum_ite_eq (0 : ℕ) (x 0))).congr_fun
  intro k
  by_cases h:k=0 <;> simp [h,record_ne]

theorem distance_record {ε : ℝ} (he : 0≤ε) (x y : Space) :
    dist (record ε x) (record ε y)=dist (record 0 x) (record 0 y)+ε*|x 0-y 0| := by
  have coord (e : ℝ) : HasSum (fun k=>|record e x k-record e y k|) (dist (record e x) (record e y)) := by
    simpa [dist_eq_norm,lp.coeFn_sub] using abs_sum (record e x-record e y)
  apply (coord ε).unique
  apply ((coord 0).add (hasSum_ite_eq (0 : ℕ) (ε*|x 0-y 0|))).congr_fun
  intro k
  by_cases h:k=0
  · simp [h,←mul_sub,abs_mul,abs_of_nonneg he]
  · simp [h,record_ne]

theorem missing_mass_gap {x y : Space} (hx : x∈laws) (hy : y∈laws) :
    |x 0-y 0|≤dist (record 0 x) (record 0 y) := by
  have upper {x y : Space} (hx : x∈laws) (hy : y∈laws) : (1-x 0)-(1-y 0)≤dist (record 0 x) (record 0 y) :=
    hasSum_le (fun k=>le_abs_self (record 0 x k-record 0 y k)) ((record_sum hx).sub (record_sum hy))
      (by simpa [dist_eq_norm,lp.coeFn_sub] using abs_sum (record 0 x-record 0 y))
  have hi:=upper hy hx
  rw [dist_comm] at hi
  exact abs_le.mpr ⟨by linarith [upper hx hy],by linarith⟩

theorem distance_comparison {x y : Space} (hx : x∈laws) (hy : y∈laws) {ε : ℝ} (he : 0≤ε) :
    dist (record 0 x) (record 0 y)≤dist (record ε x) (record ε y) ∧
    dist (record ε x) (record ε y)≤(1+ε)*dist (record 0 x) (record 0 y) := by
  rw [distance_record he]
  constructor
  · linarith [mul_nonneg he (abs_nonneg (x 0-y 0))]
  · nlinarith only [mul_le_mul_of_nonneg_left (missing_mass_gap hx hy) he]

theorem removed_energy {n} (x : Fin n→Space) (a : Fin n→ℝ) (hx : ∀i,x i∈laws) :
    energy (fun i j=>dist (record 0 (x i)) (record 0 (x j))) a≤
      2*(∑i,a i)*((∑i,a i)-(∑i,a i*x i 0)) := by
  let p i:=record 0 (x i)
  have ranges (k i) : p i k∈Set.Icc 0 1 := by
    by_cases h:k=0
    · simp [h,p]
    · simpa [p,h] using law_coord (hx i) k
  have pair (i j : Fin n) : HasSum (fun k=>|p i k-p j k|) (dist (p i) (p j)) := by
    simpa [dist_eq_norm,lp.coeFn_sub] using abs_sum (p i-p j)
  have left:=hasSum_sum (s:=univ) (fun i _=>hasSum_sum (s:=univ) (fun j _=>(pair i j).mul_left (a i*a j)))
  have right:=(hasSum_sum (s:=univ) (fun i _=>(record_sum (hx i)).mul_left (a i))).mul_left (2*∑i,a i)
  simpa only [energy,mul_sub,mul_one,Finset.sum_sub_distrib,mul_assoc] using
    hasSum_le (fun k=>coordinate_energy a (fun i=>p i k) (ranges k)) left right

def recordConstant (ε : ℝ) := (Nat.cast (R:=ℝ) 2)+(1-ε)^(Nat.succ 1)/(Nat.cast (R:=ℝ) 2*ε)

theorem record_energy {S : Set Space} (hS : S⊆laws) {ε : ℝ} (he : 0<ε) :
    energyBound (record ε '' S) (recordConstant ε) := by
  rintro n p a hp
  choose x hx eq using hp
  have q : p=fun i=>record ε (x i) := funext (fun i=>(eq i).symm)
  rw [q]
  let A:=∑i,a i
  let M:=∑i,a i*x i 0
  let R:=energy (fun i j=>dist (record 0 (x i)) (record 0 (x j))) a
  let E:=energy (fun i j=>|x i 0-x j 0|) a
  have rest : R≤2*A*(A-M) := removed_energy x a (fun i=>hS (hx i))
  have defic:=first_moment_deficit (by norm_num : (0:ℝ)<1) a (fun i=>x i 0) (fun i=>law_coord (hS (hx i)) 0)
  change 2*(M-A*((0+1)/2))^2≤(1-0)*((1-0)/2*A^2-E) at defic
  have total : energy (fun i j=>dist (record ε (x i)) (record ε (x j))) a=R+ε*E := by
    simp only [distance_record he.le,R,E,energy,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1;apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intros;ring
  change energy _ a≤recordConstant ε*A^2
  rw [total,recordConstant]
  have aux : (1-ε)^2/(2*ε)*(2*ε)=(1-ε)^2 := div_mul_cancel₀ _ (by positivity)
  apply (mul_le_mul_iff_left₀ (show 0<2*ε by positivity)).mp
  nlinarith only [mul_le_mul_of_nonneg_right rest (by positivity : 0≤2*ε),
    mul_le_mul_of_nonneg_right defic (by positivity : 0≤2*ε^2),
    sq_nonneg (2*ε*M+(1-ε)*A),congrArg (fun z : ℝ=>z*A^2) aux]

theorem recorded_magnitude {S : Set Space} (hS : S⊆laws) {ε t : ℝ} (he : 0<ε) (ht : 0≤t) :
    BddAbove (ratios (record ε '' S) t) ∧ magnitude (record ε '' S) t≤exp (t*recordConstant ε) := by
  have e:=record_energy hS he
  refine ⟨⟨exp (t*recordConstant ε),?_⟩,magnitude_upper e ht⟩
  rintro r (rfl|⟨n,p,a,hp,ha,en,rfl⟩)
  · exact (exp_pos _).le
  · have h:=exponential_bound e ht p a hp
    rw [ha,one_pow] at h
    rwa [inv_eq_one_div,div_le_iff₀ en]
end ProbabilitySimplexMagnitude
end

section
namespace ProbabilitySimplexMagnitude.Weighted
open ProbabilityWidthKernel Set Finset Filter Topology Real
open scoped ENNReal Classical
attribute [local instance 2000] coordinateAddClass

structure Weights where
  value : ℕ→ℝ
  pos : ∀n,0<value n
  le_one : ∀n,value n≤1
  vanish : Tendsto value atTop (𝓝 0)
  divergent : Tendsto (fun N=>∑n∈Finset.range N,value n) atTop atTop

variable (w : Weights)
def vertex (n : ℕ) : Space := (1-w.value n) • basis 0 + w.value n • basis (n+1)
def generators := insert (basis 0) (Set.range (vertex w))
def K := closure (convexHull ℝ (generators w))
theorem vertex_law (n : ℕ) : vertex w n∈laws :=
  laws_convex (basis_law 0) (basis_law _) (sub_nonneg.mpr (w.le_one _)) (w.pos _).le (by ring)
theorem limit_vertex : Tendsto (vertex w) atTop (𝓝 (basis 0)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have bound (n : ℕ) : dist (vertex w n) (basis 0) ≤ 2*w.value n := by
    rw [dist_eq_norm]
    have eq : vertex w n-basis 0 = w.value n • (basis (n+1)-basis 0) := by unfold vertex; module
    rw [eq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (w.pos _).le]
    have h := norm_sub_le (basis (n+1)) (basis 0)
    rw [basis_norm,basis_norm] at h
    nlinarith [mul_le_mul_of_nonneg_left h (w.pos n).le]
  apply squeeze_zero (fun _ => dist_nonneg) bound
  simpa using w.vanish.const_mul 2

theorem compact_K : IsCompact (K w) :=
  (limit_vertex w).isCompact_insert_range.totallyBounded.convexHull.closure.isCompact_of_isComplete isClosed_closure.isComplete
theorem convex_K : Convex ℝ (K w) := (convex_convexHull ℝ _).closure
theorem vertices_K : (generators w) ⊆ (K w) := (subset_convexHull ℝ _).trans subset_closure
theorem base_K : basis 0∈(K w) := vertices_K w (Or.inl rfl)
theorem vertex_K (n : ℕ) : vertex w n∈(K w) := vertices_K w (Or.inr ⟨n,rfl⟩)
theorem K_laws : (K w)⊆laws := by
  apply closure_minimal _ laws_closed
  apply convexHull_min _ laws_convex
  rintro x (rfl|⟨n,rfl⟩)
  · exact basis_law 0
  · exact vertex_law w n

def directions (N : ℕ) : Finset Space := (Finset.range N).image (fun n => vertex w n-basis 0)
def finiteSection (N : ℕ) := sectionAt (K w) (basis 0) (directions w N)

theorem base_section (N : ℕ) : basis 0∈finiteSection w N :=
  ⟨(base_K w),by rw [sub_self]; exact Submodule.zero_mem _⟩
theorem vertex_section {n N : ℕ} (hn : n<N) : vertex w n∈finiteSection w N :=
  ⟨vertex_K w _,Submodule.subset_span (Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr hn,rfl⟩)⟩
theorem direction_width {n N : ℕ} (hn : n<N) :
    ENNReal.ofReal (w.value n) ≤ coordWidth (finiteSection w N) (n+1) := by
  have h := width_ge (vertex_section w hn) (base_section w N) (n+1)
  have V : vertex w n (n+1)=w.value n := by
    change (1-w.value n)*basis 0 (n+1)+w.value n*basis (n+1) (n+1)=_
    rw [basis,basis,lp.single_apply_self,lp.single_apply_ne _ _ _ (Nat.succ_ne_zero n)]; ring
  simpa only [V,basis,lp.single_apply_ne _ _ _ (Nat.succ_ne_zero n),sub_zero] using h

theorem finite_section_bound (N : ℕ) :
    ∑ n∈Finset.range N, ENNReal.ofReal (w.value n) ≤ intrinsicVolume (K w) := by
  let f := coordWidth (finiteSection w N)
  have h : (∑ n∈Finset.range N,f (n+1)) ≤ ∑' j, f j := by
    let e : ℕ ↪ ℕ := ⟨Nat.succ,Nat.succ_injective⟩
    have I := ENNReal.sum_le_tsum (s:=(Finset.range N).map e) (f:=f)
    simpa [e] using I
  apply le_trans (Finset.sum_le_sum (fun n hn => direction_width w (Finset.mem_range.mp hn)))
  apply h.trans
  apply le_trans _ (le_iSup_of_le (basis 0) (le_iSup_of_le (directions w N) le_rfl))
  change (∑' j,f j) ≤ 2*(∑' j,f j)
  exact le_mul_of_one_le_left' (by norm_num)

theorem infinite_volume : intrinsicVolume (K w)=⊤ := by
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro r
  obtain ⟨N,hN⟩ := (tendsto_atTop.mp w.divergent (r:ℝ)).exists
  have H := finite_section_bound w N
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => (w.pos i).le)] at H
  apply le_trans _ H
  rw [←ENNReal.ofReal_coe_nnreal]
  apply ENNReal.ofReal_le_ofReal
  exact hN

theorem counterexample :
    IsCompact (K w) ∧ Convex ℝ (K w) ∧ intrinsicVolume (K w)=⊤ ∧
      (∀ t>0, BddAbove (ratios (K w) t) ∧ 1≤magnitude (K w) t ∧ magnitude (K w) t≤exp (2*t)) ∧
      Tendsto (magnitude (K w)) (𝓝[>] 0) (𝓝 1) := by
  have bounds {t : ℝ} (ht : 0≤t) := probability_bounds (K_laws w) ⟨basis 0,(base_K w)⟩ ht
  refine ⟨(compact_K w),(convex_K w),(infinite_volume w),fun _ ht => bounds ht.le,?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ : ℝ => (1:ℝ)) (h:=fun t : ℝ => exp (2*t))
  · exact tendsto_const_nhds
  · have C : Continuous (fun t : ℝ => exp (2*t)) := by fun_prop
    simpa using (C.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  · filter_upwards [self_mem_nhdsWithin] with t ht; exact (bounds (le_of_lt ht)).2.1
  · filter_upwards [self_mem_nhdsWithin] with t ht; exact (bounds (le_of_lt ht)).2.2

end ProbabilitySimplexMagnitude.Weighted
end

section
namespace BanachMagnitude
open Real Finset Filter Topology
open scoped ENNReal
def step (n : ℕ) : ℝ := 1/((n:ℝ)+1)
theorem step_pos (n : ℕ) : 0<step n := by unfold step; positivity
theorem step_zero : Tendsto step atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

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

end BanachMagnitude
end

section
namespace ProbabilitySimplexMagnitude
open Set Real Filter Finset ProbabilityWidthKernel
open scoped Topology Classical

def originalSites (n : ℕ) : Fin (n+1)→Space := Fin.cases (basis 0) (fun j=>vertex j)
abbrev deletedSites (n : ℕ) (i : Fin (n+1)) := record 0 (originalSites n i)

theorem originalSites_mem (n : ℕ) (i : Fin (n+1)) : originalSites n i∈K :=
  Fin.cases base_K (fun j=>vertex_K j) i

theorem translated_coord (n : ℕ) (i : Fin (n+1)) (k : ℕ) :
    deletedSites n i (k+1)=BanachMagnitude.sites n i k := by
  rw [record_ne (Nat.succ_ne_zero k)]
  cases i using Fin.cases with
  | zero => simp [originalSites,basis,BanachMagnitude.sites,lp.single_apply_ne _ _ _ (Nat.succ_ne_zero k)]
  | succ j =>
    change (1-weight j)*basis 0 (k+1)+weight j*basis (j.val+1) (k+1)=BanachMagnitude.leaf j k
    simp only [basis,lp.single_apply_ne _ _ _ (Nat.succ_ne_zero k),mul_zero,zero_add]
    by_cases h:k=j.val
    · subst k;simp [BanachMagnitude.leaf,weight,BanachMagnitude.step]
    · simp [BanachMagnitude.leaf,Pi.single,Function.update,h]

theorem deletedSite_distance (n : ℕ) (i j : Fin (n+1)) :
    dist (deletedSites n i) (deletedSites n j)=dist (BanachMagnitude.sites n i) (BanachMagnitude.sites n j) := by
  let f (k : ℕ):=|deletedSites n i k-deletedSites n j k|
  have main : HasSum f (dist (deletedSites n i) (deletedSites n j)) := by
    simpa only [f,dist_eq_norm,lp.coeFn_sub,Pi.sub_apply] using abs_sum (deletedSites n i-deletedSites n j)
  have tail : HasSum (fun k=>f (k+1)) (dist (BanachMagnitude.sites n i) (BanachMagnitude.sites n j)) := by
    simpa only [f,translated_coord,dist_eq_norm,lp.coeFn_sub,Pi.sub_apply] using abs_sum (BanachMagnitude.sites n i-BanachMagnitude.sites n j)
  apply main.unique
  simpa [f,deletedSites] using (hasSum_nat_add_iff (f:=f) 1).mp tail

theorem deleted_mass {t : ℝ} (ht : 0≤t) (n : ℕ) : BanachMagnitude.mass t n∈ratios (record 0 '' K) t := by
  let M:=BanachMagnitude.mass t n
  have pos : 0<M := BanachMagnitude.mass_pos ht n
  let a (i : Fin (n+1)):=BanachMagnitude.weights t n i/M
  have C : (∑i,a i)=1 := by unfold a;rw [←Finset.sum_div];exact div_self pos.ne'
  have E : energy (fun i j=>exp (-(t*dist (deletedSites n i) (deletedSites n j)))) a=1/M := by
    unfold energy
    have term (i j : Fin (n+1)) : a i*a j*exp (-(t*dist (deletedSites n i) (deletedSites n j)))=
        a i/M*(BanachMagnitude.weights t n j*exp (-(t*dist (BanachMagnitude.sites n i) (BanachMagnitude.sites n j)))) := by
      rw [deletedSite_distance];unfold a;ring
    simp_rw [term,←Finset.mul_sum,BanachMagnitude.rows,mul_one]
    rw [←Finset.sum_div,C]
  exact Or.inr ⟨n+1,deletedSites n,a,fun i=>⟨_,originalSites_mem n i,rfl⟩,C,E ▸ one_div_pos.mpr pos,by simp [E,M]⟩

/-- Deleting the additional coordinate recovers the unbounded signed
magnitude ratios of the original harmonic simplex at every positive scale. -/
theorem deleted_infinite {t : ℝ} (ht : 0<t) : ¬BddAbove (ratios (record 0 '' K) t) := by
  rintro ⟨B,hB⟩
  let c:=t/(2*(1+t))
  have hc : 0<c := by dsimp [c];positivity
  have divg : Tendsto (fun n : ℕ=>∑j∈Finset.range n,BanachMagnitude.step j) atTop atTop := by
    simpa [BanachMagnitude.step] using Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨n,h⟩:=(divg.eventually (eventually_gt_atTop ((B-1)/c))).exists
  have near:=BanachMagnitude.mass_lower ht n
  change 1+c*_≤_ at near
  linarith [hB (deleted_mass ht.le n),(div_lt_iff₀ hc).mp h]

theorem interpolation (ε : ℝ) (he : 0<ε) (h₁ : ε≤1) :
    (∀x∈K,∀y∈K,dist (record 0 x) (record 0 y)≤dist (record ε x) (record ε y) ∧
      dist (record ε x) (record ε y)≤(1+ε)*dist (record 0 x) (record 0 y)) ∧
    ∀t>0,BddAbove (ratios (record ε '' K) t) ∧ magnitude (record ε '' K) t≤exp (t*recordConstant ε) ∧
      ¬BddAbove (ratios (record 0 '' K) t) := by
  refine ⟨fun _ hx _ hy=>distance_comparison (K_laws hx) (K_laws hy) he.le,?_⟩
  intro t ht
  exact ⟨(recorded_magnitude K_laws he ht.le).1,(recorded_magnitude K_laws he ht.le).2,deleted_infinite ht⟩
end ProbabilitySimplexMagnitude
end
