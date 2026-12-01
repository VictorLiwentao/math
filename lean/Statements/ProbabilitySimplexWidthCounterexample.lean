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

@[expose] public section
noncomputable section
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

namespace ProbabilitySimplexMagnitude
open ProbabilityWidthKernel Finset Real Filter Topology
open scoped ENNReal

def standard (m : ℕ) : Set Space := {x | x∈laws ∧ ∀ k,m≤k → x k=0}
def times (m : ℕ) := 2*(1-1/(m:ℝ))

theorem supported_sum {m : ℕ} {x : Space} (h : x∈standard m) :
    ∑ k∈Finset.range m,x k=1 := by
  have T : HasSum (fun k => x k) (∑ k∈Finset.range m,x k) := hasSum_sum_of_ne_finset_zero (s:=Finset.range m) (fun k hk => h.2 k (Nat.le_of_not_gt (fun H => hk (Finset.mem_range.mpr H))))
  exact T.unique (law_sum h.1)

theorem finite_energy {m : ℕ} (hm : 0<m) : energyBound (standard m) (times m) := by
  intro n x a hx
  let A := ∑ i,a i
  let M (k : ℕ) := ∑ i,a i*x i k
  let q := A/(m:ℝ)
  have hmR : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  have coord (k : ℕ) : energy (fun i j => |x i k-x j k|) a ≤ (2*A-4*q)*M k+2*q^2 := by
    have H := first_moment_deficit (by norm_num : (0:ℝ)<1) a (fun i => x i k) (fun i => law_coord (hx i).1 k)
    change energy _ a≤(2*(∑ i,a i)-4*q)*(∑ i,a i*x i k)+2*q^2
    unfold M at *
    nlinarith only [H,sq_nonneg ((∑ i,a i*x i k)-q)]
  have dist_sum (i j : Fin n) : dist (x i) (x j)=∑ k∈Finset.range m, |x i k-x j k| := by
    have T : HasSum (fun k => |x i k-x j k|) (dist (x i) (x j)) := by simpa [dist_eq_norm,lp.coeFn_sub] using abs_sum (x i-x j)
    apply T.unique
    apply hasSum_sum_of_ne_finset_zero
    intro k hk
    have H : m≤k := Nat.le_of_not_gt (fun h => hk (Finset.mem_range.mpr h))
    simp [(hx i).2 k H,(hx j).2 k H]
  have total : ∑ k∈Finset.range m,M k=A := by
    unfold M A
    rw [Finset.sum_comm]
    simp only [←Finset.mul_sum,supported_sum (hx _),mul_one]
  have energy_eq : energy (fun i j => dist (x i) (x j)) a=∑ k∈Finset.range m,energy (fun i j => |x i k-x j k|) a := by
    simp only [energy,dist_sum,Finset.mul_sum]
    rw [Finset.sum_comm (s:=Finset.range m)]
    apply Finset.sum_congr rfl
    intro i _; rw [Finset.sum_comm]
  rw [energy_eq]
  apply le_trans (Finset.sum_le_sum fun k _ => coord k)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,total,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  unfold q times A
  field_simp [hmR]
  ring_nf
  exact le_rfl

theorem standard_basis {m i : ℕ} (hi : i<m) : basis i∈standard m := by
  refine ⟨basis_law i,fun k hk => ?_⟩
  rw [basis,lp.single_apply_ne (E:=fun _ : ℕ => ℝ) 1 i 1 (by omega : k≠i)]

theorem basis_dist {i j : ℕ} (h : i≠j) : dist (basis i) (basis j)=2 := by
  have S := (hasSum_ite_eq i (1:ℝ)).add (hasSum_ite_eq j (1:ℝ))
  have D : HasSum (fun k => |basis i k-basis j k|) (dist (basis i) (basis j)) := by
    simpa [dist_eq_norm,lp.coeFn_sub] using abs_sum (basis i-basis j)
  have eq (k : ℕ) : |basis i k-basis j k|=(if k=i then 1 else 0)+(if k=j then 1 else 0) := by
    by_cases hi : k=i
    · subst k; simp [basis,lp.coeFn_single,Pi.single,Function.update,h]
    · by_cases hj : k=j
      · subst k; simp [basis,lp.coeFn_single,Pi.single,Function.update,hi]
      · simp [basis,lp.coeFn_single,Pi.single,Function.update,hi,hj]
  simp_rw [eq] at D
  norm_num at S ⊢
  exact D.unique S

def vertexBound (m : ℕ) (t : ℝ) := (m:ℝ)/(1+((m:ℝ)-1)*exp (-(2*t)))

theorem standard_bounds {m : ℕ} (hm : 0<m) {t : ℝ} (ht : 0≤t) :
    vertexBound m t ≤ magnitude (standard m) t ∧ magnitude (standard m) t ≤ exp (t*times m) := by
  refine ⟨?_,magnitude_upper (finite_energy hm) ht⟩
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have h1 : 1≤(m:ℝ) := by exact_mod_cast hm
  let z := exp (-(2*t))
  have M : (∑ i : Fin m, (1/(m:ℝ)))=1 := by simp [hmR.ne']
  have E : energy (fun i j : Fin m => exp (-(t*dist (basis i) (basis j)))) (fun _ => 1/(m:ℝ)) =
      (1+((m:ℝ)-1)*z)/(m:ℝ) := by
    have K (i j : Fin m) : exp (-(t*dist (basis i) (basis j))) = z+if i=j then 1-z else 0 := by
      by_cases h : i=j
      · subst j; simp
      · simp [z,basis_dist (show (i:ℕ)≠(j:ℕ) from fun e => h (Fin.ext e)),h,mul_comm]
    unfold energy
    simp_rw [K,mul_add,mul_ite,mul_zero,Finset.sum_add_distrib]
    simp [hmR.ne']
    field_simp; ring
  have pos : 0<1+((m:ℝ)-1)*z := by positivity [sub_nonneg.mpr h1,Real.exp_pos (-(2*t))]
  have witness : vertexBound m t∈ratios (standard m) t := by
    refine Or.inr ⟨m,fun i => basis i,fun _ => 1/(m:ℝ),fun i => standard_basis i.isLt,M,?_,?_⟩
    · rw [E]; exact div_pos pos hmR
    · rw [E,inv_div]; rfl
  exact le_csSup (probability_bounds (S:=standard m) (fun _ h => h.1) ⟨_,standard_basis hm⟩ ht).1 witness

theorem standard_slope {m : ℕ} (hm : 0<m) :
    Tendsto (fun t => (magnitude (standard m) t-1)/t) (𝓝[>] 0) (𝓝 (times m)) := by
  have hmR : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  have D := (hasDerivAt_const (0:ℝ) (m:ℝ)).div
    (((((hasDerivAt_id (0:ℝ)).const_mul 2).neg.exp).const_mul ((m:ℝ)-1)).const_add 1) (by simpa using hmR)
  have V : HasDerivAt (vertexBound m) (times m) 0 := by
    convert D using 1 <;> first | (funext x; rfl) | (simp [times]; field_simp <;> ring)
  have L : Tendsto (fun t => (vertexBound m t-1)/t) (𝓝[>] 0) (𝓝 (times m)) := by
    simpa [vertexBound,hmR,div_eq_mul_inv,mul_comm] using V.tendsto_slope_zero_right
  have U : Tendsto (fun t => (exp (t*times m)-1)/t) (𝓝[>] 0) (𝓝 (times m)) := by
    simpa [div_eq_mul_inv,mul_comm] using (((hasDerivAt_id (0:ℝ)).mul_const (times m)).exp).tendsto_slope_zero_right
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' L U
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_le_div_of_nonneg_right (sub_le_sub_right (standard_bounds hm (le_of_lt ht)).1 1) (le_of_lt ht)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_le_div_of_nonneg_right (sub_le_sub_right (standard_bounds hm (le_of_lt ht)).2 1) (le_of_lt ht)

theorem standard_intrinsic {m : ℕ} (hm : 2≤m) :
    intrinsicVolume (standard m)=2*(m : ℝ≥0∞) := by
  classical
  have bounds {S : Set Space} (hS : S⊆standard m) (j : ℕ) :
      coordWidth S j ≤ if j<m then 1 else 0 := by
    apply iSup_le; intro x; apply iSup_le; intro y
    by_cases hj : j<m
    · rw [if_pos hj]
      apply le_trans _ ENNReal.ofReal_one.le
      apply ENNReal.ofReal_le_ofReal
      linarith [(law_coord (hS x.2).1 j).2,(law_coord (hS y.2).1 j).1]
    · simp [(hS x.2).2 j (Nat.le_of_not_gt hj),(hS y.2).2 j (Nat.le_of_not_gt hj),hj]
  apply le_antisymm
  · apply iSup_le; intro o; apply iSup_le; intro V
    apply mul_le_mul_right
    have h := ENNReal.tsum_le_tsum (fun j => bounds (S:=sectionAt (standard m) o V) (fun _ h => h.1) j)
    apply h.trans
    rw [tsum_eq_sum (s:=Finset.range m) (fun j hj => if_neg (fun h => hj (Finset.mem_range.mpr h)))]
    simp
    simpa using (Finset.card_filter_le (Finset.range m) (fun k : ℕ => k<m))
  · let V := (Finset.range m).image basis
    let S := sectionAt (standard m) 0 V
    have B (j : ℕ) (hj : j<m) : basis j∈S := by
      refine ⟨standard_basis hj,?_⟩
      rw [sub_zero]
      exact Submodule.subset_span (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩)
    have w (j : ℕ) (hj : j<m) : 1≤coordWidth S j := by
      obtain ⟨k,hk,ne⟩ : ∃ k : ℕ,k<m ∧ j≠k := by
        by_cases h : j=0
        · exact ⟨1,by omega,by omega⟩
        · exact ⟨0,by omega,h⟩
      have H := width_ge (B j hj) (B k hk) j
      simpa only [basis,lp.single_apply_self,lp.single_apply_ne (E:=fun _ : ℕ => ℝ) 1 k 1 ne,sub_zero,ENNReal.ofReal_one] using H
    apply le_trans _ (le_iSup_of_le (0 : Space) (le_iSup_of_le V le_rfl))
    apply mul_le_mul_right
    have F := Finset.sum_le_sum (s:=Finset.range m) (fun j hj => w j (Finset.mem_range.mp hj))
    have T := ENNReal.sum_le_tsum (s:=Finset.range m) (f:=coordWidth S)
    simpa using F.trans T

end ProbabilitySimplexMagnitude
