module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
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
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.MeasureTheory.Function.SimpleFuncDense
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Tactic.FunProp
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
noncomputable section

section
namespace VariationDirections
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

end VariationDirections
end

section
namespace VariationDirections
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

end VariationDirections
end

section
namespace VariationClassification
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

end VariationClassification
end

section
namespace VariationClassification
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

end VariationClassification
end

section
namespace VariationClassification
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

end VariationClassification
end

section
namespace VariationClassification
open VariationDirections MeasureTheory Finset Set Filter Topology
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

end VariationClassification
end

section
namespace VariationClassification
open MeasureTheory Set Finset Filter
variable {ι : Type*} [Fintype ι]

theorem integral_square_lower {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {f : α→ℝ} (hf : Integrable f μ) (h2 : Integrable (fun x => (f x)^2) μ) (hm : 0<μ.real univ) :
    (∫ x,f x ∂μ)^2 ≤ μ.real univ*(∫ x,(f x)^2 ∂μ) := by
  let c := (∫ x,f x ∂μ)/μ.real univ
  have h := integral_nonneg (μ:=μ) fun x => sq_nonneg (f x-c)
  have e (x : α) : (f x-c)^2=(f x)^2-2*c*f x+c^2 := by ring
  have hsub : Integrable (fun x => (f x)^2-2*c*f x) μ := h2.sub (hf.const_mul _)
  simp_rw [e] at h
  rw [integral_add hsub (integrable_const (c^2)),integral_sub h2 (hf.const_mul (2*c)),integral_const_mul,
    integral_const,smul_eq_mul] at h
  dsimp [c] at h
  field_simp at h
  nlinarith only [h,hm]

theorem line_exact_deficit {a b : ℝ} (hab : a≤b) (w x : ι→ℝ) (hx : ∀ i,x i∈Icc a b) :
    (b-a)/2*(∑ i,w i)^2 - energy (fun i j => |x i-x j|) w =
      2*(∫ s,(cumulative w x s-(∑ i,w i)/2)^2 ∂interval a b) := by
  let μ := interval a b
  let m := ∑ i,w i
  let f := cumulative w x
  have h1 : Integrable f μ := cumulative_integrable a b w x
  have h2 : Integrable (fun s => (f s)^2) μ := cumulative_sq_integrable a b w x
  have hs : Integrable (fun s => (f s)^2-m*f s) μ := h2.sub (h1.const_mul _)
  have e (s : ℝ) : (f s-m/2)^2=(f s)^2-m*f s+(m/2)^2 := by ring
  change (b-a)/2*m^2-_ = 2*∫ s,(f s-m/2)^2 ∂μ
  simp_rw [e]
  rw [integral_add hs (integrable_const _),integral_sub h2 (h1.const_mul m),integral_const_mul,integral_const,
    line_energy w x hx,smul_eq_mul,show μ.real univ=b-a by simp [μ,interval,Measure.real,Real.volume_Ioc,hab]]
  dsimp [f,μ,m]
  ring

theorem interval_identity {a b : ℝ} (hab : a≤b) :
    (∫ s,s ∂interval a b)=(b^2-a^2)/2 := by
  rw [←intervalIntegral.integral_of_le hab]
  exact integral_id

theorem weighted_cut_interval {a b x : ℝ} (hx : x∈Icc a b) :
    (∫ s,s*cut x s ∂interval a b)=(b^2-x^2)/2 := by
  have eq : (fun s : ℝ => s*cut x s)=(Ioi x).indicator (fun s => s) := by
    funext s
    by_cases h : x<s <;> simp [Set.indicator,cut,h]
  have sub : Ioi x∩Ioc a b=Ioc x b := by ext; simp [Set.mem_Ioc];grind
  rw [eq,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,sub]
  exact interval_identity hx.2

theorem second_moment_deficit {a b R : ℝ} (hab : a<b) (ha : -R≤a) (hb : b≤R)
    (w x : ι→ℝ) (hx : ∀ i,x i∈Icc a b) :
    ((∑ i,w i*(x i)^2)-(∑ i,w i)*((a^2+b^2)/2))^2 ≤
      (2*R^2*(b-a))*((b-a)/2*(∑ i,w i)^2-energy (fun i j => |x i-x j|) w) := by
  let μ := interval a b
  let m := ∑ i,w i
  let f (s : ℝ) := cumulative w x s-m/2
  have hf : Integrable f μ := (cumulative_integrable a b w x).sub (integrable_const _)
  have h2 : Integrable (fun s => (f s)^2) μ := by
    have i2 := cumulative_sq_integrable a b w x
    have h : Integrable (fun s => (cumulative w x s)^2-m*cumulative w x s+(m/2)^2) μ :=
      (i2.sub ((cumulative_integrable a b w x).const_mul _)).add (integrable_const _)
    exact h.congr (.of_forall fun s => by dsimp [f];ring)
  have bound : ∀ᵐ s ∂μ,‖s‖≤R := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with s hs
    exact abs_le.mpr ⟨ha.trans hs.1.le,hs.2.trans hb⟩
  have hsf : Integrable (fun s => s*f s) μ := hf.bdd_mul measurable_id.aestronglyMeasurable bound
  have b2 : ∀ᵐ s ∂μ,‖s^2‖≤R^2 := bound.mono fun s hs => by simpa [norm_pow] using pow_le_pow_left₀ (norm_nonneg _) hs 2
  have hsf2 : Integrable (fun s => (s*f s)^2) μ := by simpa [mul_pow] using h2.bdd_mul (measurable_id.pow_const 2).aestronglyMeasurable b2
  have mass : μ.real univ=b-a := by simp [μ,interval,Measure.real,Real.volume_Ioc,hab.le]
  have j := integral_square_lower μ hsf hsf2 (mass ▸ sub_pos.mpr hab)
  have upper : (∫ s,(s*f s)^2 ∂μ) ≤ R^2*∫ s,(f s)^2 ∂μ := by
    rw [←integral_const_mul]
    apply integral_mono_ae hsf2 (h2.const_mul _)
    filter_upwards [b2] with s hs
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hs) (sq_nonneg _)
  have inner : (∫ s,s*f s ∂μ)=
      (m*((a^2+b^2)/2)-(∑ i,w i*(x i)^2))/2 := by
    have term (i : ι) : Integrable (fun s => w i*(s*cut (x i) s)) μ :=
      ((cut_integrable a b (x i)).bdd_mul measurable_id.aestronglyMeasurable bound).const_mul _
    have id (s : ℝ) : s*f s= (∑ i,w i*(s*cut (x i) s)) - (m/2)*s := by
      dsimp [f,cumulative];rw [mul_sub,Finset.mul_sum];congr 1 <;> first | ring | apply Finset.sum_congr rfl;intros;ring
    simp_rw [id]
    have iid : Integrable (fun s : ℝ => s) μ := (integrable_const R).mono' measurable_id.aestronglyMeasurable bound
    rw [integral_sub (integrable_finsetSum _ fun i _ => term i) (iid.const_mul _),integral_finsetSum _ fun i _ => term i,
      integral_const_mul]
    dsimp only [μ]
    simp_rw [integral_const_mul,weighted_cut_interval (hx _),interval_identity hab.le]
    dsimp [m]
    rw [Finset.sum_mul]
    have localid (i : ι) : w i*((b^2-(x i)^2)/2)=(b^2/2)*w i-(w i*(x i)^2)/2 := by ring
    simp_rw [localid,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_div]
    simp only [←Finset.sum_mul]
    ring
  rw [inner,mass] at j
  rw [line_exact_deficit hab.le w x hx]
  change _≤2*R^2*(b-a)*(2*∫ s,(f s)^2 ∂μ)
  nlinarith only [j,mul_le_mul_of_nonneg_left upper (sub_nonneg.mpr hab.le)]
end VariationClassification
end

section
namespace VariationClassification
open MeasureTheory Set Metric
open scoped RealInnerProductSpace
variable {Y J : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
variable (ν : Measure Y) [IsFiniteMeasure ν] [ν.IsOpenPosMeasure] [Fintype J]

theorem continuous_l2_sq (f : C(Y,ℝ)) :
    ‖ContinuousMap.toLp 2 ν ℝ f‖^2=∫ y,(f y)^2 ∂ν := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) ν f] with y hy
  change inner ℝ ((ContinuousMap.toLp 2 ν ℝ f) y) ((ContinuousMap.toLp 2 ν ℝ f) y) = (f y)^2
  rw [hy,Real.inner_apply,pow_two]

/-- A continuous function approximable in mean square by a fixed finite
collection of continuous functions belongs exactly to their span everywhere. -/
theorem finite_features_closed (φ : J→C(Y,ℝ)) (f : C(Y,ℝ))
    (approx : ∀ ε>0,∃ c:J→ℝ,(∫ y,((∑ i,c i*(φ i) y)-f y)^2 ∂ν)<ε) :
    ∃ c:J→ℝ,∀ y,(∑ i,c i*(φ i) y)=f y := by
  classical
  let L := ContinuousMap.toLp (α:=Y) (E:=ℝ) 2 ν ℝ
  let V := Submodule.span ℝ (Set.range fun i => L (φ i))
  letI : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have h : L f∈closure (V : Set _) := by
    rw [Metric.mem_closure_iff]
    intro ε he
    obtain ⟨c,hc⟩ := approx (ε^2) (sq_pos_of_pos he)
    let g := ∑ i,c i • φ i
    refine ⟨L g,?_,?_⟩
    · apply (Submodule.mem_span_range_iff_exists_fun ℝ).mpr
      exact ⟨c,by simp [g]⟩
    · have eq := continuous_l2_sq ν (g-f)
      change ‖L (g-f)‖^2=_ at eq
      rw [map_sub] at eq
      simp only [g,ContinuousMap.sub_apply,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul] at eq
      rw [dist_comm,dist_eq_norm]
      have small : ‖L g-L f‖^2<ε^2 := eq.trans_lt hc
      nlinarith [norm_nonneg (L g-L f)]
  rw [V.closed_of_finiteDimensional.closure_eq] at h
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp h
  have eq : L (∑ i,c i • φ i)=L f := by simpa using hc
  have out := ContinuousMap.toLp_injective ν eq
  refine ⟨c,fun y => ?_⟩
  simpa using DFunLike.congr_fun out y

end VariationClassification
end

section
namespace VariationClassification
open VariationDirections MeasureTheory Finset Set Filter Topology
open scoped RealInnerProductSpace
variable {ι : Type*} [Fintype ι] [Nonempty ι]
def lowValue (K : Set (Space ι)) (u : Sphere ι) := -supportValue K (-u.val)
def highValue (K : Set (Space ι)) (u : Sphere ι) := supportValue K u.val
def midValue (K : Set (Space ι)) (u : Sphere ι) := (lowValue K u+highValue K u)/2
def secondValue (K : Set (Space ι)) (u : Sphere ι) := ((lowValue K u)^2+(highValue K u)^2)/2
def sizeBound (K : Set (Space ι)) : ℝ := max 1 (sSup (norm '' K))

theorem sizeBound_one (K : Set (Space ι)) : 1≤sizeBound K := le_max_left _ _
theorem norm_le_sizeBound {K : Set (Space ι)} (hc : IsCompact K) {x : Space ι} (hx : x∈K) : ‖x‖≤sizeBound K :=
  (le_csSup (hc.image continuous_norm).bddAbove ⟨x,hx,rfl⟩).trans (le_max_right _ _)

theorem direction_range {K : Set (Space ι)} (hc : IsCompact K) (hn : K.Nonempty) (u : Sphere ι) :
    -(sizeBound K) ≤ lowValue K u ∧ highValue K u ≤ sizeBound K ∧
    lowValue K u≤highValue K u ∧ (∀ x∈K,⟪u.val,x⟫∈Icc (lowValue K u) (highValue K u)) := by
  have h (v : Space ι) (hv : ‖v‖=1) : supportValue K v≤sizeBound K := by
    obtain ⟨x,hx,eq⟩ := support_mem hc hn v
    rw [←eq]
    exact (real_inner_le_norm v x).trans (by rw [hv,one_mul];exact norm_le_sizeBound hc hx)
  have un : ‖u.val‖=1 := by simpa [Metric.mem_sphere] using u.property
  have pro (x : Space ι) (hx : x∈K) : ⟪u.val,x⟫∈Icc (lowValue K u) (highValue K u) := by
    have lo := le_support hc hx (-u.val)
    rw [inner_neg_left] at lo
    exact ⟨neg_le.mp (by simpa using lo),le_support hc hx _⟩
  obtain ⟨x,hx⟩ := hn
  exact ⟨neg_le_neg (h _ (by simpa using un)),h _ un,(pro _ hx).1.trans (pro _ hx).2,pro⟩

variable {K : Set (Space ι)} (hc : IsCompact K) (hn : K.Nonempty)
include hc hn in
theorem moments_continuous :
    Continuous (midValue K) ∧ Continuous (secondValue K) ∧ Continuous (breadth K) := by
  have h := continuous_support hc hn
  have a : Continuous (lowValue K) := (h.comp continuous_subtype_val.neg).neg
  have b : Continuous (highValue K) := h.comp continuous_subtype_val
  exact ⟨(a.add b).div_const _,((a.pow 2).add (b.pow 2)).div_const _,b.add (h.comp continuous_subtype_val.neg)⟩

def projEnergy {n : ℕ} (p : Fin n→Space ι) (w : Fin n→ℝ) (u : Sphere ι) :=
  energy (fun i j => |⟪u.val,p i⟫-⟪u.val,p j⟫|) w
def sampleMoment {n : ℕ} (p : Fin n→Space ι) (w : Fin n→ℝ) (k : ℕ) (u : Sphere ι) :=
  ∑ i,w i*⟪u.val,p i⟫^k

theorem project_energy_integral {n : ℕ} (p : Fin n→Space ι) (w : Fin n→ℝ) (e : Sphere ι) :
    (∫ u,projEnergy p w u ∂area ι)=projectionMean e.val*energy (fun i j => dist (p i) (p j)) w := by
  unfold projEnergy energy
  have m (i j : Fin n) : Integrable (fun u : Sphere ι => w i*w j*|⟪u.val,p i⟫-⟪u.val,p j⟫|) (area ι) :=
    (by fun_prop : Continuous _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => m i j,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ fun j _ => m i j,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul]
  simp_rw [←inner_sub_right]
  change _*projectionMean (p i-p j)=_
  rw [projectionMean_eq e,dist_eq_norm]
  ring

include hc hn in
theorem projected_errors {n : ℕ} (p : Fin n→Space ι) (w : Fin n→ℝ) (hp : ∀ i,p i∈K)
    (hw : ∑ i,w i=1) (u : Sphere ι) :
    let Δ := breadth K u/2-projEnergy p w u
    (sampleMoment p w 1 u-midValue K u)^2≤4*(sizeBound K)^3*Δ ∧
    (sampleMoment p w 2 u-secondValue K u)^2≤4*(sizeBound K)^3*Δ := by
  let R := sizeBound K
  let a := lowValue K u
  let b := highValue K u
  let z (i : Fin n) := ⟪u.val,p i⟫
  obtain ⟨ha,hb,hab,pr⟩ := direction_range hc hn u
  have width : breadth K u=b-a := by dsimp [breadth,a,b,lowValue,highValue];ring
  have rr : 1≤R := sizeBound_one _
  have well (i : Fin n) : z i∈Icc a b := pr _ (hp i)
  rw [width]
  by_cases lt : a<b
  · have h1 := first_moment_deficit lt w z well
    have h2 := second_moment_deficit lt ha hb w z well
    let D := (b-a)/2-projEnergy p w u
    simp only [hw,one_mul,one_pow,mul_one] at h1 h2
    change 2*(∑ i,w i*z i-(a+b)/2)^2≤(b-a)*D at h1
    change (∑ i,w i*(z i)^2-(a^2+b^2)/2)^2≤2*R^2*(b-a)*D at h2
    have nn : 0≤D := nonneg_of_mul_nonneg_right ((by positivity : 0≤2*(∑ i,w i*z i-(a+b)/2)^2).trans h1) (sub_pos.mpr lt)
    change -R≤a at ha
    change b≤R at hb
    have b1 : b-a≤2*(4*R^3) := by nlinarith [mul_nonneg (sq_nonneg (R+1)) (sub_nonneg.mpr rr),sq_nonneg R]
    have b2 : 2*R^2*(b-a)≤4*R^3 := by nlinarith only [mul_nonneg (sq_nonneg R) (show 0≤2*R-(b-a) by linarith)]
    constructor
    · change (∑ i,w i*(z i)^1-(a+b)/2)^2≤4*R^3*D
      simp only [pow_one]
      nlinarith only [h1,mul_le_mul_of_nonneg_right b1 nn]
    · exact h2.trans (mul_le_mul_of_nonneg_right b2 nn)
  · have eq : a=b := le_antisymm hab (le_of_not_gt lt)
    have all (i : Fin n) : z i=b := le_antisymm (well i).2 (eq ▸ (well i).1)
    change (∑ i,w i*(z i)^1-(a+b)/2)^2 ≤ 4*R^3*((b-a)/2-energy (fun i j => |z i-z j|) w) ∧
      (∑ i,w i*(z i)^2-(a^2+b^2)/2)^2 ≤ 4*R^3*((b-a)/2-energy (fun i j => |z i-z j|) w)
    simp [eq,all,energy,←Finset.sum_mul,hw]

include hc hn in
theorem near_moments (e : Sphere ι) (sharp : maxEnergy K=intrinsicOne K e/2) (ε : ℝ) (he : 0<ε) :
    ∃ (n : ℕ) (p : Fin n→Space ι) (w : Fin n→ℝ),
      (∫ u,(sampleMoment p w 1 u-midValue K u)^2 ∂area ι)<ε ∧
      (∫ u,(sampleMoment p w 2 u-secondValue K u)^2 ∂area ι)<ε := by
  let R := sizeBound K
  let c := projectionMean e.val
  have cp : 0<c := projectionMean_pos e
  have rp : 0<R := zero_lt_one.trans_le (sizeBound_one _)
  let B := 4*R^3*c
  have bp : 0<B := by dsimp [B];positivity
  obtain ⟨s,⟨n,p,w,hp,hw,rfl⟩,better⟩ := exists_lt_of_lt_csSup (s:=energies K) ⟨0,zero_mem_energies hn⟩
    (show maxEnergy K-ε/B<maxEnergy K by linarith [div_pos he bp])
  let M := intrinsicOne K e/2
  let I := energy (fun i j => dist (p i) (p j)) w
  change maxEnergy K-ε/B<I at better
  rw [sharp] at better
  have gain : B*(M-I)<ε := by
    have h : M-I<ε/B := by dsimp [M];linarith only [better]
    simpa [mul_comm] using (lt_div_iff₀ bp).mp h
  have fi {f : Sphere ι→ℝ} (hf : Continuous f) : Integrable f (area ι) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have cm (k : ℕ) : Continuous (sampleMoment p w k) := by unfold sampleMoment;fun_prop
  have ce : Continuous (projEnergy p w) := by unfold projEnergy energy;fun_prop
  obtain ⟨c1,c2,cw⟩ := moments_continuous hc hn
  have rhs : Continuous (fun u => 4*R^3*(breadth K u/2-projEnergy p w u)) :=
    continuous_const.mul ((cw.div_const 2).sub ce)
  have common : (∫ u,4*R^3*(breadth K u/2-projEnergy p w u) ∂area ι)<ε := by
    rw [integral_const_mul,integral_sub (fi (cw.div_const _)) (fi ce),integral_div,project_energy_integral p w e]
    change 4*R^3*((∫ u,breadth K u ∂area ι)/2-c*I)<ε
    apply lt_of_eq_of_lt _ gain
    dsimp [B,M,intrinsicOne]
    change _ = 4*R^3*c*((∫ u,breadth K u ∂area ι)/c/2-I)
    field_simp
  refine ⟨n,p,w,?_,?_⟩
  · exact (integral_mono (fi (((cm 1).sub c1).pow 2)) (fi rhs) (fun u => (projected_errors hc hn p w hp hw u).1)).trans_lt common
  · exact (integral_mono (fi (((cm 2).sub c2).pow 2)) (fi rhs) (fun u => (projected_errors hc hn p w hp hw u).2)).trans_lt common
end VariationClassification
end

section
namespace VariationClassification
open VariationDirections MeasureTheory Finset Set
open scoped RealInnerProductSpace
variable {ι : Type*} [Fintype ι] [Nonempty ι]

def coord (i : ι) : C(Sphere ι,ℝ) := ⟨fun u => u.val i,by fun_prop⟩
def pairCoord (b : ι×ι) : C(Sphere ι,ℝ) := coord b.1*coord b.2

theorem inner_coordinates (u x : Space ι) : ⟪u,x⟫=∑ i,x i*u i := by
  simp [PiLp.inner_apply,Real.inner_apply,mul_comm]

theorem square_coordinates (u x : Space ι) :
    ⟪u,x⟫^2=∑ b : ι×ι,(x b.1*x b.2)*(u b.1*u b.2) := by
  rw [inner_coordinates,pow_two,Finset.sum_mul,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

theorem exchange_features {n : ℕ} {J : Type*} [Fintype J] (w : Fin n→ℝ)
    (a : Fin n→J→ℝ) (b : J→ℝ) :
    (∑ j,(∑ i,w i*a i j)*b j) = ∑ i,w i*(∑ j,a i j*b j) := by
  simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem moment_features {K : Set (Space ι)} (hc : IsCompact K) (hn : K.Nonempty)
    (e : Sphere ι) (sharp : maxEnergy K=intrinsicOne K e/2) :
    (∃ v : ι→ℝ,∀ u : Sphere ι,midValue K u=∑ i,v i*u.val i) ∧
    (∃ A : (ι×ι)→ℝ,∀ u : Sphere ι,secondValue K u=∑ b,A b*(u.val b.1*u.val b.2)) := by
  have c := moments_continuous hc hn
  let m : C(Sphere ι,ℝ) := ⟨_,c.1⟩
  let s : C(Sphere ι,ℝ) := ⟨_,c.2.1⟩
  constructor
  · have h : ∀ ε>0,∃ v : ι→ℝ,(∫ u,((∑ j,v j*(coord j) u)-m u)^2 ∂area ι)<ε := by
      intro ε he
      obtain ⟨n,p,w,good,_⟩ := near_moments hc hn e sharp ε he
      refine ⟨fun j => ∑ i,w i*(p i) j,?_⟩
      have eq (u : Sphere ι) : (∑ j,(∑ i,w i*(p i) j)*(coord j) u)= sampleMoment p w 1 u := by
        rw [exchange_features (a:=fun i j => (p i) j)]
        simp [sampleMoment,inner_coordinates,coord]
      simp_rw [eq]
      exact good
    obtain ⟨v,hv⟩ := finite_features_closed (area ι) coord m h
    exact ⟨v,fun u => (hv u).symm⟩
  · have h : ∀ ε>0,∃ A : (ι×ι)→ℝ,(∫ u,((∑ b,A b*(pairCoord b) u)-s u)^2 ∂area ι)<ε := by
      intro ε he
      obtain ⟨n,p,w,_,good⟩ := near_moments hc hn e sharp ε he
      refine ⟨fun b => ∑ i,w i*((p i) b.1*(p i) b.2),?_⟩
      have eq (u : Sphere ι) : (∑ b,(∑ i,w i*((p i) b.1*(p i) b.2))*(pairCoord b) u)= sampleMoment p w 2 u := by
        rw [exchange_features (a:=fun i (b : ι×ι) => (p i) b.1*(p i) b.2)]
        simp [sampleMoment,square_coordinates,pairCoord,coord]
      simp_rw [eq]
      exact good
    obtain ⟨A,hA⟩ := finite_features_closed (area ι) pairCoord s h
    exact ⟨A,fun u => (hA u).symm⟩

/-- Necessity of a translated positive-semidefinite quadratic support
function. This also applies to bodies of empty ambient interior. -/
theorem support_rigidity {K : Set (Space ι)} (hc : IsCompact K) (hn : K.Nonempty)
    (e : Sphere ι) (sharp : maxEnergy K=intrinsicOne K e/2) :
    ∃ (v : ι→ℝ) (Q : (ι×ι)→ℝ),∀ u : Sphere ι,
      (breadth K u/2)^2=∑ b,Q b*(u.val b.1*u.val b.2) ∧
      supportValue K u.val=(∑ i,v i*u.val i)+Real.sqrt (∑ b,Q b*(u.val b.1*u.val b.2)) := by
  obtain ⟨⟨v,hv⟩,⟨A,hA⟩⟩ := moment_features hc hn e sharp
  refine ⟨v,fun b => A b-v b.1*v b.2,fun u => ?_⟩
  have width : breadth K u=highValue K u-lowValue K u := by dsimp [breadth,highValue,lowValue];ring
  have sq : (breadth K u/2)^2=secondValue K u-(midValue K u)^2 := by
    rw [width]
    unfold secondValue midValue
    ring
  have lin : (∑ i,v i*u.val i)^2=∑ b : ι×ι,(v b.1*v b.2)*(u.val b.1*u.val b.2) := by
    simpa only [inner_coordinates] using square_coordinates u.val (WithLp.toLp 2 v)
  have eq : (breadth K u/2)^2=∑ b : ι×ι,(A b-v b.1*v b.2)*(u.val b.1*u.val b.2) := by
    rw [sq,hA,hv,lin]
    simp [sub_mul,Finset.sum_sub_distrib]
  refine ⟨eq,?_⟩
  rw [←eq,Real.sqrt_sq (by rw [width]; linarith [(direction_range hc hn u).2.2.1]),←hv,width]
  change highValue K u= _ 
  unfold midValue
  ring

end VariationClassification
end

section
namespace VariationClassification
open VariationDirections Matrix Set Finset Metric
open scoped RealInnerProductSpace MatrixOrder
variable {ι : Type*} [Fintype ι] [Nonempty ι]

def quadValue (Q : (ι×ι)→ℝ) (x : ι→ℝ) := ∑ b,Q b*(x b.1*x b.2)
def symQuad (Q : (ι×ι)→ℝ) : Matrix ι ι ℝ := fun i j => (Q (i,j)+Q (j,i))/2

theorem symQuad_eval (Q : (ι×ι)→ℝ) (x : ι→ℝ) :
    x ⬝ᵥ (symQuad Q *ᵥ x) = quadValue Q x := by
  unfold quadValue
  rw [Fintype.sum_prod_type]
  have flip : (∑ i,∑ j,Q (j,i)*(x i*x j))=∑ i,∑ j,Q (i,j)*(x i*x j) := by
    rw [Finset.sum_comm]
    simp only [mul_comm (x _) (x _)]
  simp only [dotProduct,Matrix.mulVec,symQuad,Finset.mul_sum]
  have a (i j : ι) : x i*((Q (i,j)+Q (j,i))/2*x j)=
      (Q (i,j)*(x i*x j)+Q (j,i)*(x i*x j))/2 := by ring
  simp_rw [a,←Finset.sum_div,Finset.sum_add_distrib,flip]
  ring

theorem symQuad_positive (Q : (ι×ι)→ℝ) (h : ∀ u : Sphere ι,0≤quadValue Q u.val) :
    (symQuad Q).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    simp [symQuad,Matrix.conjTranspose_apply,add_comm]
  · intro x
    simp only [star_trivial,symQuad_eval]
    let v : Space ι := WithLp.toLp 2 x
    by_cases hz : v=0
    · have z : x=0 := congrArg WithLp.ofLp hz
      simp [z,quadValue]
    · have nv : 0<‖v‖ := norm_pos_iff.mpr hz
      let u : Sphere ι := ⟨‖v‖⁻¹ • v,by simp [Metric.mem_sphere,norm_smul,abs_of_pos nv,nv.ne']⟩
      have uv (i : ι) : u.val i=‖v‖⁻¹*x i := rfl
      have eq : quadValue Q u.val=(‖v‖⁻¹)^2*quadValue Q x := by
        unfold quadValue
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        rw [uv,uv]
        ring
      exact nonneg_of_mul_nonneg_right (eq ▸ h u) (sq_pos_of_pos (inv_pos.mpr nv))

/-- A translated, potentially degenerate, linear image of the Euclidean closed unit ball. -/
def ellipsoid (c : Space ι) (A : Space ι →ₗ[ℝ] Space ι) : Set (Space ι) :=
  (fun y => c+y) '' (A '' closedBall 0 1)

theorem ellipsoid_properties (c : Space ι) (A : Space ι →ₗ[ℝ] Space ι) :
    IsCompact (ellipsoid c A) ∧ (ellipsoid c A).Nonempty ∧ Convex ℝ (ellipsoid c A) := by
  have le : (0 : ℝ)≤1 := zero_le_one
  exact ⟨((isCompact_closedBall (0 : Space ι) 1).image A.continuous_of_finiteDimensional).image (continuous_const.add continuous_id),
    ((nonempty_closedBall.mpr le).image A).image _,((convex_closedBall (0 : Space ι) 1).linear_image A).translate c⟩

theorem eq_of_support {K L : Set (Space ι)} (ck : IsCompact K) (nk : K.Nonempty) (vk : Convex ℝ K)
    (cl : IsCompact L) (nl : L.Nonempty) (vl : Convex ℝ L)
    (eq : ∀ u : Sphere ι,supportValue K u.val=supportValue L u.val) : K=L := by
  have sub {S T : Set (Space ι)} (cs : IsCompact S) (ct : IsCompact T) (nt : T.Nonempty) (vt : Convex ℝ T)
      (same : ∀ u : Sphere ι,supportValue S u.val=supportValue T u.val) : S⊆T := by
    intro x hx
    by_contra h
    obtain ⟨f,b,small,large⟩ := geometric_hahn_banach_closed_point vt ct.isClosed h
    let z := (InnerProductSpace.toDual ℝ (Space ι)).symm f
    have act (y : Space ι) : ⟪z,y⟫=f y := InnerProductSpace.toDual_symm_apply
    have nz : z≠0 := by
      intro zz
      obtain ⟨y,hy⟩ := nt
      have l := act y; have r := act x
      simp only [zz,inner_zero_left] at l r
      linarith only [small y hy,large,l,r]
    have nr : 0<‖z‖ := norm_pos_iff.mpr nz
    let u : Sphere ι := ⟨‖z‖⁻¹ • z,by simp [Metric.mem_sphere,norm_smul,abs_of_pos nr,nr.ne']⟩
    have ev (y : Space ι) : ⟪u.val,y⟫=‖z‖⁻¹*(f y) := by
      change ⟪‖z‖⁻¹ • z,y⟫=_
      rw [real_inner_smul_left,act]
    obtain ⟨y,hy,ey⟩ := support_mem ct nt u.val
    have bad := le_support cs hx u.val
    rw [same u,←ey,ev,ev] at bad
    exact (not_lt_of_ge bad) (mul_lt_mul_of_pos_left ((small _ hy).trans large) (inv_pos.mpr nr))
  exact Subset.antisymm (sub ck cl nl vl eq) (sub cl ck nk vk (fun u => (eq u).symm))

theorem ball_attains (z : Space ι) : ∃ y∈closedBall (0 : Space ι) 1,⟪z,y⟫=‖z‖ := by
  by_cases hz : z=0
  · exact ⟨0,by simp,by simp [hz]⟩
  · have h := norm_pos_iff.mpr hz
    refine ⟨‖z‖⁻¹ • z,by simp [Metric.mem_closedBall,norm_smul,abs_of_pos h,h.ne'],?_⟩
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp

theorem inner_dot (x y : Space ι) : ⟪x,y⟫=x.ofLp ⬝ᵥ y.ofLp := by
  simp [inner_coordinates,dotProduct,mul_comm]

theorem symmetric_ellipsoid_support [DecidableEq ι] (c : Space ι) (A : Matrix ι ι ℝ) (sy : Aᵀ=A)
    (u : Space ι) :
    supportValue (ellipsoid c (Matrix.toEuclideanLin A)) u=⟪u,c⟫+‖Matrix.toEuclideanLin A u‖ := by
  let T := Matrix.toEuclideanLin A
  have swap (y : Space ι) : ⟪u,T y⟫=⟪T u,y⟫ := by
    rw [inner_dot,inner_dot]
    change u.ofLp ⬝ᵥ (A *ᵥ y.ofLp)=(A *ᵥ u.ofLp) ⬝ᵥ y.ofLp
    rw [Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose,sy]
  have pr := ellipsoid_properties c T
  obtain ⟨x,⟨_,⟨y,hy,rfl⟩,rfl⟩,ex⟩ := support_mem pr.1 pr.2.1 u
  rw [inner_add_right,swap] at ex
  apply le_antisymm
  · rw [←ex]
    have n : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hy
    linarith only [(real_inner_le_norm (T u) y).trans (mul_le_of_le_one_right (norm_nonneg _) n)]
  · obtain ⟨y,hy,eq⟩ := ball_attains (T u)
    have l := le_support pr.1 (x:=c+T y) ⟨_,⟨y,hy,rfl⟩,rfl⟩ u
    rw [inner_add_right,swap,eq] at l
    exact l

/-- The sharp mean-width magnitude bound can hold for a compact convex set
only when the set itself is a translated linear image of the closed unit ball. -/
theorem sharp_implies_ellipsoid {K : Set (Space ι)} (ck : IsCompact K) (nk : K.Nonempty)
    (vk : Convex ℝ K) (e : Sphere ι) (sharp : maxEnergy K=intrinsicOne K e/2) :
    ∃ (c : Space ι) (T : Space ι→ₗ[ℝ]Space ι), K=ellipsoid c T := by
  classical
  obtain ⟨v,Q,h⟩ := support_rigidity ck nk e sharp
  let B := symQuad Q
  let S := CFC.sqrt B
  let c : Space ι := WithLp.toLp 2 v
  have ps : B.PosSemidef := symQuad_positive Q fun u => (sq_nonneg (breadth K u / 2)).trans_eq (h u).1
  have sy : Sᵀ=S := by simpa [S,Matrix.conjTranspose_eq_transpose_of_trivial] using (CFC.sqrt_nonneg B).posSemidef.isHermitian.eq
  let T := Matrix.toEuclideanLin S
  refine ⟨c,T,?_⟩
  have p := ellipsoid_properties c T
  apply eq_of_support ck nk vk p.1 p.2.1 p.2.2
  intro u
  rw [symmetric_ellipsoid_support c S sy,(h u).2,inner_coordinates]
  congr 1
  have sqrt_dot (x : ι→ℝ) : (S *ᵥ x) ⬝ᵥ (S *ᵥ x)=x ⬝ᵥ (B *ᵥ x) := by
    conv_rhs => rw [←CFC.sqrt_mul_sqrt_self B ps.nonneg,←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose,sy]
  have eq := sqrt_dot u.val.ofLp
  rw [symQuad_eval] at eq
  have ne : ‖T u.val‖^2=quadValue Q u.val := by
    rw [←real_inner_self_eq_norm_sq,inner_dot]
    exact eq
  change Real.sqrt (quadValue Q u.val)=‖T u.val‖
  rw [←ne,Real.sqrt_sq (norm_nonneg _)]
end VariationClassification
end

section
namespace VariationClassification
open VariationDirections MeasureTheory Finset Set Filter Metric TopologicalSpace
open scoped Topology
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem split_integral {J : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
    {f : X→ℝ} (hf : Integrable f μ) {q : X→J} (hq : Measurable q) (z : J→ℝ) :
    (∫ x,f x*z (q x) ∂μ)=∑ i,(∫ x in q ⁻¹' {i},f x ∂μ)*z i := by
  classical
  have m (i : J) : MeasurableSet (q ⁻¹' {i}) := hq (measurableSet_singleton _)
  have eq (x : X) : f x*z (q x)=∑ i,(q ⁻¹' {i}).indicator (fun y => f y*z i) x := by
    simp [Set.indicator,Set.mem_preimage,eq_comm]
  simp_rw [eq]
  rw [integral_finsetSum _ fun i _ => (hf.mul_const _).indicator (m i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_indicator (m _),integral_mul_const]

theorem finite_sample_integral {n : ℕ} {K : Set (Space ι)} (b : energyBound K (maxEnergy K))
    (p : Fin n→Space ι) (hp : ∀ i,p i∈K) {q : X→Fin n} (hq : Measurable q)
    {f : X→ℝ} (mf : Measurable f) (hf : Integrable f μ) (ck : IsCompact K) :
    (∫ w : X×X, f w.1*f w.2*dist (p (q w.1)) (p (q w.2)) ∂μ.prod μ)
      ≤maxEnergy K*(∫ x,f x ∂μ)^2 := by
  let a (i : Fin n) := ∫ x in q ⁻¹' {i},f x ∂μ
  have bound := b n p a hp
  have mass := split_integral hf hq (fun _ => (1:ℝ))
  simp only [mul_one] at mass
  rw [←mass] at bound
  apply le_trans (le_of_eq _) bound
  have m : Measurable (p ∘ q) := (measurable_of_countable p).comp hq
  have d (x y : X) : dist (p (q x)) (p (q y))≤diam K := dist_le_diam_of_mem ck.isBounded (hp _) (hp _)
  have integ : Integrable (fun w : X×X => f w.1*f w.2*dist (p (q w.1)) (p (q w.2))) (μ.prod μ) := by
    apply (hf.mul_prod hf).mul_bdd ((m.comp measurable_fst).dist (m.comp measurable_snd)).aestronglyMeasurable
    exact Eventually.of_forall (fun w => by simpa [Real.norm_eq_abs,abs_of_nonneg dist_nonneg] using d w.1 w.2)
  rw [integral_prod _ integ]
  have row (x : X) : (∫ y,f x*f y*dist (p (q x)) (p (q y)) ∂μ) =
      f x*(∑ j,a j*dist (p (q x)) (p j)) := by
    simp_rw [mul_assoc]
    rw [integral_const_mul,split_integral hf hq (fun j => dist (p (q x)) (p j))]
  simp_rw [row]
  rw [split_integral hf hq (fun i => ∑ j,a j*dist (p i) (p j))]
  simp only [energy,Finset.mul_sum,mul_assoc,a]

/-- Finite atomic signed energy bounds apply to pushforwards of arbitrary
integrable real densities on a sigma-finite measurable source. -/
theorem integral_energy_bound {K : Set (Space ι)} (ck : IsCompact K) (nk : K.Nonempty) (e : Sphere ι)
    {p : X→K} (hp : Measurable p) {f : X→ℝ} (mf : Measurable f) (hf : Integrable f μ) :
    (∫ w : X×X, f w.1*f w.2*dist (p w.1).val (p w.2).val ∂μ.prod μ)
      ≤maxEnergy K*(∫ x,f x ∂μ)^2 := by
  haveI : Nonempty K := nk.to_subtype
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp ck
  let v := denseSeq K
  let q (n : ℕ) (x : X) : Fin (n+1) := Fin.ofNat (n+1) (SimpleFunc.nearestPtInd v n (p x))
  have mq (n : ℕ) : Measurable (q n) := (measurable_of_countable (Fin.ofNat (n+1))).comp ((SimpleFunc.nearestPtInd v n).measurable.comp hp)
  have eq (n : ℕ) (x : X) : (q n x).val=SimpleFunc.nearestPtInd v n (p x) :=
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le (SimpleFunc.nearestPtInd_le ..))
  let site (n : ℕ) (i : Fin (n+1)) := (v i.val).val
  let F (n : ℕ) (w : X×X) := f w.1*f w.2*dist (site n (q n w.1)) (site n (q n w.2))
  have lim (x : X) : Tendsto (fun n => site n (q n x)) atTop (𝓝 (p x).val) := by
    have h : Tendsto (fun n => SimpleFunc.nearestPt v n (p x)) atTop (𝓝 (p x)) :=
      SimpleFunc.tendsto_nearestPt ((denseRange_denseSeq K) (p x))
    convert continuous_subtype_val.continuousAt.tendsto.comp h using 1
    funext n
    simp [site,eq,SimpleFunc.nearestPt]
  have ms (n : ℕ) : Measurable (site n ∘ q n) := (measurable_of_countable _).comp (mq n)
  have h := tendsto_integral_of_dominated_convergence (F:=F) (μ:=μ.prod μ)
    (fun w => (abs (f w.1)*abs (f w.2))*diam K)
    (fun n => (((mf.comp measurable_fst).mul (mf.comp measurable_snd)).mul ((ms n |>.comp measurable_fst).dist (ms n |>.comp measurable_snd))).aestronglyMeasurable)
    ((hf.abs.mul_prod hf.abs).mul_const _)
    (fun n => Eventually.of_forall (fun w => by
      simp only [F,Real.norm_eq_abs,abs_mul,abs_of_nonneg dist_nonneg]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact dist_le_diam_of_mem ck.isBounded (v _).property (v _).property))
    (Eventually.of_forall (fun w => tendsto_const_nhds.mul ((lim w.1).dist (lim w.2))))
  exact le_of_tendsto h (Eventually.of_forall (fun n =>
    finite_sample_integral (maximal_bound (general_width_bound ck nk e) nk) (site n)
      (fun i => (v _).property) (mq n) mf hf ck))
end VariationClassification
end

section
namespace VariationClassification
open VariationDirections MeasureTheory Set Metric
open scoped RealInnerProductSpace Topology
abbrev SliceBall (ι : Type*) [Fintype ι] := WithLp 2 (ℝ × Space ι)
variable {ι : Type*} [Fintype ι]
def taper {E : Type*} [SeminormedAddCommGroup E] (x : E) := max 0 (1-‖x‖^2)
def radialTerm {E : Type*} [SeminormedAddCommGroup E] (k : ℕ) (x : E) := (taper x)^(k+1)

theorem continuous_radialTerm {E : Type*} [SeminormedAddCommGroup E] (k : ℕ) : Continuous (radialTerm (E:=E) k) := by
  unfold radialTerm taper
  fun_prop

theorem radialTerm_compact {E : Type*} [SeminormedAddCommGroup E] [ProperSpace E] (k : ℕ) :
    HasCompactSupport (radialTerm (E:=E) k) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0:E) 1)
  intro x h
  have n : 1<‖x‖ := by simpa [Metric.mem_closedBall] using h
  simp [radialTerm,taper,max_eq_left (by nlinarith [sq_nonneg (‖x‖-1)] : 1-‖x‖^2≤0)]

def sliceCoeff (ι : Type*) [Fintype ι] (k : ℕ) := ∫ y : Space ι,radialTerm k y

theorem sliceCoeff_pos (k : ℕ) : 0<sliceCoeff ι k := by
  have h := (continuous_radialTerm (E:=Space ι) k).integral_pos_of_hasCompactSupport_nonneg_nonzero (μ:=volume)
    (radialTerm_compact k) (fun x => pow_nonneg (le_max_left _ _) _) (x:=0) (by simp [radialTerm,taper])
  exact h

theorem taper_prod (s : ℝ) (y : Space ι) :
    taper (WithLp.toLp 2 (s,y))=max 0 (1-s^2-‖y‖^2) := by
  simp [taper,WithLp.prod_norm_sq_eq_of_L2,abs_sq,sub_sub]

theorem sliced_term (s : ℝ) (k : ℕ) :
    (∫ y : Space ι,radialTerm k (WithLp.toLp 2 (s,y))) =
    (Real.sqrt (taper s))^(Module.finrank ℝ (Space ι))*(taper s)^(k+1)*sliceCoeff ι k := by
  have ts : taper s=max 0 (1-s^2) := by simp [taper,abs_sq]
  by_cases pos : 0<1-s^2
  · let t := 1-s^2
    let r := Real.sqrt t
    have ht : 0<t := pos
    have hr : 0<r := Real.sqrt_pos.mpr ht
    have eqr : r^2=t := Real.sq_sqrt ht.le
    have inp (y : Space ι) :
        radialTerm k (WithLp.toLp 2 (s,y))=t^(k+1)*radialTerm k (r⁻¹ • y) := by
      have f : t*(1-‖r⁻¹ • y‖^2)=1-s^2-‖y‖^2 := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),mul_pow,inv_pow,eqr]
        dsimp [t] at *
        field_simp
      unfold radialTerm
      rw [taper_prod,←f,←mul_pow]
      unfold taper
      rw [mul_max_of_nonneg _ _ ht.le,mul_zero]
    simp_rw [inp]
    rw [integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg volume _ hr.le,ts,max_eq_right ht.le,smul_eq_mul]
    change t^_*(r^_*sliceCoeff ι k)=r^_*t^_*sliceCoeff ι k
    ring
  · have z : taper s=0 := ts.trans (max_eq_left (le_of_not_gt pos))
    have f (y : Space ι) : radialTerm k (WithLp.toLp 2 (s,y))=0 := by
      unfold radialTerm
      rw [taper_prod,max_eq_left (by linarith [sq_nonneg ‖y‖])]
      simp
    simp [f,z]

/-- The finite differences select radial signed densities having a prescribed
power of the first coordinate in their one-dimensional marginal. -/
def radialMix (ι : Type*) [Fintype ι] : ℕ→ℕ→SliceBall ι→ℝ
  | 0,k,x => radialTerm k x/sliceCoeff ι k
  | n+1,k,x => radialMix ι n k x-radialMix ι n (k+1) x

theorem mix_vanish (n k : ℕ) {x : SliceBall ι} (hx : 1≤‖x‖) : radialMix ι n k x=0 := by
  induction n generalizing k with
  | zero =>
    have h : 1-‖x‖^2≤0 := by nlinarith [sq_nonneg (‖x‖-1)]
    simp [radialMix,radialTerm,taper,max_eq_left h]
  | succ n ih => simp [radialMix,ih]

theorem mix_regular (n k : ℕ) : Continuous (radialMix ι n k) ∧ HasCompactSupport (radialMix ι n k) := by
  induction n generalizing k with
  | zero =>
    refine ⟨(continuous_radialTerm _).div_const _,HasCompactSupport.intro (isCompact_closedBall (0:SliceBall ι) 1) ?_⟩
    intro x hx
    exact mix_vanish 0 k (by simpa [Metric.mem_closedBall] using (le_of_lt (lt_of_not_ge (show ¬ ‖x‖≤1 by simpa [Metric.mem_closedBall] using hx))))
  | succ n ih => exact ⟨(ih k).1.sub (ih _).1,(ih k).2.sub (ih _).2⟩

theorem mix_radial (n k : ℕ) {x y : SliceBall ι} (h : ‖x‖=‖y‖) : radialMix ι n k x=radialMix ι n k y := by
  induction n generalizing k with
  | zero => simp [radialMix,radialTerm,taper,h]
  | succ n ih => simp only [radialMix,ih]

def oneMarginal (ι : Type*) [Fintype ι] (n k : ℕ) (s : ℝ) :=
  (Real.sqrt (taper s))^(Module.finrank ℝ (Space ι))*(taper s)^(k+1)*(s^2)^n

theorem mix_fiber_integrable (n k : ℕ) (s : ℝ) : Integrable (fun y : Space ι => radialMix ι n k (WithLp.toLp 2 (s,y))) := by
  have c : Continuous (fun y : Space ι => radialMix ι n k (WithLp.toLp 2 (s,y))) :=
    (mix_regular n k).1.comp (by fun_prop)
  apply c.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_closedBall (0:Space ι) 1)
  intro y hy
  have h : 1<‖y‖ := by simpa [Metric.mem_closedBall] using hy
  apply mix_vanish
  have eq := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (s,y))
  change ‖WithLp.toLp 2 (s,y)‖^2=‖s‖^2+‖y‖^2 at eq
  nlinarith [norm_nonneg (WithLp.toLp 2 (s,y)),sq_nonneg ‖s‖,sq_nonneg (‖y‖-1)]

theorem sliced_mix (s : ℝ) (n k : ℕ) :
    (∫ y : Space ι,radialMix ι n k (WithLp.toLp 2 (s,y)))= oneMarginal ι n k s := by
  induction n generalizing k with
  | zero =>
    simp only [radialMix,integral_div,sliced_term,oneMarginal,pow_zero,mul_one,mul_div_cancel_right₀ _ (sliceCoeff_pos _).ne']
  | succ n ih =>
    simp only [radialMix,integral_sub (mix_fiber_integrable _ _ _) (mix_fiber_integrable _ _ _),ih,oneMarginal]
    by_cases pos : 0<1-s^2
    · have eq : taper s=1-s^2 := by simp [taper,abs_sq,max_eq_right pos.le]
      rw [pow_succ (s^2) n,pow_succ (taper s) (k+1)]
      rw [eq]
      ring
    · have eq : taper s=0 := by simp [taper,abs_sq,max_eq_left (le_of_not_gt pos)]
      simp [eq]

end VariationClassification
end

section
namespace VariationClassification
open VariationDirections MeasureTheory Metric Set
open scoped RealInnerProductSpace
variable {ι : Type*} [Fintype ι]
def radialAxis (ι : Type*) [Fintype ι] : SliceBall ι := WithLp.toLp 2 (1,0)
theorem radialAxis_norm : ‖radialAxis ι‖=1 := by
  simp [radialAxis]
theorem radialAxis_inner (s : ℝ) (y : Space ι) : ⟪radialAxis ι,WithLp.toLp 2 (s,y)⟫=s := by
  simp [radialAxis,WithLp.prod_inner_apply]

theorem mix_integrable_test (n k : ℕ) (g : SliceBall ι→ℝ) (hg : Continuous g) :
    Integrable (fun x => radialMix ι n k x*g x) := by
  apply ((mix_regular n k).1.mul hg).integrable_of_hasCompactSupport
  exact (mix_regular n k).2.mul_right

theorem axis_push (n k : ℕ) (f : ℝ→ℝ) (hf : Continuous f) :
    (∫ x : SliceBall ι,radialMix ι n k x*f ⟪radialAxis ι,x⟫) =
    ∫ s,oneMarginal ι n k s*f s := by
  let g (x : SliceBall ι) := radialMix ι n k x*f ⟪radialAxis ι,x⟫
  have m := WithLp.volume_preserving_toLp ℝ (Space ι)
  have emb := (MeasurableEquiv.toLp 2 (ℝ×Space ι)).measurableEmbedding
  have ig : Integrable g := mix_integrable_test n k _ (hf.comp (continuous_const.inner continuous_id))
  have ip := (m.integrable_comp_emb emb).mpr ig
  rw [←m.integral_comp emb g,Measure.volume_eq_prod]
  rw [integral_prod (fun x : ℝ×Space ι => g (WithLp.toLp 2 x)) ip]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun s => by simp only [g,radialAxis_inner,integral_mul_const,sliced_mix])

theorem mix_push (n k : ℕ) (v : SliceBall ι) (f : ℝ→ℝ) (hf : Continuous f) :
    (∫ x : SliceBall ι,radialMix ι n k x*f ⟪v,x⟫) =
    ∫ s,oneMarginal ι n k s*f (‖v‖*s) := by
  by_cases zero : v=0
  · simpa [zero] using axis_push (ι:=ι) n k (fun _ => f 0) continuous_const
  have vn : 0<‖v‖ := norm_pos_iff.mpr zero
  let u := ‖v‖⁻¹ • v
  have un : ‖u‖=1 := by simp [u,norm_smul,vn.ne']
  let a := radialAxis ι
  let R := (ℝ ∙ (a-u))ᗮ.reflection
  have ru : R a=u := Submodule.reflection_sub (radialAxis_norm.trans un.symm)
  have ve : ‖v‖ • u=v := by simp [u,smul_smul,vn.ne']
  let G (x : SliceBall ι) := radialMix ι n k x*f ⟪v,x⟫
  have mp := R.measurePreserving.integral_comp R.toMeasurableEquiv.measurableEmbedding G
  rw [←mp]
  have ev (x : SliceBall ι) : G (R x)=radialMix ι n k x*f (‖v‖*⟪a,x⟫) := by
    unfold G
    rw [mix_radial n k (R.norm_map x)]
    congr 2
    conv_lhs => rw [←ve,real_inner_smul_left,←ru,R.inner_map_map]
  simp_rw [ev]
  exact axis_push n k (fun t => f (‖v‖*t)) (hf.comp (continuous_const.mul continuous_id))

theorem mix_mass (n k : ℕ) :
    (∫ x : SliceBall ι,radialMix ι n k x)=∫ s,oneMarginal ι n k s := by
  simpa using axis_push (ι:=ι) n k (fun _ => (1:ℝ)) continuous_const
end VariationClassification
end

section
namespace VariationClassification
open VariationDirections MeasureTheory Metric Set Filter
open scoped Topology NNReal
variable {ι : Type*} [Fintype ι]
abbrev den (ι : Type*) [Fintype ι] (n : ℕ) := oneMarginal ι n 0
def massMoment (ι : Type*) [Fintype ι] (n : ℕ) : ℝ := ∫ s,den ι n s

theorem den_cont (n : ℕ) : Continuous (den ι n) := by unfold den oneMarginal taper;fun_prop
theorem den_nonneg (n : ℕ) (s : ℝ) : 0≤den ι n s := by unfold den oneMarginal taper;positivity
theorem den_zero {s : ℝ} (h : 1≤s^2) (n : ℕ) : den ι n s=0 := by simp [den,oneMarginal,taper,max_eq_left (sub_nonpos.mpr h)]
theorem den_pos {s : ℝ} (h : 0<s) (h1 : s<1) (n : ℕ) : 0<den ι n s := by
  have sq : s^2<1 := by nlinarith [mul_pos (sub_pos.mpr h1) (show 0<1+s by linarith)]
  have pos : 0<taper s := by simp [taper,abs_sq,max_eq_right (sub_nonneg.mpr sq.le),sub_pos.mpr sq]
  unfold den oneMarginal
  positivity
theorem den_even (n : ℕ) (s : ℝ) : den ι n (-s)=den ι n s := by simp [den,oneMarginal,taper]
theorem den_compact (n : ℕ) : HasCompactSupport (den ι n) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0:ℝ) 1)
  intro s hs
  have h : 1 < |s| := by simpa [Metric.mem_closedBall,Real.norm_eq_abs] using hs
  exact den_zero (by nlinarith [sq_abs s,sq_nonneg (|s|-1)]) n
theorem den_test (n : ℕ) (f : ℝ→ℝ) (hf : Continuous f) : Integrable (fun s => den ι n s*f s) :=
  ((den_cont n).mul hf).integrable_of_hasCompactSupport (den_compact n).mul_right

theorem massMoment_pos (n : ℕ) : 0<massMoment ι n := by
  exact (den_cont n).integral_pos_of_hasCompactSupport_nonneg_nonzero (den_compact n)
    (den_nonneg _) (ne_of_gt (den_pos (s:=1/2) (by norm_num) (by norm_num) n))

theorem den_succ (n : ℕ) (s : ℝ) : den ι (n+1) s=den ι n s*s^2 := by simp [den,oneMarginal,pow_succ,mul_assoc]
theorem den_zero_factor (n : ℕ) (s : ℝ) : den ι n s=den ι 0 s*(s^2)^n := by simp [den,oneMarginal]

theorem moment_ratio (B : ℝ) (h : ∀ n,massMoment ι (n+1)≤B*massMoment ι n) : 1≤B := by
  by_contra bad
  have b1 : B<1 := lt_of_not_ge bad
  have bn : 0<B := pos_of_mul_pos_left ((massMoment_pos (ι:=ι) 1).trans_le (h 0)) (massMoment_pos 0).le
  let q := (1+B)/2
  have bq : B<q := by dsimp [q];linarith
  have q1 : q<1 := by dsimp [q];linarith
  have qp : 0<q := bn.trans bq
  let f (s : ℝ) := den ι 0 s*max 0 (s^2-q)
  have cf : Continuous f := (den_cont 0).mul (by fun_prop)
  have kf : HasCompactSupport f := (den_compact 0).mul_right
  have nf (s : ℝ) : 0≤f s := mul_nonneg (den_nonneg ..) (le_max_left _ _)
  let t := Real.sqrt ((1+q)/2)
  have t2 : t^2=(1+q)/2 := Real.sq_sqrt (by positivity)
  have tp : 0<t := Real.sqrt_pos.mpr (by positivity)
  have t1 : t<1 := by nlinarith
  have perf : 0<f t := mul_pos (den_pos tp t1 _) (lt_max_of_lt_right (by linarith))
  have pos : 0<(∫ s,f s) := cf.integral_pos_of_hasCompactSupport_nonneg_nonzero kf nf perf.ne'
  have lo (n : ℕ) : q^n*(∫ s,f s)≤massMoment ι n := by
    rw [←integral_const_mul]
    apply integral_mono ((cf.integrable_of_hasCompactSupport kf).const_mul _) ((den_cont n).integrable_of_hasCompactSupport (den_compact _))
    intro s
    rw [den_zero_factor]
    by_cases high : 1≤s^2
    · simp [f,den_zero high]
    by_cases sm : s^2≤q
    · simp [f,max_eq_left (sub_nonpos.mpr sm),mul_nonneg (den_nonneg 0 s) (pow_nonneg (sq_nonneg s) n)]
    · have order : q^n≤(s^2)^n := pow_le_pow_left₀ qp.le (le_of_not_ge sm) n
      have ff : f s≤den ι 0 s := mul_le_of_le_one_right (den_nonneg ..) (max_le zero_le_one (by linarith))
      exact (mul_le_mul_of_nonneg_left ff (pow_nonneg qp.le _)).trans (by rw [mul_comm];exact mul_le_mul_of_nonneg_left order (den_nonneg ..))
  have up (n : ℕ) : massMoment ι n≤B^n*massMoment ι 0 := by
    induction n with
    | zero => simp
    | succ n ih => exact (h n).trans (by rw [pow_succ']; exact (mul_le_mul_of_nonneg_left ih bn.le).trans_eq (mul_assoc ..).symm)
  have small (n : ℕ) : (∫ s,f s)≤(B/q)^n*massMoment ι 0 := by
    have x := (lo n).trans (up n)
    rw [div_pow]
    calc _ ≤ B^n*massMoment ι 0/q^n := (le_div_iff₀ (pow_pos qp n)).mpr (by simpa [mul_comm] using x)
         _ = _ := by ring
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg bn.le qp.le) ((div_lt_one qp).mpr bq)).mul_const (massMoment ι 0)
  exact (not_lt_of_ge (le_of_tendsto_of_tendsto' (tendsto_const_nhds) lim small)) (by simpa using pos)

theorem den_first_zero (n : ℕ) : (∫ s,den ι n s*s)=0 := by
  have h := Measure.integral_comp_smul (volume : Measure ℝ) (fun s => den ι n s*s) (-1:ℝ)
  simp only [neg_one_smul,den_even,mul_neg,integral_neg,Module.finrank_self,pow_one,inv_neg,inv_one,abs_neg,abs_one,one_smul] at h
  linarith

def linePotential (ι : Type*) [Fintype ι] (n : ℕ) (r a : ℝ) := ∫ t,den ι n t*|a-r*t|
def lineEnergy (ι : Type*) [Fintype ι] (n : ℕ) := ∫ s,den ι n s*linePotential ι n 1 s

theorem potential_cont (n : ℕ) (r : ℝ) : Continuous (linePotential ι n r) := by
  let M : ℝ≥0 := ⟨massMoment ι n,(massMoment_pos n).le⟩
  apply LipschitzWith.continuous (K:=M)
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [Real.dist_eq,Real.dist_eq]
  unfold linePotential
  rw [←integral_sub (den_test n _ (by fun_prop)) (den_test n _ (by fun_prop))]
  apply (abs_integral_le_integral_abs).trans
  change _≤massMoment ι n*|a-b|
  rw [massMoment,←integral_mul_const]
  apply integral_mono ((den_test n _ (by fun_prop)).sub (den_test n _ (by fun_prop))).abs ((den_cont n).integrable_of_hasCompactSupport (den_compact n)|>.mul_const _)
  intro s
  change abs (den ι n s * abs (a-r*s) - den ι n s * abs (b-r*s)) ≤ den ι n s * abs (a-b)
  rw [←mul_sub,abs_mul,abs_of_nonneg (den_nonneg ..)]
  apply mul_le_mul_of_nonneg_left _ (den_nonneg ..)
  have e := abs_abs_sub_abs_le_abs_sub (a-r*s) (b-r*s)
  simpa using e

theorem line_energy_lower (n : ℕ) : massMoment ι n*massMoment ι (n+1)≤lineEnergy ι n := by
  let w := den ι n
  let M := massMoment ι n
  have l (s : ℝ) : M*|s|≤linePotential ι n 1 s := by
    have v := @abs_integral_le_integral_abs ℝ _ volume (fun t => w t*(s-t))
    dsimp only [w] at v
    simp_rw [abs_mul,abs_of_nonneg (den_nonneg (ι:=ι) n _)] at v
    have id (t : ℝ) : den ι n t*(s-t)=den ι n t*s-den ι n t*t := mul_sub .. 
    simp_rw [id] at v
    have is : Integrable (fun t => den ι n t*s) := den_test n _ continuous_const
    have it : Integrable (fun t => den ι n t*t) := den_test n _ continuous_id
    rw [integral_sub is it,integral_mul_const,den_first_zero,sub_zero,abs_mul] at v
    change |massMoment ι n| * |s| ≤ _ at v
    rw [abs_of_nonneg (massMoment_pos (ι:=ι) n).le] at v
    simpa [linePotential,w] using v
  unfold lineEnergy massMoment
  rw [←integral_const_mul]
  apply integral_mono (((den_cont (n+1)).integrable_of_hasCompactSupport (den_compact _)).const_mul _) (den_test _ _ (potential_cont ..))
  intro s
  change M*den ι (n+1) s≤den ι n s*linePotential ι n 1 s
  by_cases high : 1≤s^2
  · simp [den_zero high]
  · have small : s^2≤|s| := by nlinarith [sq_abs s,sq_nonneg (1-|s|),abs_nonneg s,mul_self_nonneg (|s|),mul_pos (show 0<1+|s| by positivity) (show 0<1-|s| by nlinarith [sq_abs s,sq_nonneg (|s|-1)] )]
    rw [den_succ]
    change M*(w s*s^2)≤w s*_
    calc _ =w s*(M*s^2) := by ring
         _ ≤ w s*(M*|s|) := by gcongr;exacts [den_nonneg ..,(massMoment_pos _).le]
         _ ≤ _ := mul_le_mul_of_nonneg_left (l s) (den_nonneg ..)
end VariationClassification
end

section
namespace VariationClassification
open VariationDirections MeasureTheory Metric Set
open scoped RealInnerProductSpace
variable {ι : Type*} [Fintype ι] [Nonempty ι]
def affineWidth (T : Space ι→ₗ[ℝ]Space ι) (u : Sphere ι) := ‖(LinearMap.adjoint T) u.val‖
def transform (c : Space ι) (T : Space ι→ₗ[ℝ]Space ι) (x : SliceBall ι) := c+T x.snd
def liftDirection (T : Space ι→ₗ[ℝ]Space ι) (u : Sphere ι) : SliceBall ι := WithLp.toLp 2 (0,LinearMap.adjoint T u.val)

theorem liftDirection_norm (T : Space ι→ₗ[ℝ]Space ι) (u : Sphere ι) : ‖liftDirection T u‖=affineWidth T u := by
  simp [liftDirection,affineWidth]

theorem liftDirection_inner (c : Space ι) (T : Space ι→ₗ[ℝ]Space ι) (u : Sphere ι) (x y : SliceBall ι) :
    ⟪u.val,transform c T x-transform c T y⟫=⟪liftDirection T u,x⟫-⟪liftDirection T u,y⟫ := by
  simp [transform,liftDirection,inner_sub_right,inner_add_right,WithLp.prod_inner_apply,LinearMap.adjoint_inner_left]

theorem affine_support (c : Space ι) (T : Space ι→ₗ[ℝ]Space ι) (u : Space ι) :
    supportValue (ellipsoid c T) u=⟪u,c⟫+‖LinearMap.adjoint T u‖ := by
  have p := ellipsoid_properties c T
  obtain ⟨x,⟨_,⟨y,hy,rfl⟩,rfl⟩,ex⟩ := support_mem p.1 p.2.1 u
  rw [inner_add_right,←LinearMap.adjoint_inner_left] at ex
  apply le_antisymm
  · rw [←ex]
    have n : ‖y‖≤1 := by simpa [Metric.mem_closedBall] using hy
    exact add_le_add_right ((real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) n)) _
  · obtain ⟨y,hy,eq⟩ := ball_attains (LinearMap.adjoint T u)
    have l := le_support p.1 (x:=c+T y) ⟨_,⟨y,hy,rfl⟩,rfl⟩ u
    rw [inner_add_right,←LinearMap.adjoint_inner_left,eq] at l
    exact l

theorem intrinsic_ellipsoid (c : Space ι) (T : Space ι→ₗ[ℝ]Space ι) (e : Sphere ι) :
    intrinsicOne (ellipsoid c T) e/2=(∫ u,affineWidth T u ∂area ι)/projectionMean e.val := by
  have wid (u : Sphere ι) : breadth (ellipsoid c T) u=2*affineWidth T u := by
    simp [breadth,affine_support,affineWidth,inner_neg_left]
    ring
  unfold intrinsicOne
  simp_rw [wid]
  rw [integral_const_mul]
  ring

theorem transform_mem (c : Space ι) (T : Space ι→ₗ[ℝ]Space ι) (x : SliceBall ι) (hx : ‖x‖≤1) :
    transform c T x∈ellipsoid c T := by
  refine ⟨_,⟨x.snd,?_,rfl⟩,rfl⟩
  simpa [Metric.mem_closedBall] using (WithLp.norm_snd_le ℝ x).trans hx

theorem transform_cont (c : Space ι) (T : Space ι→ₗ[ℝ]Space ι) : Continuous (transform c T) :=
  continuous_const.add (T.continuous_of_finiteDimensional.comp (by fun_prop))

theorem width_cont (T : Space ι→ₗ[ℝ]Space ι) : Continuous (affineWidth T) :=
  ((LinearMap.adjoint T).continuous_of_finiteDimensional.comp continuous_subtype_val).norm
end VariationClassification
end

section
namespace VariationClassification
open VariationDirections MeasureTheory Metric Set Filter
open scoped RealInnerProductSpace
variable {ι : Type*} [Fintype ι] [Nonempty ι]

abbrev rho (ι : Type*) [Fintype ι] (n : ℕ) := radialMix ι n 0
abbrev UnitBall (ι : Type*) [Fintype ι] := closedBall (0 : SliceBall ι) 1
abbrev PairBall (ι : Type*) [Fintype ι] := SliceBall ι×SliceBall ι
def pairRho (n : ℕ) (z : PairBall ι) := rho ι n z.1*rho ι n z.2

theorem pairRho_regular (n : ℕ) : Continuous (pairRho (ι:=ι) n) ∧ HasCompactSupport (pairRho (ι:=ι) n) := by
  have c := (mix_regular (ι:=ι) n 0).1
  refine ⟨(c.comp continuous_fst).mul (c.comp continuous_snd),?_⟩
  apply HasCompactSupport.intro ((isCompact_closedBall (0 : SliceBall ι) 1).prod (isCompact_closedBall (0 : SliceBall ι) 1))
  rintro ⟨x,y⟩ h
  rcases not_and_or.mp h with h|h
  · have b : 1≤‖x‖ := (lt_of_not_ge (by simpa [Metric.mem_closedBall] using h)).le
    simp [pairRho,rho,mix_vanish _ _ b]
  · have b : 1≤‖y‖ := (lt_of_not_ge (by simpa [Metric.mem_closedBall] using h)).le
    simp [pairRho,rho,mix_vanish _ _ b]

theorem pairRho_test (n : ℕ) (f : PairBall ι→ℝ) (cf : Continuous f) :
    Integrable (fun z => pairRho n z*f z) := by
  exact ((pairRho_regular n).1.mul cf).integrable_of_hasCompactSupport (pairRho_regular n).2.mul_right

theorem scalar_projected_energy (n : ℕ) (v : SliceBall ι) :
    (∫ z : PairBall ι,pairRho n z*|⟪v,z.1⟫-⟪v,z.2⟫|) =‖v‖*lineEnergy ι n := by
  let r := ‖v‖
  have fi := pairRho_test n (fun z : PairBall ι => |⟪v,z.1⟫-⟪v,z.2⟫|) (by fun_prop)
  rw [Measure.volume_eq_prod,integral_prod _ fi]
  have row (x : SliceBall ι) :
      (∫ y : SliceBall ι,pairRho n (x,y)*|⟪v,x⟫-⟪v,y⟫|)=rho ι n x*linePotential ι n r ⟪v,x⟫ := by
    simp only [pairRho,mul_assoc,integral_const_mul]
    rw [mix_push n 0 v (fun t => |⟪v,x⟫-t|) (by fun_prop)]
    rfl
  simp_rw [row]
  rw [mix_push n 0 v (linePotential ι n r) (potential_cont n r)]
  have scale (s : ℝ) : linePotential ι n r (r*s)=r*linePotential ι n 1 s := by
    unfold linePotential
    simp only [←mul_sub,abs_mul,abs_of_nonneg (show 0≤r from norm_nonneg v),one_mul]
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun t => by ring)
  change (∫ s,den ι n s*linePotential ι n r (r*s))=_
  simp_rw [scale]
  rw [lineEnergy,←integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun s => by dsimp [r];ring)

def transformedEnergy (c : Space ι) (T : Space ι→ₗ[ℝ]Space ι) (n : ℕ) :=
  ∫ z : PairBall ι,pairRho n z*dist (transform c T z.1) (transform c T z.2)

theorem average_energy (c : Space ι) (T : Space ι→ₗ[ℝ]Space ι) (e : Sphere ι) (n : ℕ) :
    projectionMean e.val*transformedEnergy c T n=lineEnergy ι n*(∫ u,affineWidth T u ∂area ι) := by
  let f (w : Sphere ι×PairBall ι) := pairRho n w.2*|⟪w.1.val,transform c T w.2.1-transform c T w.2.2⟫|
  have cf : Continuous f := ( (pairRho_regular n).1.comp continuous_snd).mul ((
    ((continuous_subtype_val.comp continuous_fst).inner (((transform_cont c T).comp (continuous_fst.comp continuous_snd)).sub
      ((transform_cont c T).comp (continuous_snd.comp continuous_snd))))).abs)
  have fin : Integrable f ((area ι).prod volume) := by
    apply cf.integrable_of_hasCompactSupport
    apply HasCompactSupport.intro (isCompact_univ.prod ((isCompact_closedBall (0 : SliceBall ι) 1).prod (isCompact_closedBall (0 : SliceBall ι) 1)))
    rintro ⟨u,x,y⟩ h
    have outside : ¬ (x∈UnitBall ι ∧ y∈UnitBall ι) := fun inside => h ⟨trivial,inside⟩
    rcases not_and_or.mp outside with b|b
    · have le : 1≤‖x‖ := (lt_of_not_ge (by simpa [Metric.mem_closedBall] using b)).le
      simp [f,pairRho,rho,mix_vanish _ _ le]
    · have le : 1≤‖y‖ := (lt_of_not_ge (by simpa [Metric.mem_closedBall] using b)).le
      simp [f,pairRho,rho,mix_vanish _ _ le]
  have eu (u : Sphere ι) : (∫ z : PairBall ι,f (u,z))=lineEnergy ι n*affineWidth T u := by
    simp only [f,liftDirection_inner]
    rw [scalar_projected_energy,liftDirection_norm,mul_comm]
  have ez (z : PairBall ι) : (∫ u,f (u,z) ∂area ι)=
      projectionMean e.val*(pairRho n z*dist (transform c T z.1) (transform c T z.2)) := by
    simp only [f,integral_const_mul]
    change pairRho n z*projectionMean (transform c T z.1-transform c T z.2)=_
    rw [projectionMean_eq e,dist_eq_norm]
    ring
  have h := (integral_prod_symm f fin).symm.trans (integral_prod f fin)
  simp_rw [ez,eu] at h
  simpa only [integral_const_mul,transformedEnergy] using h

theorem transformed_bound (c : Space ι) (T : Space ι→ₗ[ℝ]Space ι) (e : Sphere ι) (n : ℕ) :
    transformedEnergy c T n≤maxEnergy (ellipsoid c T)*(massMoment ι n)^2 := by
  classical
  let K := ellipsoid c T
  let p (x : SliceBall ι) : Space ι := if x∈UnitBall ι then transform c T x else c
  have cp : c∈K := by exact ⟨0,⟨0,by simp,by simp⟩,by simp⟩
  have inK (x : SliceBall ι) : p x∈K := by
    unfold p
    split_ifs with h
    · exact transform_mem c T x (by simpa [Metric.mem_closedBall] using h)
    · exact cp
  have pm : Measurable p := (transform_cont c T).measurable.piecewise measurableSet_closedBall measurable_const
  let data := ellipsoid_properties c T
  have b := integral_energy_bound (μ:=volume) data.1 data.2.1 e (p:=fun x => ⟨p x,inK x⟩) pm.subtype_mk
    (mix_regular n 0).1.measurable ((mix_regular n 0).1.integrable_of_hasCompactSupport (mix_regular n 0).2)
  rw [mix_mass] at b
  change _ ≤ maxEnergy K*(massMoment ι n)^2 at b
  apply le_trans (le_of_eq _) b
  unfold transformedEnergy
  rw [Measure.volume_eq_prod]
  apply integral_congr_ae
  apply Eventually.of_forall
  rintro ⟨x,y⟩
  by_cases hx : x∈UnitBall ι <;> by_cases hy : y∈UnitBall ι
  · change pairRho n (x,y)*dist (transform c T x) (transform c T y)=rho ι n x*rho ι n y*dist (p x) (p y)
    simp only [p,if_pos hx,if_pos hy,pairRho]
  · have h : 1≤‖y‖ := (lt_of_not_ge (by simpa [Metric.mem_closedBall] using hy)).le
    simp [pairRho,rho,mix_vanish n 0 h]
  all_goals
    have h : 1≤‖x‖ := (lt_of_not_ge (by simpa [Metric.mem_closedBall] using hx)).le
    simp [pairRho,rho,mix_vanish n 0 h]
end VariationClassification
end

section
namespace VariationClassification
open VariationDirections MeasureTheory Metric Set Filter
open scoped Topology
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Every affine image of the Euclidean ball attains the sharp signed
distance-energy bound. The linear map can be singular, including zero. -/
theorem ellipsoid_sharp (c : Space ι) (T : Space ι→ₗ[ℝ]Space ι) (e : Sphere ι) :
    maxEnergy (ellipsoid c T)=intrinsicOne (ellipsoid c T) e/2 := by
  let K := ellipsoid c T
  let M := maxEnergy K
  let W := intrinsicOne K e/2
  let q := projectionMean e.val
  let A := ∫ u,affineWidth T u ∂area ι
  have cp : 0<q := projectionMean_pos e
  have shape := ellipsoid_properties c T
  have eq : W=A/q := intrinsic_ellipsoid c T e
  have nn : 0≤W := eq ▸ div_nonneg (integral_nonneg fun u => norm_nonneg _) cp.le
  have upper := (euclidean_upper shape.1 shape.2.1 e).2
  apply le_antisymm upper
  have recur (n : ℕ) : W*massMoment ι (n+1)≤M*massMoment ι n := by
    have h := average_energy c T e n
    change q*transformedEnergy c T n=lineEnergy ι n*A at h
    have energy : transformedEnergy c T n=W*lineEnergy ι n := by
      apply mul_left_cancel₀ cp.ne'
      rw [h,eq]
      field_simp
    have b := transformed_bound c T e n
    rw [energy] at b
    have s := mul_le_mul_of_nonneg_left (line_energy_lower (ι:=ι) n) nn
    apply (mul_le_mul_iff_left₀ (massMoment_pos (ι:=ι) n)).mp
    change W*lineEnergy ι n≤M*(massMoment ι n)^2 at b
    nlinarith only [s,b]
  have positive : 0≤M := nonneg_of_mul_nonneg_left ((mul_nonneg nn (massMoment_pos (ι:=ι) 1).le).trans (recur 0)) (massMoment_pos 0)
  rcases eq_or_lt_of_le nn with z|pos
  · change W≤M
    simpa only [←z] using positive
  · have ratio : 1≤M/W := moment_ratio (ι:=ι) _ fun n => by
      have h := recur n
      change massMoment ι (n+1)≤M/W*massMoment ι n
      rw [div_mul_eq_mul_div,(le_div_iff₀ pos)]
      simpa [mul_comm] using h
    simpa using (le_div_iff₀ pos).mp ratio

/-- Full first-variation theorem for magnitude of the entire compact
Euclidean convex set, including its relative interior. -/
theorem classification {K : Set (Space ι)} (ck : IsCompact K) (nk : K.Nonempty)
    (vk : Convex ℝ K) (e : Sphere ι) :
    Tendsto (fun t : ℝ => (magnitude K t-1)/t) (𝓝[>] 0) (𝓝 (maxEnergy K)) ∧
    maxEnergy K ≤ intrinsicOne K e/2 ∧
    ((Tendsto (fun t : ℝ => (magnitude K t-1)/t) (𝓝[>] 0) (𝓝 (intrinsicOne K e/2))) ↔
      ∃ (c : Space ι) (T : Space ι→ₗ[ℝ]Space ι),K=ellipsoid c T) := by
  obtain ⟨der,upper⟩ := euclidean_upper ck nk e
  refine ⟨der,upper,fun d => sharp_implies_ellipsoid ck nk vk e (tendsto_nhds_unique der d),?_⟩
  rintro ⟨c,T,rfl⟩
  rwa [←ellipsoid_sharp]
end VariationClassification
end

section
namespace EquilateralMagnitude
open Real MeasureTheory Set intervalIntegral
open scoped Real
abbrev h := π/3
def proj (s : ℝ) (z : ℂ) := z.re*cos s+z.im*sin s

theorem proj_sub (s : ℝ) (x y : ℂ) : proj s (x-y)=proj s x-proj s y := by simp [proj];ring
theorem proj_polar (s : ℝ) (x : ℂ) : proj s x=‖x‖*cos (s-x.arg) := by
  rw [cos_sub,mul_add,←mul_assoc,←mul_assoc]
  unfold proj
  nlinarith only [congrArg (fun z : ℝ => z*cos s) (Complex.norm_mul_cos_arg x),congrArg (fun z : ℝ => z*sin s) (Complex.norm_mul_sin_arg x)]
theorem proj_shift (s : ℝ) (x : ℂ) : proj (s+π) x= -proj s x := by simp [proj];ring

theorem integral_abs_cos (t : ℝ) : (∫ s in t..t+π, |cos s|)=2 := by
  have period : Function.Periodic (fun s : ℝ => |cos s|) π := fun s => by simp
  rw [period.intervalIntegral_add_eq t (-(π/2)),show -(π/2)+π=π/2 by ring]
  have eq : (∫ s in -(π/2)..π/2, |cos s|)=∫ s in -(π/2)..π/2,cos s := by
    apply intervalIntegral.integral_congr
    intro s hs
    have m : s∈Icc (-(π/2)) (π/2) := by simpa [uIcc_of_le (by linarith [pi_pos] : -(π/2)≤π/2)] using hs
    exact abs_of_nonneg (cos_nonneg_of_mem_Icc (by simpa [neg_div] using m))
  norm_num [eq,integral_cos]

theorem absolute_average (z : ℂ) : (∫ s in (0:ℝ)..π, |proj s z|)=2*‖z‖ := by
  simp_rw [proj_polar,abs_mul,abs_of_nonneg (norm_nonneg _)]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_right (f:=fun s=>|cos s|)]
  have h := integral_abs_cos (0-z.arg)
  rw [show π-z.arg=0-z.arg+π by ring,h,mul_comm]

theorem three_projections (z : ℂ) :
    (∫ s in (0:ℝ)..h, abs (proj s z)+abs (proj (s+2*h) z)+abs (proj (s-2*h) z))=2*‖z‖ := by
  let f (s : ℝ) := abs (proj s z)
  have cf : Continuous f := by unfold f proj;fun_prop
  have same (s : ℝ) : f (s-2*h)=f (s+h) := by
    have eq : s+h=(s-2*h)+π := by dsimp [h];ring
    simp [f,eq,proj_shift]
  change (∫ s in (0:ℝ)..h,f s+f (s+2*h)+f (s-2*h))=_
  simp_rw [same]
  have ca (d : ℝ) : Continuous (fun s => f (s+d)) := cf.comp (continuous_id.add continuous_const)
  have cb : Continuous (fun s => f s+f (s+2*h)) := cf.add (ca _)
  rw [intervalIntegral.integral_add (cb.intervalIntegrable ..) ((ca h).intervalIntegrable ..),
    intervalIntegral.integral_add (cf.intervalIntegrable ..) ((ca _).intervalIntegrable ..),
    intervalIntegral.integral_comp_add_right,intervalIntegral.integral_comp_add_right]
  simp only [zero_add]
  have t1 := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (cf.intervalIntegrable 0 h) (cf.intervalIntegrable h (h+h))
  have t2 := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (cf.intervalIntegrable 0 (h+h)) (cf.intervalIntegrable (h+h) π)
  rw [show h+2*h=π by dsimp [h];ring,show 2*h=h+h by ring]
  linarith only [t1,t2,absolute_average z]

def hi (s : ℝ) := cos s
def lo (s : ℝ) := cos (s+2*h)
def mid (s : ℝ) := (hi s+lo s)/2
def width (s : ℝ) := hi s-lo s

theorem cos_two_h : cos (2*h)= -(1/2:ℝ) := by
  rw [show 2*h=π-π/3 by dsimp [h];ring,cos_pi_sub,cos_pi_div_three]
theorem sin_two_h : sin (2*h)=sqrt 3/2 := by
  rw [show 2*h=π-π/3 by dsimp [h];ring,sin_pi_sub,sin_pi_div_three]
theorem mid_eq (s : ℝ) : mid s=cos (s+h)/2 := by
  simp [mid,hi,lo,cos_add,cos_two_h,sin_two_h,h,cos_pi_div_three,sin_pi_div_three]
  ring

theorem vertex_order {s : ℝ} (hs : s∈Icc 0 h) :
    lo s≤cos (s-2*h) ∧ cos (s-2*h)≤hi s ∧ lo s<hi s := by
  have p := pi_pos
  have a : s≤2*h := by dsimp [h] at *;linarith [hs.2]
  have b : 0≤s := hs.1
  have c : s+2*h≤π := by dsimp [h] at *;linarith [hs.2]
  have l := cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr a) c (show 2*h-s≤s+2*h by linarith)
  have m := cos_le_cos_of_nonneg_of_le_pi b (by dsimp [h] at *;linarith : 2*h-s≤π) (show s≤2*h-s by linarith [hs.2])
  have r := strictAntiOn_cos (show s∈Icc 0 π from ⟨b,by dsimp [h] at *;linarith [hs.2]⟩) (show s+2*h∈Icc 0 π from ⟨by dsimp [h];linarith,c⟩) (show s<s+2*h by dsimp [h];linarith)
  rw [←cos_neg (s-2*h),neg_sub]
  exact ⟨l,m,r⟩

theorem width_le (s : ℝ) : width s≤sqrt 3 := by
  have e : width s=sqrt 3*sin (s+h) := by
    simp only [width,hi,lo,cos_add,cos_two_h,sin_two_h,sin_add,h,cos_pi_div_three,sin_pi_div_three]
    nlinarith only [congrArg (fun r : ℝ => r*cos s) (Real.sq_sqrt (by norm_num : (0:ℝ)≤3))]
  rw [e]
  exact mul_le_of_le_one_right (sqrt_nonneg _) (sin_le_one _)

theorem integrated_width : (∫ s in (0:ℝ)..h,width s)=sqrt 3 := by
  unfold width hi lo
  have c : Continuous (fun s : ℝ => cos (s+2*h)) := by fun_prop
  rw [intervalIntegral.integral_sub (continuous_cos.intervalIntegrable ..) (c.intervalIntegrable ..),
    intervalIntegral.integral_comp_add_right,integral_cos,integral_cos]
  rw [show h+2*h=π by dsimp [h];ring]
  simp [h,sin_pi_div_three,sin_two_h]

theorem integrated_mid : (∫ s in (0:ℝ)..h,(mid s)^2)=π/24-sqrt 3/16 := by
  simp_rw [mid_eq,div_pow]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_comp_add_right (f:=fun s => (cos s)^2),integral_cos_sq]
  simp only [zero_add,←two_mul,cos_two_h,sin_two_h,h,cos_pi_div_three,sin_pi_div_three]
  ring
end EquilateralMagnitude
end

section
namespace EquilateralMagnitude
open Real Set
open scoped Real

def ray (t : ℝ) : ℂ := ⟨cos t,sin t⟩
def vertices : Set ℂ := {ray 0,ray (2*h),ray (-2*h)}
def filled : Set ℂ := convexHull ℝ vertices

theorem ray_norm (t : ℝ) : ‖ray t‖=1 := by
  have h := Complex.sq_norm (ray t)
  simp only [Complex.normSq_apply,ray] at h
  change ‖ray t‖^2=cos t*cos t+sin t*sin t at h
  nlinarith [sin_sq_add_cos_sq t,norm_nonneg (ray t)]

theorem ray_dist (s t : ℝ) : (dist (ray s) (ray t))^2=2-2*cos (s-t) := by
  rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,cos_sub]
  simp only [Complex.sub_re,Complex.sub_im,ray]
  nlinarith only [sin_sq_add_cos_sq s,sin_sq_add_cos_sq t]

theorem cos_four (s : ℝ) : cos (s+4*h)=cos (s-2*h) ∧ cos (s-4*h)=cos (s+2*h) := by
  constructor
  · rw [show s+4*h=(s-2*h)+2*π by dsimp [h];ring,cos_add_two_pi]
  · rw [show s-4*h=(s+2*h)-2*π by dsimp [h];ring,cos_sub_two_pi]

theorem equilateral : dist (ray 0) (ray (2*h))=sqrt 3 ∧
    dist (ray (2*h)) (ray (-2*h))=sqrt 3 ∧ dist (ray (-2*h)) (ray 0)=sqrt 3 := by
  have cos4 : cos (4*h)=cos (2*h) := by simpa using (cos_four 0).1
  have a : (dist (ray 0) (ray (2*h)))^2=3 := by rw [ray_dist];norm_num [cos_two_h]
  have b : (dist (ray (2*h)) (ray (-2*h)))^2=3 := by
    rw [ray_dist,show 2*h-(-2*h)=4*h by ring,cos4,cos_two_h];norm_num
  have c : (dist (ray (-2*h)) (ray 0))^2=3 := by rw [ray_dist];norm_num [cos_two_h]
  exact ⟨(sq_eq_sq₀ dist_nonneg (sqrt_nonneg _) ).mp (a.trans (sq_sqrt (by norm_num)).symm),
    (sq_eq_sq₀ dist_nonneg (sqrt_nonneg _)).mp (b.trans (sq_sqrt (by norm_num)).symm),
    (sq_eq_sq₀ dist_nonneg (sqrt_nonneg _)).mp (c.trans (sq_sqrt (by norm_num)).symm)⟩

def projLin (t : ℝ) : ℂ→ₗ[ℝ]ℝ where
  toFun := proj t
  map_add' := by intro a b;simp [proj];ring
  map_smul' := by intro c a;simp [proj];ring

theorem proj_ray (s t : ℝ) : proj s (ray t)=cos (s-t) := by simp [proj,ray,cos_sub,mul_comm]

theorem projection_triple (s : ℝ) (z : ℂ) : proj s z+proj (s+2*h) z+proj (s-2*h) z=0 := by
  simp only [proj,cos_add,sin_add,cos_sub,sin_sub,cos_two_h]
  ring

theorem sector_range {s : ℝ} (hs : s∈Icc 0 h) {z : ℂ} (hz : z∈filled) :
    proj s z∈Icc (lo s) (hi s) ∧ proj (s+2*h) z∈Icc (lo s) (hi s) ∧ proj (s-2*h) z∈Icc (lo s) (hi s) := by
  have rows (t : ℝ) (h : ∀ v∈vertices,proj t v∈Icc (lo s) (hi s)) : proj t z∈Icc (lo s) (hi s) :=
    convexHull_min h ((convex_Icc (lo s) (hi s)).linear_preimage (projLin t)) hz
  obtain ⟨ab,bc,ac⟩ := vertex_order hs
  have one : cos s∈Icc (lo s) (hi s) := ⟨ac.le,le_rfl⟩
  have two : cos (s+2*h)∈Icc (lo s) (hi s) := ⟨le_rfl,ac.le⟩
  have three : cos (s-2*h)∈Icc (lo s) (hi s) := ⟨ab,bc⟩
  have fix (x y : ℝ) (e : x=y) (c : cos y∈Icc (lo s) (hi s)) : cos x∈Icc (lo s) (hi s) := e ▸ c
  have p : cos (s+4*h)∈Icc (lo s) (hi s) := (cos_four s).1 ▸ three
  have m : cos (s-4*h)∈Icc (lo s) (hi s) := (cos_four s).2 ▸ two
  constructor
  · apply rows
    rintro _ (rfl|rfl|rfl) <;> rw [proj_ray]
    exacts [fix _ _ (by ring) one,three,fix _ _ (by ring) two]
  constructor
  · apply rows
    rintro _ (rfl|rfl|rfl) <;> rw [proj_ray]
    exacts [fix _ _ (by ring) two,fix _ _ (by ring) one,fix _ _ (by ring) p]
  · apply rows
    rintro _ (rfl|rfl|rfl) <;> rw [proj_ray]
    exacts [fix _ _ (by ring) three,fix _ _ (by ring) m,fix _ _ (by ring) one]
end EquilateralMagnitude
end

section
namespace EquilateralMagnitude
open Real MeasureTheory Set intervalIntegral VariationClassification Finset Filter
open scoped Real Topology

variable {n : ℕ} (x : Fin n→ℂ) (w : Fin n→ℝ)
def projE (s : ℝ) := energy (fun i j => |proj s (x i)-proj s (x j)|) w
def moment (s : ℝ) := ∑ i,w i*proj s (x i)
def totalE (s : ℝ) := projE x w s+projE x w (s+2*h)+projE x w (s-2*h)

theorem cont_totalE : Continuous (totalE x w) := by unfold totalE projE energy proj;fun_prop

theorem integral_totalE :
    (∫ s in (0:ℝ)..h,totalE x w s)=2*energy (fun i j => dist (x i) (x j)) w := by
  let f (z : ℂ) (s : ℝ) := abs (proj s z)+abs (proj (s+2*h) z)+abs (proj (s-2*h) z)
  have eq (s : ℝ) : totalE x w s=∑ i,∑ j,w i*w j*f (x i-x j) s := by
    simp only [totalE,projE,energy,f,proj_sub,mul_add,Finset.sum_add_distrib]
  have ic (i j : Fin n) : IntervalIntegrable (fun s => w i*w j*f (x i-x j) s) volume 0 h :=
    (by unfold f proj;fun_prop : Continuous _).intervalIntegrable ..
  have icrow (i : Fin n) : IntervalIntegrable (fun s => ∑ j,w i*w j*f (x i-x j) s) volume 0 h :=
    (by unfold f proj;fun_prop : Continuous _).intervalIntegrable ..
  simp_rw [eq]
  rw [intervalIntegral.integral_finsetSum (fun i _ => icrow i)]
  unfold energy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_finsetSum (fun j _ => ic i j),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_const_mul]
  change w i*w j*(∫ s in (0:ℝ)..h,abs (proj s (x i-x j))+abs (proj (s+2*h) (x i-x j))+abs (proj (s-2*h) (x i-x j)))=_
  rw [three_projections]
  change _=2*(w i*w j*dist (x i) (x j))
  rw [dist_eq_norm]
  ring

theorem totalE_bound (hx : ∀ i,x i∈filled) {s : ℝ} (hs : s∈Icc 0 h) :
    sqrt 3*totalE x w s≤(sqrt 3*3/2*width s-6*(mid s)^2)*(∑ i,w i)^2 := by
  let M := ∑ i,w i
  let m := (lo s+hi s)/2
  have md : mid s=m := by unfold mid m;ring
  have strict := (vertex_order hs).2.2
  have localBound (t : ℝ) (input : ∀ i,proj t (x i)∈Icc (lo s) (hi s)) :
      2*(moment x w t-M*m)^2 ≤ sqrt 3*(width s/2*M^2-projE x w t) := by
    have h := first_moment_deficit strict w (fun i => proj t (x i)) input
    change 2*(moment x w t-M*m)^2≤width s*(width s/2*M^2-projE x w t) at h
    have nn : 0≤width s/2*M^2-projE x w t :=
      nonneg_of_mul_nonneg_right ((by positivity : 0≤2*(moment x w t-M*m)^2).trans h) (sub_pos.mpr strict)
    exact h.trans (mul_le_mul_of_nonneg_right (width_le s) nn)
  have a := localBound s (fun i => (sector_range hs (hx i)).1)
  have b := localBound (s+2*h) (fun i => (sector_range hs (hx i)).2.1)
  have c := localBound (s-2*h) (fun i => (sector_range hs (hx i)).2.2)
  have sum : moment x w s+moment x w (s+2*h)+moment x w (s-2*h)=0 := by
    unfold moment
    simp_rw [←Finset.sum_add_distrib,←mul_add,projection_triple,mul_zero,Finset.sum_const_zero]
  have e := congrArg (fun r : ℝ => 4*(M*m)*r) sum
  change sqrt 3*(_+_+_)≤_*M^2
  rw [md]
  nlinarith only [a,b,c,e,sq_nonneg (moment x w s),sq_nonneg (moment x w (s+2*h)),sq_nonneg (moment x w (s-2*h))]

def explicitGap := π/(8*sqrt 3)-3/16
theorem explicitGap_pos : 0<explicitGap := by
  have root : 0<sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have small : sqrt 3<2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤3)]
  unfold explicitGap
  rw [sub_pos,lt_div_iff₀ (by positivity)]
  linarith [pi_gt_three]

theorem quantitative_bound : energyBound filled (3*sqrt 3/4-explicitGap) := by
  intro n x w hx
  let M := (∑ i,w i)^2
  have cw : Continuous width := by unfold width hi lo;fun_prop
  have cm : Continuous (fun s => (mid s)^2) := by unfold mid hi lo;fun_prop
  have A : Continuous (fun s => sqrt 3*3/2*width s) := continuous_const.mul cw
  have B : Continuous (fun s => 6*(mid s)^2) := continuous_const.mul cm
  have cf : Continuous (fun s => sqrt 3*totalE x w s) := continuous_const.mul (cont_totalE x w)
  have cg : Continuous (fun s => (sqrt 3*3/2*width s-6*(mid s)^2)*M) := (A.sub B).mul continuous_const
  have b := intervalIntegral.integral_mono_on (μ:=volume) (a:=0) (b:=h) (show (0:ℝ)≤h by dsimp [h];linarith [pi_pos])
    (cf.intervalIntegrable ..) (cg.intervalIntegrable ..) (fun s hs => totalE_bound x w hx hs)
  rw [intervalIntegral.integral_const_mul,integral_totalE,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub (A.intervalIntegrable ..) (B.intervalIntegrable ..),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,integrated_width,integrated_mid] at b
  have root : 0<sqrt 3 := sqrt_pos.mpr (by norm_num)
  apply (mul_le_mul_iff_left₀ (show 0<2*sqrt 3 by positivity)).mp
  change _≤_*M*(2*sqrt 3)
  have e : (3*sqrt 3/4-explicitGap)*M*(2*sqrt 3)=
      (sqrt 3*3/2*sqrt 3-6*(π/24-sqrt 3/16))*M := by
    unfold explicitGap
    field_simp
    ring
  rw [e]
  convert b using 1 <;> ring

/-- For the entire filled planar equilateral triangle of circumradius one
the magnitude derivative is below one quarter of its perimeter by at least
π/(8√3) − 3/16. -/
theorem triangle_numeric :
    Tendsto (fun t : ℝ => (magnitude filled t-1)/t) (𝓝[>] 0) (𝓝 (maxEnergy filled)) ∧
    maxEnergy filled≤(dist (ray 0) (ray (2*h))+dist (ray (2*h)) (ray (-2*h))+dist (ray (-2*h)) (ray 0))/4-explicitGap ∧
    0<explicitGap := by
  have nk : filled.Nonempty := ⟨ray 0,subset_convexHull ℝ vertices (by simp [vertices])⟩
  refine ⟨derivative_eq_energy nk quantitative_bound,?_,explicitGap_pos⟩
  rw [equilateral.1,equilateral.2.1,equilateral.2.2,show sqrt 3+sqrt 3+sqrt 3=3*sqrt 3 by ring]
  apply csSup_le (s:=energies filled) ⟨0,zero_mem_energies nk⟩
  rintro _ ⟨n,x,w,hx,hm,rfl⟩
  simpa [hm] using quantitative_bound n x w hx
end EquilateralMagnitude
end
