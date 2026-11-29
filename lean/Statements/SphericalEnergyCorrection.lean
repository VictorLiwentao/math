module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

section

open MeasureTheory Set Metric
open scoped Pointwise RealInnerProductSpace ENNReal

namespace SphericalEntropy

abbrev Ambient (s : ℕ) := EuclideanSpace ℝ (Fin (s+1))
abbrev Sphere (s : ℕ) := sphere (0 : Ambient s) 1

noncomputable def surface (s : ℕ) : Measure (Sphere s) :=
  ((volume : Measure (Ambient s)).toSphere univ)⁻¹ • volume.toSphere

instance surface_probability (s : ℕ) : IsProbabilityMeasure (surface s) := by
  constructor
  let μ := (volume : Measure (Ambient s)).toSphere
  have hμ : μ univ ≠ 0 := fun h => (Measure.toSphere_ne_zero _) (Measure.measure_univ_eq_zero.mp h)
  exact (Measure.smul_apply _ _ _).trans (ENNReal.inv_mul_cancel hμ (measure_ne_top _ _))

theorem sphere_norm {s} (x : Sphere s) : ‖x.val‖=1 := mem_sphere_zero_iff_norm.mp x.property

noncomputable def rotation {s} (R : Ambient s ≃ₗᵢ[ℝ] Ambient s) (x : Sphere s) : Sphere s :=
  ⟨R x.val,mem_sphere_zero_iff_norm.mpr ((R.norm_map _).trans (sphere_norm x))⟩

theorem rotation_continuous {s} (R : Ambient s ≃ₗᵢ[ℝ] Ambient s) : Continuous (rotation R) :=
  (R.continuous.comp continuous_subtype_val).subtype_mk _

theorem rotation_surface {s} (R : Ambient s ≃ₗᵢ[ℝ] Ambient s) :
    MeasurePreserving (rotation R) (surface s) (surface s) := by
  have hm := (rotation_continuous R).measurable
  refine ⟨hm,?_⟩
  ext U hU
  rw [Measure.map_apply hm hU,surface,Measure.smul_apply,Measure.smul_apply,
    Measure.toSphere_apply' _ (hm hU),Measure.toSphere_apply' _ hU]
  congr 2
  let cone (T : Set (Sphere s)) := Ioo (0:ℝ) 1 • (Subtype.val '' T)
  have heq : cone ((rotation R) ⁻¹' U) = R ⁻¹' cone U := by
    ext x
    constructor
    · rintro ⟨r,hr,_,⟨u,hu,rfl⟩,rfl⟩
      exact ⟨r,hr,_,⟨rotation R u,hu,rfl⟩,(R.map_smul r u.val).symm⟩
    · rintro ⟨r,hr,_,⟨u,hu,rfl⟩,he⟩
      refine ⟨r,hr,_,⟨rotation R.symm u,?_,rfl⟩,?_⟩
      · simpa [rotation] using hu
      · apply R.injective
        simpa [rotation] using he
  change volume (cone ((rotation R) ⁻¹' U)) = volume (cone U)
  rw [heq]
  exact R.measurePreserving.measure_preimage_emb R.toHomeomorph.measurableEmbedding _

noncomputable def kernel {s} (α : ℝ) (x y : Sphere s) : ℝ := Real.exp (α * ⟪x.val,y.val⟫)

theorem kernel_continuous {s} (α : ℝ) (x : Sphere s) : Continuous (kernel α x) := by
  unfold kernel
  fun_prop

noncomputable def partition {s} (α : ℝ) (x : Sphere s) : ℝ :=
  ∫ y, kernel α x y ∂(surface s)

theorem partition_invariant {s} (α : ℝ) (x z : Sphere s) : partition α x = partition α z := by
  let R : Ambient s ≃ₗᵢ[ℝ] Ambient s := (ℝ ∙ (x.val-z.val))ᗮ.reflection
  have hx : R x.val=z.val := Submodule.reflection_sub ((sphere_norm x).trans (sphere_norm z).symm)
  have hker (y : Sphere s) : kernel α z (rotation R y) = kernel α x y := by
    simp [kernel,rotation,←hx,R.inner_map_map]
  unfold partition
  calc (∫ y, kernel α x y ∂(surface s)) = ∫ y, kernel α z (rotation R y) ∂(surface s) := by simp_rw [hker]
       _ = _ := by
         have hm := rotation_surface R
         rw [← integral_map hm.measurable.aemeasurable (kernel_continuous α z).aestronglyMeasurable,hm.map_eq]

theorem inner_bound {s} (x y : Sphere s) : |⟪x.val,y.val⟫| ≤ 1 := by
  simpa [sphere_norm] using abs_real_inner_le_norm x.val y.val

theorem partition_pos {s} (α : ℝ) (x : Sphere s) : 0<partition α x := by
  unfold partition
  have hi : Integrable (kernel α x) (surface s) := (kernel_continuous α x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply (integral_pos_iff_support_of_nonneg (fun y => (Real.exp_pos _).le) hi).mpr
  have hs : Function.support (kernel α x) = univ := Set.eq_univ_iff_forall.mpr fun _ => (Real.exp_pos _).ne'
  change 0 < (surface s) (Function.support (kernel α x))
  simp [hs]

end SphericalEntropy

end

section

open Finset MeasureTheory
open scoped RealInnerProductSpace

namespace SphericalEntropy

noncomputable def mean {N : ℕ} (v : Fin (N+1) → ℝ) := (N+1:ℝ)⁻¹ * ∑ i, v i

@[simp] theorem mean_const (N : ℕ) (a : ℝ) : mean (fun _ : Fin (N+1) => a) = a := by
  simp [mean,←mul_assoc,inv_mul_cancel₀ (show (N+1:ℝ)≠0 by positivity)]

noncomputable def averageKernel {s N} (α : ℝ) (X : Fin (N+1) → Sphere s) (x : Sphere s) : ℝ :=
  mean (fun i => kernel α x (X i)) / partition α x

noncomputable def energyGap {s N} (α : ℝ) (X : Fin (N+1) → Sphere s) : ℝ :=
  mean (fun i => averageKernel α X (X i)) - 1

end SphericalEntropy

end

section

open MeasureTheory Finset
open scoped RealInnerProductSpace

namespace SphericalEntropy

abbrev Observable (s : ℕ) := C(Sphere s,ℝ)
abbrev Test (s : ℕ) := Observable s →L[ℝ] ℝ
abbrev PairObservable (s : ℕ) := C(Sphere s × Sphere s,ℝ)

theorem observable_integrable {s} (f : Observable s) : Integrable f (surface s) :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

noncomputable def surfaceTest (s : ℕ) : Test s :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ y, f y ∂surface s
      map_add' := fun f g => integral_add (observable_integrable f) (observable_integrable g)
      map_smul' := fun r f => integral_const_mul r f }
    1 (fun f => by
      have h := norm_integral_le_of_norm_le_const (μ:=surface s) (Filter.Eventually.of_forall f.norm_coe_le_norm)
      simpa using h)

noncomputable def empirical {s N} (X : Fin (N+1) → Sphere s) : Test s :=
  (N+1:ℝ)⁻¹ • ∑ i, ContinuousMap.evalCLM ℝ (X i)

theorem empirical_apply {s N} (X : Fin (N+1) → Sphere s) (f : Observable s) : empirical X f = mean (fun i => f (X i)) := by
  simp [empirical,ContinuousMap.evalCLM,mean]

noncomputable def discrepancy {s N} (X : Fin (N+1) → Sphere s) : Test s := empirical X - surfaceTest s

noncomputable def slice {s} (G : Test s) (K : PairObservable s) : Observable s :=
  ⟨fun x => G (K.curry x), G.continuous.comp K.curry.continuous⟩

noncomputable def pairTest {s} (F G : Test s) : PairObservable s →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun K => F (slice G K)
      map_add' := fun K M => by
        rw [← F.map_add]; congr 1; ext x
        exact G.map_add (K.curry x) (M.curry x)
      map_smul' := fun r K => by
        rw [← F.map_smul]; congr 1; ext x
        exact G.map_smul r (K.curry x) }
    (‖F‖*‖G‖) (fun K => by
      apply (F.le_opNorm _).trans
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro x
      apply (G.le_opNorm _).trans
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (ContinuousMap.norm_le _ (norm_nonneg K)).mpr fun y => K.norm_coe_le_norm (x,y))

noncomputable def tensor {s} (f g : Observable s) : PairObservable s :=
  ⟨fun z => f z.1 * g z.2,by fun_prop⟩

theorem pair_tensor {s} (F G : Test s) (f g : Observable s) :
    pairTest F G (tensor f g) = F f * G g := by
  change F (slice G (tensor f g)) = _
  have h : slice G (tensor f g) = (G g) • f := by
    ext x
    change G ((tensor f g).curry x) = G g * f x
    have hslice : (tensor f g).curry x = f x • g := by ext; rfl
    rw [hslice,G.map_smul,smul_eq_mul,mul_comm]
  rw [h,F.map_smul,smul_eq_mul,mul_comm]

noncomputable def coordinate {s} (i : Fin (s+1)) : Observable s :=
  ⟨fun x => x.val i,by fun_prop⟩

noncomputable def feature {s j} (u : Fin j → Fin (s+1)) : Observable s := ∏ k, coordinate (u k)

noncomputable def dotMap (s : ℕ) : PairObservable s :=
  ⟨fun z => ⟪z.1.val,z.2.val⟫,by fun_prop⟩

theorem dotMap_pow (s j : ℕ) : dotMap s ^ j =
    ∑ u : Fin j → Fin (s+1), tensor (feature u) (feature u) := by
  ext ⟨x,y⟩
  simp only [ContinuousMap.pow_apply,ContinuousMap.sum_apply,dotMap,ContinuousMap.coe_mk,tensor,
    feature,ContinuousMap.prod_apply,coordinate,PiLp.inner_apply,RCLike.inner_apply]
  simp [Finset.sum_pow',Finset.prod_mul_distrib,mul_comm]

noncomputable def kernelMap {s} (α : ℝ) : PairObservable s :=
  ⟨fun z => kernel α z.1 z.2,by unfold kernel; fun_prop⟩

theorem kernel_series {s} (α : ℝ) :
    HasSum (fun j : ℕ => (α^j/(j.factorial:ℝ)) • dotMap s ^ j) (kernelMap α) := by
  have he := NormedSpace.expSeries_hasSum_exp (𝕂:=ℝ) (α • dotMap s)
  have hh : NormedSpace.exp (α • dotMap s) = kernelMap α := by
    ext z
    let ev := ContinuousMap.evalAlgHom ℝ ℝ z
    change ev (NormedSpace.exp (α • dotMap s)) = _
    rw [NormedSpace.map_exp ev (continuous_eval_const _) _,←Real.exp_eq_exp_ℝ]
    rfl
  rw [←hh]
  convert he using 1
  funext j
  simp [smul_pow,smul_smul,div_eq_inv_mul,NormedSpace.expSeries_apply_eq]

/-- Each tensor moment contributes a nonnegative square to the exponential kernel. -/
theorem energy_series {s} (F : Test s) (α : ℝ) :
    HasSum (fun j : ℕ => α^j/(j.factorial:ℝ) * ∑ u : Fin j → Fin (s+1), (F (feature u))^2)
      (pairTest F F (kernelMap α)) := by
  convert (pairTest F F).hasSum (kernel_series (s:=s) α) using 1
  funext j
  simp [dotMap_pow,map_sum,pair_tensor,sq]

theorem feature_energy {s j} {α : ℝ} (ha : 0≤α) (F : Test s) (u : Fin j → Fin (s+1)) :
    α^j/(j.factorial:ℝ)*(F (feature u))^2 ≤ pairTest F F (kernelMap α) := by
  have h := energy_series F α
  apply (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f:=fun v => (F (feature v))^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ u)) (by positivity : 0≤α^j/(j.factorial:ℝ))).trans
  simpa [h.tsum_eq] using h.summable.le_tsum j (fun _ _ => by positivity)

end SphericalEntropy

end

section

open MeasureTheory Metric Set

namespace SphericalEntropy

theorem cap_mass {s} (x : Sphere s) {r : ℝ} (hr : 0<r) (hr' : r≤2) :
    (r/4)^(s+1) ≤ (surface s).real (ball x r) := by
  let d := s+1
  let V : Measure (Ambient s) := volume
  have hd : Module.finrank ℝ (Ambient s)=d := finrank_euclideanSpace_fin
  have hv : 0<V.real (ball 0 1) := ENNReal.toReal_pos (Metric.measure_ball_pos V _ zero_lt_one).ne' measure_ball_lt_top.ne
  have hm := V.toSphereBallBound_mul_measureReal_unitBall_le_toSphere_ball hr x
  rw [hd] at hm
  have hf : (Measure.toSphereBallBound d r:ℝ)= (d:ℝ)*(r/4)^d := by
    unfold Measure.toSphereBallBound
    rw [ite_eq_left ⟨Nat.succ_ne_zero _,hr⟩]
    simp [min_eq_left (show Real.toNNReal r≤2 by exact_mod_cast (Real.toNNReal_le_iff_le_coe.mpr hr')),
      Real.coe_toNNReal _ hr.le]
  rw [hf] at hm
  change _ ≤ ((V.toSphere univ)⁻¹ • V.toSphere).real _
  rw [measureReal_ennreal_smul_apply,ENNReal.toReal_inv]
  change _ ≤ (V.toSphere.real univ)⁻¹ * _
  rw [V.toSphere_real_apply_univ,hd,inv_mul_eq_div,le_div_iff₀ (mul_pos (by dsimp [d]; positivity) hv)]
  linarith

/-- A Lipschitz lower bound on a spherical cap yields an L² lower bound
against normalized surface measure. -/
theorem integral_square_cap {s} (f : C(Sphere s,ℝ)) (x : Sphere s) {r a : ℝ}
    (hr : 0<r) (hr' : r≤2) (ha : 0≤a) (hf : ∀ y ∈ ball x r, a≤|f y|) :
    (r/4)^(s+1)*a^2 ≤ ∫ y, (f y)^2 ∂surface s := by
  apply (mul_le_mul_of_nonneg_right (cap_mass x hr hr') (sq_nonneg _)).trans
  rw [←smul_eq_mul,←integral_indicator_const _ measurableSet_ball]
  apply integral_mono ((integrable_const _).indicator measurableSet_ball)
    ((f.continuous.pow _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  intro y
  by_cases hy : y∈ball x r
  · rw [indicator_of_mem hy]
    exact (pow_le_pow_left₀ ha (hf y hy) _).trans_eq (sq_abs _)
  · simpa [hy] using sq_nonneg (f y)

end SphericalEntropy

end

section

open Finset MeasureTheory
open scoped RealInnerProductSpace

namespace SphericalEntropy

theorem kernel_symm {s} (α : ℝ) (x y : Sphere s) : kernel α x y = kernel α y x := by
  simp only [kernel,real_inner_comm x.val y.val]

theorem surface_apply {s} (f : Observable s) : surfaceTest s f = ∫ y, f y ∂surface s := rfl

theorem uniform_pair {s N} (α : ℝ) (X : Fin (N+1) → Sphere s) (x : Sphere s) :
    surfaceTest s (slice (empirical X) (kernelMap α)) = partition α x := by
  rw [surface_apply]
  change (∫ z : Sphere s, empirical X ((kernelMap α).curry z) ∂surface s) = _
  simp_rw [empirical_apply]
  change (∫ z, mean (fun i => kernel α z (X i)) ∂surface s) = _
  simp_rw [show ∀ z i, kernel α z (X i) = kernel α (X i) z from fun z i => kernel_symm ..]
  unfold mean
  rw [integral_const_mul,integral_finsetSum]
  · have h (i) : (∫ z, kernel α (X i) z ∂surface s) = partition α x := partition_invariant .. 
    simp_rw [h]
    exact mean_const _ _
  · exact fun i _ => (kernel_continuous α (X i)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The squared norm of the unnormalized kernel discrepancy equals its
partition function times the normalized empirical pair-energy gap. -/
theorem kernel_energy {s N} (α : ℝ) (X : Fin (N+1) → Sphere s) (x : Sphere s) :
    pairTest (discrepancy X) (discrepancy X) (kernelMap α) = partition α x*energyGap α X := by
  let a := partition α x
  have hs : slice (discrepancy X) (kernelMap α) = slice (empirical X) (kernelMap α) - ContinuousMap.const _ a := by
    ext z
    change empirical X ((kernelMap α).curry z)-partition α z = _-a
    rw [partition_invariant α z x]
    rfl
  have h₁ : empirical X (ContinuousMap.const _ a) = a := by rw [empirical_apply]; exact mean_const _ _
  have h₂ : surfaceTest s (ContinuousMap.const _ a) = a := by simp [surface_apply]
  change (empirical X - surfaceTest s) (slice (discrepancy X) (kernelMap α)) = _
  rw [hs,sub_apply,(empirical X).map_sub,(surfaceTest s).map_sub,h₁,h₂,uniform_pair α X x]
  have e (z) : empirical X ((kernelMap α).curry z) = a * averageKernel α X z := by
    rw [empirical_apply]
    change mean (fun i => kernel α z (X i)) = a*(mean (fun i => kernel α z (X i)) / partition α z)
    rw [partition_invariant α z x]; dsimp [a]; field_simp [(partition_pos α x).ne']
  rw [empirical_apply]
  change (mean (fun i => empirical X ((kernelMap α).curry (X i))) - a) - (a-a) = a * (mean (fun i => averageKernel α X (X i)) - 1)
  simp_rw [e]
  simp [mean,←Finset.mul_sum]; ring

theorem energy_nonneg {s N} (X : Fin (N+1) → Sphere s) {α : ℝ} (ha : 0≤α) : 0 ≤ energyGap α X := by
  have h := energy_series (discrepancy X) α
  have hq : 0≤pairTest (discrepancy X) (discrepancy X) (kernelMap α) := h.tsum_eq ▸ tsum_nonneg (fun i => by positivity)
  rw [kernel_energy α X (X 0)] at hq
  exact nonneg_of_mul_nonneg_right hq (partition_pos _ _)

end SphericalEntropy

end

section

open Finset

namespace SphericalEntropy

abbrev GridIndex (s t : ℕ) := Fin s → Fin (t+1)
def base (s t : ℕ) : ℝ := 2 * ((s:ℝ)+1) * ((t:ℝ)+1)
noncomputable def gridCoord (s : ℕ) {t : ℕ} (j : Fin (t+1)) : ℝ := j.val/base s t

theorem base_one (s t : ℕ) : 1≤base s t := by
  unfold base
  nlinarith [Nat.cast_nonneg (α:=ℝ) s,Nat.cast_nonneg (α:=ℝ) t,mul_nonneg (Nat.cast_nonneg (α:=ℝ) s) (Nat.cast_nonneg (α:=ℝ) t)]

theorem gridCoord_nonneg {s t} (j : Fin (t+1)) : 0≤gridCoord s j := div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (base_one ..))

theorem gridCoord_small {s t} (j : Fin (t+1)) : gridCoord s j ≤ 1/((s:ℝ)+1) := by
  unfold gridCoord base
  have hj : (j.val:ℝ)≤t := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hj (by positivity : (0:ℝ)≤(s:ℝ)+1),Nat.cast_nonneg (α:=ℝ) t,
    Nat.cast_nonneg (α:=ℝ) s,mul_nonneg (Nat.cast_nonneg (α:=ℝ) s) (Nat.cast_nonneg (α:=ℝ) t)]

theorem gridCoord_le_one {s t} (j : Fin (t+1)) : gridCoord s j≤1 := (gridCoord_small j).trans ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) s]))

theorem gridCoord_sep {s t} {i j : Fin (t+1)} (h : i≠j) : (base s t)⁻¹ ≤ |gridCoord s i-gridCoord s j| := by
  have hh : 1≤|(i.val:ℝ)-(j.val:ℝ)| := by
    rcases lt_or_gt_of_ne h with hl|hl
    · have hz : (i.val:ℝ)+1≤j.val := by exact_mod_cast (show i.val+1≤j.val from hl)
      rw [abs_of_nonpos (by linarith)]; linarith
    · have hz : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val from hl)
      rw [abs_of_nonneg (by linarith)]; linarith
  have hb := (zero_lt_one.trans_le (base_one s t))
  unfold gridCoord
  rw [←sub_div,abs_div,abs_of_pos hb,←one_div]
  exact div_le_div_of_nonneg_right hh hb.le

theorem grid_norm_sq {s t} (p : GridIndex s t) : ∑ i, (gridCoord s (p i))^2 ≤ 1 := by
  have h : ∀ i, (gridCoord s (p i))^2≤1/((s:ℝ)+1) := fun i =>
    (show (gridCoord s (p i))^2≤gridCoord s (p i) by
      rw [sq]
      exact mul_le_of_le_one_right (gridCoord_nonneg _) (gridCoord_le_one _)).trans (gridCoord_small _)
  apply (Finset.sum_le_sum fun i _ => h i).trans
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [←mul_div_assoc,mul_one,div_le_one (by positivity)]
  linarith

noncomputable def gridPoint {s t} (p : GridIndex s t) : Sphere s := by
  let r := Real.sqrt (1-∑ i, (gridCoord s (p i))^2)
  let v : Ambient s := WithLp.toLp 2 (Fin.lastCases r fun i => gridCoord s (p i))
  refine ⟨v,mem_sphere_zero_iff_norm.mpr ?_⟩
  have hn := EuclideanSpace.norm_sq_eq v
  rw [Fin.sum_univ_castSucc] at hn
  have he : ‖v‖^2=1 := by
    simp [v,Real.norm_eq_abs,sq_abs,r,Real.sq_sqrt (sub_nonneg.mpr (grid_norm_sq p))] at hn
    change ‖v‖=1 ∨ ‖v‖ = -1 at hn
    rcases hn with h|h <;> rw [h] <;> norm_num
  nlinarith [norm_nonneg v]

@[simp] theorem gridPoint_coord {s t} (p : GridIndex s t) (i : Fin s) : (gridPoint p).val i.castSucc=gridCoord s (p i) := by
  simp [gridPoint]

end SphericalEntropy

end

section

open Finset

namespace SphericalEntropy

abbrev Word (s : ℕ) := List (Fin (s+1))
abbrev Terms (s : ℕ) := List (ℝ × Word s)

noncomputable def wordEval {s} (w : Word s) : Observable s := (w.map coordinate).prod

theorem wordFeature {s} (w : Word s) : wordEval w = feature w.get := by
  change _ = ∏ j, coordinate (w.get j)
  unfold wordEval
  rw [← Fin.prod_ofFn,←List.ofFn_getElem_eq_map]
  rfl

theorem coord_le {s} (i : Fin (s+1)) (x : Sphere s) : |coordinate i x|≤1 := by
  simpa [coordinate,Real.norm_eq_abs,sphere_norm] using PiLp.norm_apply_le (p:=2) x.val i

theorem coord_lip {s} (i : Fin (s+1)) (x y : Sphere s) : |coordinate i x-coordinate i y|≤dist x y := by
  change _ ≤ dist x.val y.val
  simpa [coordinate,Real.dist_eq] using PiLp.dist_apply_le (p:=2) x.val y.val i

theorem word_bound {s} (w : Word s) (x : Sphere s) : |wordEval w x|≤1 := by
  induction w with
  | nil => simp [wordEval]
  | cons i w ih =>
    change |coordinate i x * wordEval w x|≤1
    rw [abs_mul]
    exact (mul_le_mul (coord_le i x) ih (abs_nonneg _) zero_le_one).trans_eq (mul_one _)

theorem word_lip {s} (w : Word s) (x y : Sphere s) :
    |wordEval w x-wordEval w y| ≤ w.length*dist x y := by
  induction w with
  | nil => simp [wordEval]
  | cons i w ih =>
    change |coordinate i x*wordEval w x-coordinate i y*wordEval w y|≤_
    have he : coordinate i x*wordEval w x-coordinate i y*wordEval w y =
        coordinate i x*(wordEval w x-wordEval w y)+(coordinate i x-coordinate i y)*wordEval w y := by ring
    rw [he]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    have h₁ := mul_le_mul (coord_le i x) ih (abs_nonneg _) zero_le_one
    have h₂ := mul_le_mul (coord_lip i x y) (word_bound w y) (abs_nonneg _) (dist_nonneg (x:=x) (y:=y))
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith

namespace Terms

noncomputable def eval {s} (p : Terms s) : Observable s := (p.map fun u => u.1 • wordEval u.2).sum
noncomputable def mass {s} (p : Terms s) : ℝ := (p.map fun u => |u.1|).sum
def degreeLE {s} (p : Terms s) (k : ℕ) : Prop := ∀ u ∈ p, u.2.length≤k

theorem mass_nonneg {s} (p : Terms s) : 0≤mass p := by
  induction p with
  | nil => simp [mass]
  | cons u p ih => exact add_nonneg (abs_nonneg _) ih

theorem test_bound {s k} (p : Terms s) (hd : degreeLE p k) (F : Test s) {B : ℝ}
    (hb : ∀ w : Word s, w.length≤k → |F (wordEval w)|≤B) : |F (eval p)| ≤ mass p*B := by
  induction p with
  | nil => simp [eval,mass]
  | cons u p ih =>
    change |F (u.1 • wordEval u.2 + eval p)| ≤ (|u.1|+mass p)*B
    rw [F.map_add,F.map_smul,smul_eq_mul,add_mul]
    exact (abs_add_le ..).trans (add_le_add (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb _ (hd _ (by simp))) (abs_nonneg _))
      (ih (fun v hv => hd _ (by simp [hv]))))

theorem lip {s k} (p : Terms s) (hd : degreeLE p k) (x y : Sphere s) :
    |eval p x-eval p y|≤mass p*(k:ℝ)*dist x y := by
  induction p with
  | nil => simp [eval,mass]
  | cons u p ih =>
    change |u.1*wordEval u.2 x+eval p x-(u.1*wordEval u.2 y+eval p y)|≤(|u.1|+mass p)*k*dist x y
    rw [show u.1*wordEval u.2 x+eval p x-(u.1*wordEval u.2 y+eval p y) =
        u.1*(wordEval u.2 x-wordEval u.2 y)+(eval p x-eval p y) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,add_mul,add_mul,mul_assoc]
    apply add_le_add _ (ih fun v hv => hd _ (by simp [hv]))
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (word_lip _ x y).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hd u (by simp)) dist_nonneg)

noncomputable def mul {s} (p q : Terms s) : Terms s :=
  p.flatMap fun u => q.map fun v => (u.1*v.1,u.2++v.2)

theorem eval_append {s} (p q : Terms s) : eval (p++q) = eval p + eval q := by simp [eval]
theorem mass_append {s} (p q : Terms s) : mass (p++q) = mass p + mass q := by simp [mass]

theorem eval_mul {s} (p q : Terms s) : eval (mul p q) = eval p * eval q := by
  induction p with
  | nil => simp [eval,mul]
  | cons u p ih =>
    change eval (_ ++ mul p q) = (u.1 • wordEval u.2 + eval p)*eval q
    rw [eval_append,ih,add_mul]; congr 1
    clear ih
    induction q with
    | nil => simp [eval]
    | cons v q ih' =>
      change (u.1*v.1) • wordEval (u.2++v.2) + _ = _ * (v.1 • wordEval v.2 + eval q)
      rw [mul_add,←ih']; congr 1; ext x
      change (u.1*v.1)*wordEval (u.2++v.2) x=(u.1*wordEval u.2 x)*(v.1*wordEval v.2 x)
      have hw : wordEval (u.2++v.2)=wordEval u.2 * wordEval v.2 := by simp [wordEval]
      rw [hw,ContinuousMap.mul_apply]; ring

theorem mass_mul {s} (p q : Terms s) : mass (mul p q) = mass p * mass q := by
  induction p with
  | nil => simp [mass,mul]
  | cons u p ih =>
    change mass (_ ++ mul p q) = (|u.1|+mass p)*mass q
    rw [mass_append,ih,add_mul]; congr 1
    clear ih
    induction q with
    | nil => simp [mass]
    | cons v q ih' =>
      change |u.1*v.1| + _ = _*(|v.1|+mass q)
      rw [abs_mul,mul_add,←ih']; rfl

theorem degree_mul {s k l} {p q : Terms s} (hp : degreeLE p k) (hq : degreeLE q l) :
    degreeLE (mul p q) (k+l) := by
  rintro u hu
  obtain ⟨v,hv,h⟩ := List.mem_flatMap.mp hu
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
  exact (List.length_append ..).le.trans (Nat.add_le_add (hp _ hv) (hq _ hz))

end Terms
end SphericalEntropy

end

section

open Finset

namespace SphericalEntropy
namespace Terms

noncomputable def product {s} : List (Terms s) → Terms s
  | [] => [(1,[])]
  | p::ps => mul p (product ps)

theorem product_eval {s} (ps : List (Terms s)) : eval (product ps) = (ps.map eval).prod := by
  induction ps with
  | nil => simp [product,eval,wordEval]
  | cons p ps ih => simp [product,eval_mul,ih]

theorem product_mass {s} (ps : List (Terms s)) (h : ∀ p ∈ ps, mass p≤2) : mass (product ps) ≤ 2^ps.length := by
  induction ps with
  | nil => simp [product,mass]
  | cons p ps ih =>
    rw [product,mass_mul,List.length_cons,pow_succ']
    exact mul_le_mul (h _ (by simp)) (ih fun q hq => h q (by simp [hq])) (mass_nonneg _) (by norm_num)

theorem product_degree {s} (ps : List (Terms s)) (h : ∀ p ∈ ps, degreeLE p 1) : degreeLE (product ps) ps.length := by
  induction ps with
  | nil => simp [product,degreeLE]
  | cons p ps ih =>
    simpa [product,Nat.add_comm] using degree_mul (h _ (by simp)) (ih fun q hq => h q (by simp [hq]))

end Terms

noncomputable def factor {s t} (u : GridIndex s t) (a : Fin s × Fin (t+1)) : Terms s :=
  if u a.1=a.2 then [(1,[])] else [(1,[a.1.castSucc]),(-gridCoord s a.2,[])]

theorem factor_eval {s t} (u : GridIndex s t) (a : Fin s × Fin (t+1)) (x : Sphere s) :
    Terms.eval (factor u a) x = if u a.1=a.2 then 1 else x.val a.1.castSucc-gridCoord s a.2 := by
  split_ifs with h <;> simp [factor,h,Terms.eval,wordEval,coordinate,sub_eq_add_neg]

theorem factor_mass {s t} (u : GridIndex s t) (a : Fin s × Fin (t+1)) : Terms.mass (factor u a)≤2 := by
  unfold factor
  split_ifs <;> simp [Terms.mass,abs_of_nonneg (gridCoord_nonneg _)]
  linarith [gridCoord_le_one (s:=s) a.2]

theorem factor_degree {s t} (u : GridIndex s t) (a : Fin s × Fin (t+1)) : Terms.degreeLE (factor u a) 1 := by
  unfold factor
  split_ifs <;> simp [Terms.degreeLE]

noncomputable def cardPoly {s t} (u : GridIndex s t) : Terms s := Terms.product (univ.toList.map (factor u))

theorem card_degree {s t} (u : GridIndex s t) : Terms.degreeLE (cardPoly u) (s*(t+1)) := by
  simpa [cardPoly] using Terms.product_degree (univ.toList.map (factor u)) (fun p hp => by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
    exact factor_degree _ _)

theorem card_mass {s t} (u : GridIndex s t) : Terms.mass (cardPoly u) ≤ 2^(s*(t+1)) := by
  simpa [cardPoly] using Terms.product_mass (univ.toList.map (factor u)) (fun p hp => by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
    exact factor_mass _ _)

theorem card_eval {s t} (u : GridIndex s t) (x : Sphere s) :
    Terms.eval (cardPoly u) x = ∏ a : Fin s × Fin (t+1), (if u a.1=a.2 then 1 else x.val a.1.castSucc-gridCoord s a.2) := by
  simp [cardPoly,Terms.product_eval,List.map_map,Finset.prod_map_toList,ContinuousMap.prod_apply,factor_eval,Function.comp_def]

theorem card_off {s t} {u v : GridIndex s t} (huv : u≠v) : Terms.eval (cardPoly u) (gridPoint v) = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp huv
  rw [card_eval]
  apply Finset.prod_eq_zero (i:=(i,v i)) (Finset.mem_univ _)
  simp [hi]

theorem card_diag {s t} (u : GridIndex s t) :
    (base s t)⁻¹^(s*(t+1)) ≤ |Terms.eval (cardPoly u) (gridPoint u)| := by
  rw [card_eval,Finset.abs_prod]
  have h (a : Fin s × Fin (t+1)) : (base s t)⁻¹ ≤ |if u a.1=a.2 then 1 else (gridPoint u).val a.1.castSucc-gridCoord s a.2| := by
    split_ifs with ha
    · simpa using (inv_le_one_of_one_le₀ (base_one s t))
    · simpa using gridCoord_sep (s:=s) ha
  simpa using (Finset.prod_le_prod₀ (s:=(univ : Finset (Fin s × Fin (t+1)))) (fun _ _ => inv_nonneg.mpr (zero_le_one.trans (base_one s t))) (fun a _ => h a))

end SphericalEntropy

end

section

open Finset

namespace SphericalEntropy
namespace Terms

theorem flatten_eval {s} (l : List (Terms s)) : eval l.flatten = (l.map eval).sum := by
  induction l with
  | nil => simp [eval]
  | cons p l ih => simp [eval_append,ih]

theorem flatten_mass {s} (l : List (Terms s)) : mass l.flatten = (l.map mass).sum := by
  induction l with
  | nil => simp [mass]
  | cons p l ih => simp [mass_append,ih]

noncomputable def weighted {s} (r : ℝ) (p : Terms s) := mul [(r,[])] p

theorem weighted_eval {s} (r : ℝ) (p : Terms s) : eval (weighted r p) = r • eval p := by
  rw [weighted,eval_mul]
  ext
  simp [eval,wordEval]

theorem weighted_mass {s} (r : ℝ) (p : Terms s) : mass (weighted r p) = |r| * mass p := by rw [weighted,mass_mul]; simp [mass]

theorem weighted_degree {s k} (r : ℝ) {p : Terms s} (hp : degreeLE p k) : degreeLE (weighted r p) k := by
  simpa [weighted] using degree_mul (p:=[(r,[])]) (k:=0) (by simp [degreeLE]) hp

end Terms

noncomputable def combination {s t} (c : GridIndex s t → ℝ) : Terms s :=
  (univ.toList.map fun u => Terms.weighted (c u) (cardPoly u)).flatten

theorem combination_eval {s t} (c : GridIndex s t → ℝ) (x : Sphere s) :
    Terms.eval (combination c) x = ∑ u, c u*Terms.eval (cardPoly u) x := by
  simp [combination,Terms.flatten_eval,List.map_map,Finset.sum_map_toList,ContinuousMap.sum_apply,Terms.weighted_eval,Function.comp_def]

theorem combination_mass {s t} (c : GridIndex s t → ℝ) (hc : ∀ u, |c u|≤1) :
    Terms.mass (combination c) ≤ (t+1:ℝ)^s * 2^(s*(t+1)) := by
  rw [combination,Terms.flatten_mass,List.map_map,Finset.sum_map_toList]
  calc _ ≤ ∑ _u : GridIndex s t, (2:ℝ)^(s*(t+1)) := sum_le_sum (fun i _ => by
           change Terms.mass (Terms.weighted (c i) (cardPoly i))≤_
           rw [Terms.weighted_mass]
           simpa using mul_le_mul (hc i) (card_mass i) (Terms.mass_nonneg _) zero_le_one)
       _ = _ := by simp [GridIndex]

theorem combination_degree {s t} (c : GridIndex s t → ℝ) : Terms.degreeLE (combination c) (s*(t+1)) := by
  intro u hu
  obtain ⟨p,hp,hu⟩ := List.mem_flatten.mp hu
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp hp
  exact Terms.weighted_degree _ (card_degree _) _ hu

/-- An explicit polynomial misses all N+1 nodes, has bounded coefficient
mass and degree, and takes a definite value at a point of the unit sphere. -/
theorem missed_polynomial {s t N : ℕ} (X : Fin (N+1) → Sphere s) (hsize : N+1 < (t+1)^s) :
    ∃ (p : Terms s) (x : Sphere s), Terms.degreeLE p (s*(t+1)) ∧
      Terms.mass p ≤ (t+1:ℝ)^s*2^(s*(t+1)) ∧
      (base s t)⁻¹^(s*(t+1)) ≤ |Terms.eval p x| ∧ ∀ i, Terms.eval p (X i) = 0 := by
  classical
  let M : Matrix (Fin (N+1)) (GridIndex s t) ℝ := fun i u => Terms.eval (cardPoly u) (X i)
  have hr : Module.finrank ℝ (Fin (N+1)→ℝ) < Module.finrank ℝ (GridIndex s t→ℝ) := by
    simpa [Module.finrank_fintype_fun_eq_card,GridIndex] using hsize
  obtain ⟨v,hv,hnz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f:=M.mulVecLin) hr)
  obtain ⟨g,_,hmax⟩ := univ.exists_max_image (fun u => |v u|) univ_nonempty
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hnz
  have hn : 0 < |v g| := (abs_pos.mpr hj).trans_le (hmax j (mem_univ _))
  let c (u) := v u / |v g|
  have hc (u) : |c u|≤1 := by
    change |v u / (|v g|)|≤1
    rw [abs_div,abs_abs,div_le_one hn]
    exact hmax _ (mem_univ _)
  have hcg : |c g|=1 := by change |v g / (|v g|)|=1; rw [abs_div,abs_abs,div_self hn.ne']
  refine ⟨combination c,gridPoint g,combination_degree c,combination_mass c hc,?_,?_⟩
  · rw [combination_eval,sum_eq_single g (fun u _ hu => by simp [card_off hu]) (by simp),abs_mul,hcg,one_mul]
    exact card_diag g
  · intro i
    have hrow := congrFun (LinearMap.mem_ker.mp hv) i
    change (∑ u, M i u * v u) = 0 at hrow
    rw [combination_eval]
    calc _ = (∑ u, M i u*v u) / |v g| := by rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro u _; dsimp [c,M]; ring
         _ = 0 := by simp [hrow]

end SphericalEntropy

end

section

namespace SphericalEntropy
noncomputable section
open Real Finset MeasureTheory Metric

theorem cap_certificate {s k : ℕ} (p : Terms s) (hd : Terms.degreeLE p k)
    (x : Sphere s) {D : ℝ} (hD : 4 ≤ D) (hk : (k:ℝ) ≤ D)
    (hm : Terms.mass p ≤ D^2) (hit : D⁻¹ ≤ |Terms.eval p x|) :
    (D^(6*(s+1)+4))⁻¹ ≤ ∫ y, (Terms.eval p y)^2 ∂surface s := by
  have pd : 0<D := by linarith
  let r := (D^5)⁻¹
  have rpos : 0<r := inv_pos.mpr (pow_pos pd _)
  have ds : 1≤D^5 := one_le_pow₀ (by linarith : 1≤D)
  have rle : r≤1 := (inv_le_one₀ (pow_pos pd 5)).mpr ds
  have lips := mul_le_mul hm hk (Nat.cast_nonneg _) (sq_nonneg D)
  have on (y : Sphere s) (hy : y∈ball x r) : (D^2)⁻¹≤|Terms.eval p y| := by
    have dxy : dist x y ≤ r := by rw [dist_comm]; exact (mem_ball.mp hy).le
    have lip := (Terms.lip p hd x y).trans (mul_le_mul lips dxy dist_nonneg (by positivity))
    have ident : D^2*D*r=(D^2)⁻¹ := by dsimp [r]; field_simp <;> ring
    rw [ident] at lip
    have tri := abs_sub_abs_le_abs_sub (Terms.eval p x) (Terms.eval p y)
    have sm : 2*(D^2)⁻¹≤D⁻¹ := by field_simp;linarith
    linarith
  have lo := integral_square_cap _ x rpos (by linarith) (inv_nonneg.mpr (sq_nonneg D)) on
  have rr : (D^6)⁻¹ ≤ r/4 := by dsimp [r];field_simp; nlinarith [mul_nonneg (pow_nonneg pd.le 5) (sub_nonneg.mpr hD)]
  have pl := pow_le_pow_left₀ (inv_nonneg.mpr (pow_nonneg pd.le 6)) rr (s+1)
  apply le_trans _ lo
  calc _ = ((D^6)⁻¹)^(s+1)*((D^2)⁻¹)^2 := by rw [pow_add, pow_mul]; simp only [mul_inv,inv_pow,←pow_mul]
       _ ≤ _ := mul_le_mul_of_nonneg_right pl (sq_nonneg _)

theorem moment_bound {s j k : ℕ} {α B : ℝ} (ha : 0<α) (bb : 1≤B) (aa : α⁻¹≤B)
    (bk : ((2*k:ℕ):ℝ) ≤ B) (hj : j≤2*k) (F : Test s) (u : Fin j → Fin (s+1)) :
    |F (feature u)| ≤ (B^k)^2 * sqrt (pairTest F F (kernelMap α)) := by
  let E := pairTest F F (kernelMap α)
  have bound := feature_energy ha.le F u
  have pe : 0≤E := (mul_nonneg (by positivity : 0≤α^j/(j.factorial:ℝ)) (sq_nonneg _)).trans bound
  have hfact : (j.factorial:ℝ) ≤ B^j := by
    have h : j.factorial ≤ j^j := Nat.factorial_le_pow j
    exact (by exact_mod_cast h : (j.factorial:ℝ)≤(j:ℝ)^j).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) ((by exact_mod_cast hj : (j:ℝ)≤((2*k:ℕ):ℝ)).trans bk) _)
  have cof : (j.factorial:ℝ)/α^j ≤ (B^k)^4 := by
    rw [div_eq_mul_inv,← inv_pow]
    calc _ ≤ B^j * B^j := mul_le_mul hfact (pow_le_pow_left₀ (inv_pos.mpr ha).le aa j) (by positivity) (pow_nonneg (by linarith) _)
         _ = B^(j+j) := (pow_add ..).symm
         _ ≤ B^(k*4) := pow_le_pow_right₀ bb (by omega)
         _ = _ := pow_mul .. 
  have sq : (F (feature u))^2 ≤ ((B^k)^2*sqrt E)^2 := by
    have hmul := mul_le_mul_of_nonneg_left bound (by positivity : 0≤(j.factorial:ℝ)/α^j)
    have eq : ((j.factorial:ℝ)/α^j)*(α^j/(j.factorial:ℝ)*(F (feature u))^2)=(F (feature u))^2 := by field_simp
    rw [eq] at hmul
    have h := mul_le_mul_of_nonneg_right cof pe
    change (F (feature u))^2 ≤ _ at hmul
    rw [mul_pow,sq_sqrt pe,←pow_mul]
    exact hmul.trans h
  exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (sq_nonneg _) (sqrt_nonneg _))).mp (by rwa [sq_abs])

theorem missed_energy {s N k : ℕ} (X : Fin (N+1) → Sphere s) {α B : ℝ}
    (ha : 0<α) (bb : 1≤B) (aa : α⁻¹≤B) (bk : ((2*k:ℕ):ℝ) ≤ B)
    (p : Terms s) (hd : Terms.degreeLE p k) (hm : Terms.mass p ≤ (B^k)^2)
    (zeros : ∀ i, Terms.eval p (X i)=0) :
    (∫ y, (Terms.eval p y)^2 ∂surface s) ≤ (B^k)^6 * sqrt (partition α (X 0)*energyGap α X) := by
  let F := discrepancy X
  let v := Terms.mul p p
  have hdeg : Terms.degreeLE v (k+k) := Terms.degree_mul hd hd
  have h := Terms.test_bound v hdeg F (fun w hw => by
    rw [wordFeature]
    exact moment_bound ha bb aa bk (by omega) F w.get)
  rw [kernel_energy α X (X 0)] at h
  have emp : empirical X (Terms.eval v)=0 := by
    rw [empirical_apply]
    change mean (fun i => Terms.eval (Terms.mul p p) (X i))=0
    simp [Terms.eval_mul,zeros,mean]
  have ref : surfaceTest s (Terms.eval v)=∫ y,(Terms.eval p y)^2 ∂surface s := by
    rw [surface_apply];simp [v,Terms.eval_mul,pow_two]
  change |empirical X (Terms.eval v)-surfaceTest s (Terms.eval v)| ≤ _ at h
  rw [emp,ref,zero_sub,abs_neg] at h
  have mass := mul_le_mul hm hm (Terms.mass_nonneg _) (sq_nonneg _)
  rw [show Terms.mass v=Terms.mass p * Terms.mass p from Terms.mass_mul ..] at h
  calc _ ≤ _ := (le_abs_self _).trans h
       _ ≤ _ := mul_le_mul_of_nonneg_right mass (by positivity)
       _ = _ := by ring

end
end SphericalEntropy

end

section

namespace SphericalEntropy
noncomputable section
open Real MeasureTheory
open scoped RealInnerProductSpace

def amplitude (s : ℕ) (α : ℝ) := 4*((s:ℝ)+1)*(1+α⁻¹)
def lossPower (s : ℕ) := 2*(6*(s+1)+4)+12

theorem partition_upper {s} {α : ℝ} (ha : 0≤α) (x : Sphere s) : partition α x ≤ exp α := by
  have hi := (kernel_continuous α x).integrable_of_hasCompactSupport (μ:=surface s) (HasCompactSupport.of_compactSpace _)
  unfold partition
  simpa using integral_mono hi (integrable_const (μ:=surface s) (exp α)) (fun y => by
    unfold kernel; apply exp_le_exp.mpr
    simpa using mul_le_mul_of_nonneg_left ((le_abs_self _).trans (inner_bound x y)) ha)

theorem grid_lower {s N t : ℕ} (hs : 0<s) {α : ℝ} (ha : 0<α) (X : Fin (N+1) → Sphere s)
    (hsize : N+1 < (t+1)^s) :
    exp (-((lossPower s:ℝ)*(s*(t+1):ℕ))*log (amplitude s α*((t:ℝ)+1)) - α) ≤ energyGap α X := by
  let k := s*(t+1)
  let B := amplitude s α*((t:ℝ)+1)
  let D := B^k
  have hs1 : 1≤s := hs
  have ht : 1≤(t:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) t]
  have hai := (inv_pos.mpr ha).le
  have scale : 2*((s:ℝ)+1) ≤ amplitude s α := by
    unfold amplitude
    nlinarith [mul_nonneg (by positivity : 0 ≤ (s:ℝ)+1) hai,Nat.cast_nonneg (α:=ℝ) s]
  have amp4 : 4 ≤ amplitude s α := by
    have : 1≤(s:ℝ) := by exact_mod_cast hs
    linarith
  have Bamp : amplitude s α ≤ B := le_mul_of_one_le_right (by linarith) ht
  have Bbase : base s t ≤ B := mul_le_mul_of_nonneg_right scale (by linarith)
  have b4 : 4≤B := amp4.trans Bamp
  have b1 : 1≤B := by linarith
  have kpos : 1≤k := Nat.mul_pos hs (Nat.succ_pos _)
  have kbound : ((2*k:ℕ):ℝ) ≤ B := by
    dsimp [k]; push_cast
    exact (by dsimp [base]; nlinarith : (2:ℝ)*(s*(t+1))≤base s t).trans Bbase
  have binv : α⁻¹≤B := by
    apply le_trans _ Bamp
    unfold amplitude
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) s) hai,Nat.cast_nonneg (α:=ℝ) s]
  have db : B≤D := by simpa [D] using pow_le_pow_right₀ b1 kpos
  have d4 := b4.trans db
  obtain ⟨p,x,hd,hm,hit,zeros⟩ := missed_polynomial X hsize
  have tbound : (t:ℝ)+1≤B := le_trans (le_mul_of_one_le_left (by linarith) (by linarith : 1≤amplitude s α)) le_rfl
  have sk : s≤k := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have mass : Terms.mass p ≤ D^2 := by
    apply hm.trans
    have u := (pow_le_pow_left₀ (by linarith) tbound s).trans (pow_le_pow_right₀ b1 sk)
    simpa [D,pow_two] using mul_le_mul u (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) (by linarith : 2≤B) k) (by positivity) (by positivity : 0≤B^k)
  have mag : D⁻¹ ≤ |Terms.eval p x| := by
    apply le_trans _ hit
    rw [inv_pow]
    apply inv_anti₀ (pow_pos (zero_lt_one.trans_le (base_one s t)) _)
    exact pow_le_pow_left₀ (zero_le_one.trans (base_one ..)) Bbase k
  have kbound' := kbound
  push_cast at kbound'
  have cap := cap_certificate p hd x d4 (by exact (by linarith : (k:ℝ)≤B).trans db) mass mag
  have up := missed_energy X ha b1 binv kbound p hd mass zeros
  have posD : 0<D := by linarith
  let m := 6*(s+1)+4
  let E := partition α (X 0)*energyGap α X
  have pe : 0≤E := mul_nonneg (partition_pos ..).le (energy_nonneg X ha.le)
  have cmp : (D^m)⁻¹ ≤ D^6*sqrt E := cap.trans up
  have sq := pow_le_pow_left₀ (inv_nonneg.mpr (pow_nonneg posD.le m)) cmp 2
  rw [inv_pow,mul_pow,sq_sqrt pe,show (D^m)^2=D^(m*2) from (pow_mul ..).symm,show (D^6)^2=D^(6*2) from (pow_mul ..).symm] at sq
  have rhs := (inv_le_iff_one_le_mul₀ (pow_pos posD _)).mp sq
  have raw : 1≤(D^(lossPower s)*exp α)*energyGap α X := by
    calc 1 ≤ D^(m*2)*(D^(6*2)*E) := by simpa only [mul_comm (D^(m*2))] using rhs
         _ = D^(lossPower s)*(partition α (X 0)*energyGap α X) := by dsimp [E,lossPower,m];rw [←mul_assoc,←pow_add];congr 2 <;> omega
         _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (partition_upper ha.le _) (energy_nonneg X ha.le)) (pow_nonneg posD.le _)
  have eq : exp (-((lossPower s:ℝ)*(s*(t+1):ℕ))*log B - α) = (D^(lossPower s)*exp α)⁻¹ := by
    rw [show -((lossPower s:ℝ)*(s*(t+1):ℕ))*log B-α = -((lossPower s:ℝ)*((k:ℝ)*log B)+α) by dsimp [k]; ring,
      exp_neg,exp_add,Real.exp_nat_mul,Real.exp_nat_mul,exp_log (by linarith : 0<B)]
  rw [eq]
  exact (inv_le_iff_one_le_mul₀ (mul_pos (pow_pos posD _) (exp_pos _))).mpr (by simpa only [mul_comm (energyGap α X)] using raw)

end
end SphericalEntropy

end

section

namespace SphericalEntropy
open Real Filter
noncomputable section

/-- Every equally weighted configuration on the sphere of intrinsic dimension
s obeys this lower bound. The constant is uniform in the configuration. -/
theorem pair_lower_rate {s : ℕ} (hs : 0<s) {α : ℝ} (ha : 0<α) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop, ∀ X : Fin (N+1) → Sphere s,
      exp (-C*((N+1:ℝ)^((s:ℝ)⁻¹))*log (N+1)) ≤ energyGap α X := by
  let A := amplitude s α
  let L : ℝ := lossPower s
  have hL : 0<L := by dsimp [L,lossPower]; positivity
  have hA : 1≤A := by
    dsimp [A,amplitude]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) s) (inv_pos.mpr ha).le, Nat.cast_nonneg (α:=ℝ) s,inv_pos.mpr ha]
  have ls : 0<(s:ℝ) := by exact_mod_cast hs
  have s1 : 1≤(s:ℝ) := by exact_mod_cast hs
  have logA := log_nonneg (show 1≤2*A by linarith)
  let C := 2*L*s*(log (2*A)+1)+α
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  have grows : Tendsto (fun N : ℕ => (N+1:ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_log_atTop.comp grows).eventually_ge_atTop 1] with N hg
  let n : ℝ := N+1
  let v := n^((s:ℝ)⁻¹)
  let t := ⌊v⌋₊
  change 1≤log n at hg
  have hn : 1≤n := by dsimp [n]; linarith [Nat.cast_nonneg (α:=ℝ) N]
  have hv : 1≤v := one_le_rpow hn (inv_pos.mpr ls).le
  have small : v≤n := by
    calc v ≤ n^(1:ℝ) := rpow_le_rpow_of_exponent_le hn (inv_le_one_of_one_le₀ s1)
         _ = n := rpow_one n
  have tpos : 0<(t:ℝ)+1 := by positivity
  have tl : (t:ℝ)+1≤2*v := by linarith [Nat.floor_le (zero_le_one.trans hv)]
  have size : N+1<(t+1)^s := by
    have h := pow_lt_pow_left₀ (Nat.lt_floor_add_one v) (zero_le_one.trans hv) hs.ne'
    rw [show v^s=n from rpow_inv_natCast_pow (by linarith) hs.ne'] at h
    dsimp [n] at h
    exact_mod_cast h
  have logup : log (A*((t:ℝ)+1)) ≤ (log (2*A)+1)*log n := by
    calc log (A*((t:ℝ)+1)) ≤ log ((2*A)*n) := log_le_log (mul_pos (by linarith) tpos) (by nlinarith [mul_le_mul_of_nonneg_left tl (by linarith : 0≤A),mul_le_mul_of_nonneg_left small (by linarith : 0≤A)])
         _ = log (2*A)+log n := log_mul (by positivity) (by linarith)
         _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hg logA]
  have m := mul_le_mul tl logup (log_nonneg (one_le_mul_of_one_le_of_one_le hA (by linarith [Nat.cast_nonneg (α:=ℝ) t]))) (by linarith)
  have m' := mul_le_mul_of_nonneg_left m (mul_nonneg hL.le ls.le)
  have a' := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hv hg) ha.le
  intro X
  apply le_trans _ (grid_lower hs ha X size)
  apply exp_le_exp.mpr
  change -C*v*log n ≤ -(L*((s*(t+1):ℕ):ℝ))*log (A*((t:ℝ)+1)) - α
  dsimp [C]
  push_cast
  linarith only [m',a']

/-- The exponential rate printed in Lu–Steinerberger v2, Theorem 5, is
impossible in intrinsic dimension above one, even with a fixed prefactor. -/
theorem printed_rate_impossible {s : ℕ} (hs : 1<s) {α : ℝ} (ha : 0<α)
    {c : ℝ} (hc : 0<c) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ X : Fin (N+1) → Sphere s,
      K*exp (-c*(N+1)*log (N+1)) < energyGap α X := by
  obtain ⟨C,hC,lower⟩ := pair_lower_rate (by omega : 0<s) ha
  have grows : Tendsto (fun N : ℕ => (N+1:ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have ls : 1<(s:ℝ) := by exact_mod_cast hs
  have hp : 0<1-(s:ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ ls)
  let M := max 1 K
  have m1 : 1≤M := le_max_left .. 
  filter_upwards [lower, ((tendsto_rpow_atTop hp).comp grows).eventually_gt_atTop (2*C/c),
      grows.eventually_gt_atTop (2*log M/c), (tendsto_log_atTop.comp grows).eventually_ge_atTop 1] with N lb hpow hM hlog X
  let n : ℝ := N+1
  change 2*C/c<n^(1-(s:ℝ)⁻¹) at hpow
  change 2*log M/c<n at hM
  change 1≤log n at hlog
  have hn : 0<n := by dsimp [n]; positivity
  have pr := mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp hpow) (rpow_pos_of_pos hn (s:ℝ)⁻¹)
  have pq : n^(1-(s:ℝ)⁻¹)*n^((s:ℝ)⁻¹)=n := by
    rw [←rpow_add hn,sub_add_cancel,rpow_one]
  rw [mul_right_comm (n^(1-(s:ℝ)⁻¹)) c,pq] at pr
  have pr' := mul_lt_mul_of_pos_right pr (by linarith : 0<log n)
  have Mp := (div_lt_iff₀ hc).mp hM
  have Ml := mul_le_mul_of_nonneg_left hlog (mul_nonneg hc.le hn.le)
  apply lt_of_lt_of_le _ (lb X)
  change K*exp (-c*n*log n) < exp (-C*(n^((s:ℝ)⁻¹))*log n)
  calc K*exp _ ≤ M*exp _ := mul_le_mul_of_nonneg_right (le_max_right ..) (exp_pos _).le
       _ = exp (log M+(-c*n*log n)) := by rw [exp_add,exp_log (by linarith : 0<M)]
       _ < _ := exp_lt_exp.mpr (by linarith only [pr',Mp,Ml])

end
end SphericalEntropy

end
