module

public import SolvedProblems.SphericalEntropyDesign
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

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
