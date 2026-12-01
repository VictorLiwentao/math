module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section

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
open MeasureTheory Finset
open scoped RealInnerProductSpace

namespace SphericalEntropy

abbrev Observable (s : ℕ) := C(Sphere s,ℝ)
abbrev Test (s : ℕ) := Observable s →L[ℝ] ℝ
abbrev PairObservable (s : ℕ) := C(Sphere s × Sphere s,ℝ)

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

namespace Terms


noncomputable def eval {s} (p : Terms s) : Observable s := (p.map fun u => u.1 • wordEval u.2).sum
noncomputable def mul {s} (p q : Terms s) : Terms s :=
  p.flatMap fun u => q.map fun v => (u.1*v.1,u.2++v.2)

theorem eval_append {s} (p q : Terms s) : eval (p++q) = eval p + eval q := by simp [eval]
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

end Terms
end SphericalEntropy
end

section
namespace ColdAttention
open MeasureTheory SphericalEntropy Filter Set
open scoped Topology RealInnerProductSpace

def polynomials (n : ℕ) : Subalgebra ℝ (Observable n) where
  carrier := Set.range Terms.eval
  mul_mem' := by rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩;exact ⟨Terms.mul p q,Terms.eval_mul _ _⟩
  add_mem' := by rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩;exact ⟨p++q,Terms.eval_append _ _⟩
  algebraMap_mem' c := by
    refine ⟨[(c,[])],?_⟩
    simp [Terms.eval,wordEval,Algebra.algebraMap_eq_smul_one]
  one_mem' := ⟨[(1,[])],by simp [Terms.eval,wordEval]⟩
  zero_mem' := ⟨[],by simp [Terms.eval]⟩

theorem polym_separate (n : ℕ) : (polynomials n).SeparatesPoints := by
  intro x y ne
  have ex : ∃ i, coordinate i x≠coordinate i y := by
    by_contra! no
    apply ne
    apply Subtype.ext
    ext i;exact no i
  obtain ⟨i,hi⟩ := ex
  refine ⟨_,⟨coordinate i,?_,rfl⟩,hi⟩
  exact ⟨[(1,[i])],by simp [Terms.eval,wordEval]⟩

/-- The exponential dot-product kernel is strictly positive definite on
nonzero continuous linear observables, including differences of measures. -/
theorem strict_energy {n : ℕ} {β : ℝ} (b : 0<β) (F : Test n) (nz : F≠0) :
    0<pairTest F F (kernelMap β) := by
  by_contra! le
  have mono (w : Word n) : F (wordEval w)=0 := by
    rw [wordFeature]
    have q := (feature_energy b.le F w.get).trans le
    exact sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right q (by positivity)) (sq_nonneg _))
  have incl : (polynomials n : Set (Observable n)) ⊆ F.ker := by
    rintro _ ⟨p,rfl⟩
    change F (Terms.eval p)=0
    induction p with
    | nil => simp [Terms.eval]
    | cons a p ih =>
      change F (a.1 • wordEval a.2+Terms.eval p)=0
      simp [mono,ih]
  have closed := closure_minimal incl F.isClosed_ker
  apply nz
  apply ContinuousLinearMap.ext;intro f
  exact closed (ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints _ (polym_separate n) f)

def lawTest {n : ℕ} (μ : Measure (Sphere n)) [IsProbabilityMeasure μ] : Test n :=
  LinearMap.mkContinuous {
    toFun := fun f => ∫ x,f x ∂μ
    map_add' := fun f g => integral_add
      (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    map_smul' := fun c f => integral_const_mul c f } 1 (fun f => by
      simpa using norm_integral_le_of_norm_le_const (μ:=μ) (Filter.Eventually.of_forall f.norm_coe_le_norm))

theorem lawTest_inj {n : ℕ} {μ ν : Measure (Sphere n)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (eq : lawTest μ=lawTest ν) : μ=ν := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  exact congrArg (fun L : Test n => L f.toContinuousMap) eq

def k {n : ℕ} (β : ℝ) (x y : Sphere n) := Real.exp (-(β*(1-(∑ i, y.val i * x.val i))))
theorem k_formula {n : ℕ} (β : ℝ) (x y : Sphere n) : k β x y = Real.exp (-(β*(1-⟪x.val,y.val⟫))) := by simp [k,PiLp.inner_apply,Real.inner_apply]
def potential {n : ℕ} (β : ℝ) (μ : Measure (Sphere n)) (x : Sphere n) := ∫ y,k β x y ∂μ
def energy {n : ℕ} (β : ℝ) (μ : Measure (Sphere n)) := ∫ x,potential β μ x ∂μ

theorem normal_kernel {n : ℕ} (β : ℝ) (x y : Sphere n) : k β x y=Real.exp (-β)*kernel β x y := by
  rw [k_formula]; unfold kernel;rw [←Real.exp_add];congr 1;ring

theorem scaled_energy {n : ℕ} (β : ℝ) (μ : Measure (Sphere n)) [IsProbabilityMeasure μ] :
    energy β μ=Real.exp (-β)*pairTest (lawTest μ) (lawTest μ) (kernelMap β) := by
  unfold energy potential
  simp_rw [normal_kernel,integral_const_mul]
  rfl

theorem uniform_gap {n : ℕ} (β : ℝ) (μ : Measure (Sphere n)) [IsProbabilityMeasure μ] (p : Sphere n) :
    energy β μ-potential β (surface n) p=
      Real.exp (-β)*pairTest (lawTest μ-lawTest (surface n)) (lawTest μ-lawTest (surface n)) (kernelMap β) := by
  let F := lawTest μ
  let U := lawTest (surface n)
  let K := kernelMap (s:=n) β
  let a := partition β p
  have const : slice U K=ContinuousMap.const _ a := by
    ext x;exact partition_invariant β x p
  have slice_sub : slice (F-U) K=slice F K-slice U K := by ext x;rfl
  have avg : U (slice F K)=a := by
    change (∫ x,∫ y,kernel β x y ∂μ ∂surface n)=_
    have h : Integrable (fun xy : Sphere n × Sphere n => kernel β xy.1 xy.2) ((surface n).prod μ) :=
      (kernelMap β).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_integral_swap h]
    have hsym x y : kernel (s:=n) β x y=kernel β y x := by simp [kernel,real_inner_comm x.val y.val]
    have e (y : Sphere n) : (∫ x,kernel β x y ∂surface n)=a := by
      rw [show (fun x => kernel β x y)=kernel β y from funext fun x => hsym x y]
      exact partition_invariant β y p
    simp only [e,integral_const,probReal_univ,one_smul]
  have uc : U (ContinuousMap.const _ a)=a := by
    change (∫ _ : Sphere n,a ∂surface n)=a;simp
  have fc : F (ContinuousMap.const _ a)=a := by
    change (∫ _ : Sphere n,a ∂μ)=a;simp
  rw [scaled_energy]
  unfold potential;simp_rw [normal_kernel,integral_const_mul]
  change Real.exp (-β)*F (slice F K)-Real.exp (-β)*a=Real.exp (-β)*(F (slice (F-U) K)-U (slice (F-U) K))
  rw [slice_sub,F.map_sub,U.map_sub,const,fc,uc,avg];ring

theorem nonuniform_positive {n : ℕ} {β : ℝ} (b : 0<β) (μ : Measure (Sphere n)) [IsProbabilityMeasure μ]
    (ne : μ≠surface n) (p : Sphere n) : potential β (surface n) p<energy β μ := by
  apply sub_pos.mp
  rw [uniform_gap β μ p]
  exact mul_pos (Real.exp_pos _) (strict_energy b _ (fun z => ne (lawTest_inj (sub_eq_zero.mp z))))

end ColdAttention
end

section
namespace ColdAttention
open MeasureTheory SphericalEntropy Finset Real

def B {n : ℕ} (β : ℝ) (F G : Test n) := exp (-β)*pairTest F G (kernelMap β)
def kernelNorm {n : ℕ} (β : ℝ) (F : Test n) := √(B β F F)

theorem kernel_le_one {n : ℕ} {β : ℝ} (b : 0≤β) (x y : Sphere n) : k β x y≤1 := by
  rw [k_formula]
  apply Real.exp_le_one_iff.mpr
  apply neg_nonpos.mpr
  apply mul_nonneg b
  have bound := real_inner_le_norm x.val y.val
  simpa only [sphere_norm,one_mul,sub_nonneg] using bound

theorem pair_series {n : ℕ} (β : ℝ) (F G : Test n) :
    HasSum (fun j : ℕ => β^j/(j.factorial:ℝ)* ∑ u : Fin j → Fin (n+1),F (feature u)*G (feature u))
      (pairTest F G (kernelMap β)) := by
  convert (pairTest F G).hasSum (kernel_series (s:=n) β) using 1
  funext j
  simp [dotMap_pow,map_sum,pair_tensor]

theorem B_symm {n : ℕ} (β : ℝ) (F G : Test n) : B β F G=B β G F := by
  unfold B;congr 1
  apply (pair_series β F G).unique
  simpa only [mul_comm (F _) (G _)] using pair_series β G F

theorem B_add {n : ℕ} (β : ℝ) (F G L : Test n) : B β (F+G) L=B β F L+B β G L := by
  change exp (-β)*(F _+G _)=_;rw [mul_add];rfl

theorem B_smul {n : ℕ} (β : ℝ) (c : ℝ) (F G : Test n) : B β (c • F) G=c*B β F G := by
  change exp (-β)*(c*F _)=c*(exp (-β)*F _);ring

theorem B_add_right {n : ℕ} (β : ℝ) (F G L : Test n) : B β F (G+L)=B β F G+B β F L := by
  rw [B_symm,B_add,B_symm β G,B_symm β L]

theorem B_smul_right {n : ℕ} (β : ℝ) (c : ℝ) (F G : Test n) : B β F (c • G)=c*B β F G := by
  rw [B_symm,B_smul,B_symm β G]

theorem B_nonneg {n : ℕ} {β : ℝ} (b : 0≤β) (F : Test n) : 0≤B β F F := by
  apply mul_nonneg (Real.exp_pos _).le
  rw [←(energy_series F β).tsum_eq]
  exact tsum_nonneg fun j => by positivity

theorem kernel_cauchy {n : ℕ} {β : ℝ} (b : 0≤β) (F G : Test n) :
    B β F G≤kernelNorm β F*kernelNorm β G := by
  have q (t : ℝ) : 0≤ B β F F*(t*t)+(2*B β F G)*t+B β G G := by
    have h := B_nonneg b (t • F+G)
    rw [B_add,B_smul,B_add_right,B_add_right,B_smul_right,B_smul_right,B_symm β G F] at h
    linarith
  have d := discrim_le_zero q
  unfold discrim at d
  apply le_of_not_gt;intro bad
  have fn := Real.sq_sqrt (B_nonneg b F)
  have gn := Real.sq_sqrt (B_nonneg b G)
  unfold kernelNorm at bad
  have h := pow_lt_pow_left₀ bad (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) (by decide : 2≠0)
  rw [mul_pow,fn,gn] at h
  nlinarith

theorem kernel_triangle {n : ℕ} {β : ℝ} (b : 0≤β) (F G : Test n) :
    kernelNorm β (F+G)≤kernelNorm β F+kernelNorm β G := by
  have x := Real.sq_sqrt (B_nonneg b F)
  have y := Real.sq_sqrt (B_nonneg b G)
  have z := Real.sq_sqrt (B_nonneg b (F+G))
  have v := kernel_cauchy b F G
  have expan : B β (F+G) (F+G)=B β F F+B β F G+(B β F G+B β G G) := by rw [B_add,B_add_right,B_add_right,B_symm β G F]
  unfold kernelNorm at v ⊢
  rw [←sq_le_sq₀ (sqrt_nonneg _) (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))]
  rw [z,expan]
  nlinarith

end ColdAttention
end

section
namespace ColdAttention
open MeasureTheory Real

def entropyIntegrand (x : ℝ) := x*log x-x+1

theorem entropy_nonnegative {t : ℝ} (nn : 0≤t) : 0≤entropyIntegrand t := by
  unfold entropyIntegrand;linarith [Real.self_sub_one_le_mul_log nn]

theorem sqrt_entropy {t : ℝ} (nn : 0≤t) : (√t-1)^2≤entropyIntegrand t := by
  let x := √t
  have h : x^2=t := Real.sq_sqrt nn
  have l : log t=2*log x := by rw [←h,Real.log_pow];norm_num
  have p := mul_nonneg (Real.sqrt_nonneg t) (entropy_nonnegative (Real.sqrt_nonneg t))
  change 0≤x*entropyIntegrand x at p
  change (x-1)^2≤t*log t-t+1
  rw [l,←h];unfold entropyIntegrand at p;nlinarith

theorem clipped_entropy {M t : ℝ} (hm : 1≤M) (ht : 0≤t) :
    (min t M-1)^2≤4*M*entropyIntegrand t := by
  let v := min t M
  have vn : 0≤v := le_min ht (zero_le_one.trans hm)
  have root : √v≤√M := Real.sqrt_le_sqrt (min_le_right ..)
  have big : 1≤√M := by simpa using Real.sqrt_le_sqrt hm
  have fac : (√v+1)^2≤4*M := by
    have b := pow_le_pow_left₀ (by positivity : 0≤√v+1) (by linarith : √v+1≤2*√M) 2
    nlinarith [Real.sq_sqrt (zero_le_one.trans hm)]
  have other : (√v-1)^2≤entropyIntegrand t := by
    by_cases h : t≤M
    · simpa [v,min_eq_left h] using sqrt_entropy ht
    · have mt := le_of_not_ge h
      have le : √M≤√t := Real.sqrt_le_sqrt mt
      have p := pow_le_pow_left₀ (sub_nonneg.mpr big) (sub_le_sub_right le 1) 2
      simpa [v,min_eq_right mt] using p.trans (sqrt_entropy ht)
  change (v-1)^2≤_
  calc
    _ = (√v+1)^2*(√v-1)^2 := by rw [←mul_pow];congr 1;nlinarith [Real.sq_sqrt vn]
    _ ≤ _ := mul_le_mul fac other (sq_nonneg _) (by positivity)

theorem tail_entropy {M t : ℝ} (hm : 1≤log M) (mp : 0<M) (ht : 0≤t) :
    max (t-M) 0*(log M-1)≤entropyIntegrand t := by
  by_cases mt : M≤t
  · rw [max_eq_left (sub_nonneg.mpr mt)]
    have le := mul_le_mul_of_nonneg_left (Real.log_le_log mp mt) ht
    unfold entropyIntegrand
    nlinarith [mul_nonneg mp.le (sub_nonneg.mpr hm)]
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge mt)),zero_mul]
    exact entropy_nonnegative ht

/-- The two entropy estimates hold for arbitrary measurable densities
with finite entropy, including unbounded densities. -/
theorem integrated_truncation {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (q : X → ℝ) (hq : Measurable q) (nn : ∀ᵐ x ∂μ,0≤q x)
    (H : Integrable (fun x => entropyIntegrand (q x)) μ) (M : ℝ)
    (hm : 1≤M) (hl : 1<log M) :
    (∫ x,(min (q x) M-1)^2 ∂μ)≤4*M*(∫ x,entropyIntegrand (q x) ∂μ) ∧
    (∫ x,max (q x-M) 0 ∂μ)*(log M-1)≤∫ x,entropyIntegrand (q x) ∂μ := by
  have cap := nn.mono fun x hx => clipped_entropy hm hx
  have tail := nn.mono fun x hx => tail_entropy hl.le (zero_lt_one.trans_le hm) hx
  constructor
  · have lhs : Integrable (fun x => (min (q x) M-1)^2) μ :=
      (H.const_mul (4*M)).mono' (((hq.min measurable_const).sub measurable_const).pow_const 2).aestronglyMeasurable
        (cap.mono fun x hx => by change |(min (q x) M-1)^2|≤_;rwa [abs_of_nonneg (sq_nonneg _)])
    simpa only [integral_const_mul] using integral_mono_ae lhs (H.const_mul (4*M)) cap
  · have lhs : Integrable (fun x => max (q x-M) 0*(log M-1)) μ := H.mono'
      ((((hq.sub measurable_const).max measurable_const).mul measurable_const).aestronglyMeasurable) (tail.mono fun x hx => by
        change |max (q x-M) 0*(log M-1)|≤_
        rwa [abs_of_nonneg (mul_nonneg (le_max_right _ _) (sub_nonneg.mpr hl.le))])
    simpa only [integral_mul_const] using integral_mono_ae lhs H tail

end ColdAttention
end

section
namespace ColdAttention
open MeasureTheory SphericalEntropy Real Filter
open scoped Topology

def wt {n : ℕ} (f : Sphere n → ℝ) (h : Integrable f (surface n)) : Test n :=
  LinearMap.mkContinuous {
    toFun := fun g => ∫ x,f x*g x ∂surface n
    map_add' := by
      intro g j
      change (∫ x,f x*(g x+j x) ∂surface n)=_
      simp_rw [mul_add]
      exact integral_add (h.mul_bdd g.continuous.aestronglyMeasurable (Eventually.of_forall g.norm_coe_le_norm))
        (h.mul_bdd j.continuous.aestronglyMeasurable (Eventually.of_forall j.norm_coe_le_norm))
    map_smul' := by intro c g;change (∫ x,f x*(c*g x) ∂surface n)=_;simp_rw [mul_left_comm (f _) c];exact integral_const_mul _ _ }
    (∫ x,‖f x‖ ∂surface n) (fun g => by
      apply (norm_integral_le_integral_norm _).trans
      rw [← integral_mul_const]
      apply integral_mono (h.mul_bdd g.continuous.aestronglyMeasurable (Eventually.of_forall g.norm_coe_le_norm)).norm
        (h.norm.mul_const _)
      intro x;change ‖f x*g x‖≤‖f x‖*‖g‖;rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (norm_nonneg _))

theorem wt_one (n : ℕ) : wt (fun _ : Sphere n => 1) (integrable_const _)=lawTest (surface n) := by
  apply ContinuousLinearMap.ext;intro g
  change (∫ x,1*g x ∂surface n)=∫ x,g x ∂surface n
  simp only [one_mul]

theorem wt_add {n : ℕ} {f g : Sphere n → ℝ} (h : Integrable f (surface n)) (j : Integrable g (surface n)) :
    wt (fun x => f x+g x) (h.add j)=wt f h+wt g j := by
  apply ContinuousLinearMap.ext;intro u
  change (∫ x,(f x+g x)*u x ∂surface n)=_
  simp_rw [add_mul]
  exact integral_add (h.mul_bdd u.continuous.aestronglyMeasurable (Eventually.of_forall u.norm_coe_le_norm))
    (j.mul_bdd u.continuous.aestronglyMeasurable (Eventually.of_forall u.norm_coe_le_norm))

theorem B_weight {n : ℕ} (β : ℝ) {f g : Sphere n → ℝ} (h : Integrable f (surface n)) (j : Integrable g (surface n)) :
    B β (wt f h) (wt g j)=∫ x,f x*(∫ y,g y*k β x y ∂surface n) ∂surface n := by
  change Real.exp (-β)*(∫ x,f x*(∫ y,g y*kernel β x y ∂surface n) ∂surface n) = _
  simp_rw [normal_kernel,mul_left_comm (g _) (exp (-β)),integral_const_mul,mul_left_comm (f _) (exp (-β)),integral_const_mul]

theorem law_rn {n : ℕ} (μ : Measure (Sphere n)) [IsProbabilityMeasure μ] (ac : μ≪surface n) :
    ∃ h : Integrable (fun x => (μ.rnDeriv (surface n) x).toReal) (surface n),
      lawTest μ=wt _ h := by
  have h := Measure.integrable_toReal_rnDeriv (μ:=μ) (ν:=surface n)
  refine ⟨h,?_⟩
  apply ContinuousLinearMap.ext;intro g
  exact (integral_toReal_rnDeriv_mul ac (f:=g)).symm

theorem k_cont {n : ℕ} (β : ℝ) : Continuous (fun p : Sphere n × Sphere n => k β p.1 p.2) := by
  simp only [k_formula];fun_prop

theorem k_norm_le {n : ℕ} {β : ℝ} (bp : 0≤β) (x y : Sphere n) : ‖k β x y‖≤1 := by
  rw [Real.norm_eq_abs,abs_of_pos (show 0<k β x y from exp_pos _)]
  exact kernel_le_one bp x y

theorem k_symm {n : ℕ} (β : ℝ) (x y : Sphere n) : k β x y=k β y x := by
  rw [k_formula,k_formula];rw [real_inner_comm x.val y.val]

theorem B_prop {n : ℕ} {β : ℝ} (bp : 0≤β) {f g : Sphere n → ℝ}
    (hf : Integrable f (surface n)) (hg : Integrable g (surface n)) :
    B β (wt f hf) (wt g hg)=∫ z : Sphere n × Sphere n,(f z.1*g z.2)*k β z.1 z.2 ∂((surface n).prod (surface n)) := by
  rw [B_weight,integral_prod _]
  · apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change f x*(∫ y,g y*k β x y ∂surface n)=∫ y,f x*g y*k β x y ∂surface n
      rw [←integral_const_mul];congr 1;funext y;ring
  · exact (hf.mul_prod hg).mul_bdd (k_cont β).aestronglyMeasurable (Eventually.of_forall fun z => k_norm_le bp z.1 z.2)

theorem kernel_mass_bound {n : ℕ} {β : ℝ} (bp : 0≤β) {g : Sphere n → ℝ} (hg : Integrable g (surface n))
    (nn : ∀ᵐ x ∂surface n,0≤g x) :
    B β (wt g hg) (wt g hg)≤(∫ x,g x ∂surface n)^2 := by
  rw [B_prop bp, sq,←integral_prod_mul]
  apply integral_mono_ae ((hg.mul_prod hg).mul_bdd (k_cont β).aestronglyMeasurable (Eventually.of_forall fun z => k_norm_le bp z.1 z.2)) (hg.mul_prod hg)
  filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually nn, Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually nn] with z x y
  exact mul_le_of_le_one_right (mul_nonneg x y) (kernel_le_one bp _ _)

theorem uniform_potential {n : ℕ} (β : ℝ) (x p : Sphere n) : potential β (surface n) x=potential β (surface n) p := by
  unfold potential;simp_rw [normal_kernel,integral_const_mul]
  exact congrArg (exp (-β)*·) (partition_invariant β x p)

end ColdAttention
end

section
namespace ColdAttention
open MeasureTheory SphericalEntropy Real Filter
open scoped Topology

def center {n : ℕ} (F : Test n) := F-(F 1) • lawTest (surface n)

theorem B_uniform {n : ℕ} (β : ℝ) (p : Sphere n) (F : Test n) :
    B β F (lawTest (surface n))=F 1*potential β (surface n) p := by
  let a := partition β p
  have const : slice (lawTest (surface n)) (kernelMap β)=a • (1 : Observable n) := by
    ext x
    change partition β x=a*1
    rw [mul_one];exact partition_invariant β x p
  change exp (-β)*F (slice (lawTest (surface n)) (kernelMap β))=_
  rw [const,map_smul,smul_eq_mul]
  unfold potential;simp_rw [normal_kernel,integral_const_mul]
  change _=F 1*(exp (-β)*a);ring

theorem center_bound {n : ℕ} (β : ℝ) (p : Sphere n) (F : Test n) :
    B β (center F) (center F)≤B β F F := by
  let U := lawTest (surface n)
  let a := potential β (surface n) p
  have un : U (1:Observable n)=1 := by change (∫ _ : Sphere n,(1:ℝ) ∂surface n)=1;simp
  have aa : 0≤a := integral_nonneg fun _ => (exp_pos _).le
  have e : center F=F+(-F 1) • U := by
    apply ContinuousLinearMap.ext;intro f
    change F f-F 1*U f=F f+(-(F 1))*U f
    ring
  rw [e,B_add,B_add_right,B_add_right,B_smul_right,B_smul,B_smul,B_smul_right]
  rw [show B β U F = B β F U from B_symm .., B_uniform β p F, B_uniform β p U,un]
  change B β F F+ -(F 1)*(F 1*a)+(-(F 1)*(F 1*a)+ -(F 1)*(-(F 1)*(1*a)))≤_
  nlinarith [mul_nonneg (sq_nonneg (F 1)) aa]

theorem B_schur {n : ℕ} {β : ℝ} (bp : 0≤β) (p : Sphere n) {g : Sphere n → ℝ}
    (hg : Integrable g (surface n)) (hg2 : Integrable (fun x => (g x)^2) (surface n)) :
    B β (wt g hg) (wt g hg)≤potential β (surface n) p*(∫ x,(g x)^2 ∂surface n) := by
  let μ := surface n
  let a := potential β μ p
  let P := μ.prod μ
  let u (z : Sphere n × Sphere n) := (g z.1)^2*k β z.1 z.2
  let v (z : Sphere n × Sphere n) := (g z.2)^2*k β z.1 z.2
  have hu : Integrable u P := (hg2.comp_fst μ).mul_bdd (k_cont β).aestronglyMeasurable (Eventually.of_forall fun z => k_norm_le bp z.1 z.2)
  have hv : Integrable v P := (hg2.comp_snd μ).mul_bdd (k_cont β).aestronglyMeasurable (Eventually.of_forall fun z => k_norm_le bp z.1 z.2)
  have intU : (∫ z,u z ∂P)=a*∫ x,(g x)^2 ∂μ := by
    rw [integral_prod _ hu]
    simp only [u,integral_const_mul]
    have id (x : Sphere n) : (∫ y,k β x y ∂μ)=a := uniform_potential β x p
    simp_rw [id,integral_mul_const]
    ring
  have intV : (∫ z,v z ∂P)=∫ z,u z ∂P := by
    rw [←MeasureTheory.integral_prod_swap (f:=u)]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by change (g z.2)^2*k β z.1 z.2=(g z.2)^2*k β z.2 z.1;rw [k_symm]
  have prod := (hg.mul_prod hg).mul_bdd (k_cont β).aestronglyMeasurable (Eventually.of_forall fun z => k_norm_le bp z.1 z.2)
  have le := integral_mono (prod.const_mul 2) (hu.add hv) (fun z => show 2*((g z.1*g z.2)*k β z.1 z.2)≤u z+v z from by
    dsimp [u,v];have pos : 0≤k β z.1 z.2 := (Real.exp_pos _).le;nlinarith [mul_nonneg (sq_nonneg (g z.1-g z.2)) pos])
  change (∫ z,2*((g z.1*g z.2)*k β z.1 z.2) ∂P)≤∫ z,u z+v z ∂P at le
  rw [integral_const_mul,integral_add hu hv,intV,intU] at le
  rw [B_prop bp];change _≤a*∫ x,(g x)^2 ∂μ
  linarith

end ColdAttention
end

section
namespace ColdAttention
open MeasureTheory SphericalEntropy Real Filter
open scoped Topology

theorem center_add {n : ℕ} (F G : Test n) : center (F+G)=center F+center G := by
  apply ContinuousLinearMap.ext;intro f
  change F f+G f-(F 1+G 1)*lawTest (surface n) f=(F f-F 1*lawTest (surface n) f)+(G f-G 1*lawTest (surface n) f)
  ring

theorem center_wt {n : ℕ} {q : Sphere n → ℝ} (hq : Integrable q (surface n)) (unit : (∫ x,q x ∂surface n)=1) :
    center (wt q hq)=wt q hq-lawTest (surface n) := by
  unfold center
  have h : wt q hq (1:Observable n)=1 := by
    change (∫ x,q x*1 ∂surface n)=1;simpa only [mul_one] using unit
  rw [h,one_smul]

theorem center_U (n : ℕ) : center (lawTest (surface n))=0 := by
  rw [←wt_one,center_wt (integrable_const _) (by simp),wt_one,sub_self]

theorem kernel_center_norm {n : ℕ} (β : ℝ) (p : Sphere n) (F : Test n) :
    kernelNorm β (center F)≤kernelNorm β F := sqrt_le_sqrt (center_bound β p F)

theorem clipped_norm {n : ℕ} {β : ℝ} (bp : 0≤β) (p : Sphere n) (q : Sphere n → ℝ)
    (hq : Integrable q (surface n)) (mq : Measurable q) (nn : ∀ᵐ x ∂surface n,0≤q x)
    (unit : (∫ x,q x ∂surface n)=1) (fi : Integrable (fun x => entropyIntegrand (q x)) (surface n))
    (M : ℝ) (hm : 1≤M) (hl : 1<log M) :
    let H := ∫ x,entropyIntegrand (q x) ∂surface n
    let h := ∫ x,max (q x-M) 0 ∂surface n
    kernelNorm β (wt q hq-lawTest (surface n))≤√(potential β (surface n) p*(4*M*H))+h ∧
      h≤1 ∧ h*(log M-1)≤H := by
  let μ := surface n
  let f (x : Sphere n) := min (q x) M-1
  let r (x : Sphere n) := max (q x-M) 0
  have hf : Integrable f μ := (hq.inf (integrable_const M)).sub (integrable_const 1)
  have hr : Integrable r μ := (hq.sub (integrable_const M)).sup (integrable_const 0)
  have hsq : Integrable (fun x => f x^2) μ :=
    (fi.const_mul (4*M)).mono' (((mq.min measurable_const).sub measurable_const).pow_const 2).aestronglyMeasurable
      (nn.mono fun x hx => by change |(min (q x) M-1)^2|≤_;rw [abs_of_nonneg (sq_nonneg _)];exact clipped_entropy hm hx)
  have hn (x : Sphere n) : 0≤r x := le_max_right _ _
  have hlr := integral_mono_ae hr hq (nn.mono fun x hx => show max (q x-M) 0≤q x from max_le (by linarith) hx)
  rw [unit] at hlr
  have estimates := integrated_truncation μ q mq nn fi M hm hl
  refine ⟨?_,hlr,estimates.2⟩
  have decom : wt q hq=wt f hf+wt r hr+lawTest μ := by
    rw [←wt_one,←wt_add,←wt_add]
    have eq : (fun x => (f x+r x)+1)=q := by
      funext x;unfold f r
      by_cases h : q x≤M
      · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h)];ring
      · rw [min_eq_right (le_of_not_ge h),max_eq_left (sub_nonneg.mpr (le_of_not_ge h))];ring
    congr 1
    exact eq.symm
  rw [←center_wt hq unit,decom,center_add,center_U,add_zero,center_add]
  apply (kernel_triangle bp _ _).trans
  apply add_le_add
  · apply (kernel_center_norm β p _).trans
    apply sqrt_le_sqrt
    apply (B_schur bp p hf hsq).trans
    exact mul_le_mul_of_nonneg_left estimates.1 (integral_nonneg fun x => (exp_pos _).le)
  · apply (kernel_center_norm β p _).trans
    apply (sqrt_le_sqrt (kernel_mass_bound bp hr (Eventually.of_forall hn))).trans
    rw [Real.sqrt_sq (integral_nonneg hn)]

end ColdAttention
end

section
namespace ColdAttention
open MeasureTheory SphericalEntropy Real Filter
open scoped Topology

theorem ratio_bound {D H h e J : ℝ} (dn : 0<D) (hn : 0<H) (jn : 0<J) (en : 0≤e)
    (hh : 0≤h) (hu : h≤1) (tail : h*J≤H) (bd : √D≤e*√H+h) :
    (e+(√J)⁻¹)⁻¹^2≤H/D := by
  have jr := sqrt_pos.mpr jn
  have hr := sqrt_pos.mpr hn
  have dr := sqrt_pos.mpr dn
  have sqr := sq_sqrt hn.le
  have sqd := sq_sqrt dn.le
  have sqj := sq_sqrt jn.le
  have jh : (h*√J)^2≤(√H)^2 := by
    rw [mul_pow,sqj,sqr]
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hh) jn.le]
  have hb := (sq_le_sq₀ (mul_nonneg hh jr.le) hr.le).mp jh
  have h' : h≤(√J)⁻¹*√H := by rwa [←div_eq_inv_mul,le_div_iff₀ jr]
  let c := e+(√J)⁻¹
  have cp : 0<c := add_pos_of_nonneg_of_pos en (inv_pos.mpr jr)
  have b : √D≤c*√H := by dsimp [c];nlinarith
  have norm := pow_le_pow_left₀ dr.le b 2
  rw [mul_pow,sqr,sqd] at norm
  change c⁻¹^2≤H/D
  rw [le_div_iff₀ dn,inv_pow,←div_eq_inv_mul,div_le_iff₀ (sq_pos_of_pos cp)]
  linarith

theorem coexistence_mass {A D H h e J : ℝ} (ap : 0<A) (dp : 0<D) (jp : 0<J)
    (eq : H=A*D) (tail : h*J≤H) (bd : √D≤e*√H+h) (small : 0≤1-e*√A) :
    (1-e*√A)^2*J/A≤h ∧ ((1-e*√A)*J/A)^2≤D := by
  rw [eq,sqrt_mul ap.le] at bd
  let q := 1-e*√A
  have lower : q*√D≤h := by dsimp [q];linarith
  have mult := mul_le_mul_of_nonneg_right lower jp.le
  have ld : q*J≤A*√D := by
    apply le_of_mul_le_mul_right (a:=√D)
    · rw [mul_assoc A,Real.mul_self_sqrt dp.le]
      rw [eq] at tail;linarith
    · exact sqrt_pos.mpr dp
  have div : q*J/A≤√D := (div_le_iff₀ ap).mpr (by linarith)
  have h' := (mul_le_mul_of_nonneg_left div small).trans lower
  refine ⟨?_,?_⟩
  · change q^2*J/A≤h;convert h' using 1;ring
  · exact (pow_le_pow_left₀ (div_nonneg (mul_nonneg small jp.le) ap.le) div 2).trans_eq (sq_sqrt dp.le)

theorem potential_le_one {n : ℕ} {β : ℝ} (bp : 0≤β) (μ : Measure (Sphere n)) [IsProbabilityMeasure μ] (x : Sphere n) :
    potential β μ x≤1 := by
  have hi : Integrable (k β x) μ := ((k_cont β).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simpa [potential] using integral_mono hi (integrable_const (μ:=μ) (1:ℝ)) (kernel_le_one bp x)

theorem potential_cont {n : ℕ} (β : ℝ) (μ : Measure (Sphere n)) [IsProbabilityMeasure μ] :
    Continuous (potential β μ) := by
  have eq : potential β μ=fun x => exp (-β)*(slice (lawTest μ) (kernelMap β)) x := by
    funext x;unfold potential;simp_rw [normal_kernel,integral_const_mul];rfl
  rw [eq];exact continuous_const.mul (slice _ _).continuous

theorem maximizer {n : ℕ} (β : ℝ) (μ : Measure (Sphere n)) [IsProbabilityMeasure μ] (p : Sphere n) :
    ∃ z : Sphere n, (∀ x,potential β μ x≤potential β μ z) ∧ energy β μ≤potential β μ z := by
  obtain ⟨z,hz,mx⟩ := isCompact_univ.exists_isMaxOn (show (Set.univ : Set (Sphere n)).Nonempty from ⟨p,Set.mem_univ _⟩) (potential_cont β μ).continuousOn
  have le (x : Sphere n) : potential β μ x≤potential β μ z := mx (Set.mem_univ x)
  refine ⟨z,le,?_⟩
  have h := integral_mono ((potential_cont β μ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (integrable_const (μ:=μ) (potential β μ z)) le
  simpa [energy] using h

end ColdAttention
end

section
namespace ColdAttention
open MeasureTheory SphericalEntropy Real Finset Set Metric
open scoped Pointwise

abbrev Plane (n : ℕ) := Fin n → ℝ
def pack {n : ℕ} (t : ℝ) (u : Plane n) : Ambient n := WithLp.toLp ((2:ℕ):ENNReal) (Fin.cons t u)
def raw {n : ℕ} (u : Plane n) := pack 1 u
def radius {n : ℕ} (u : Plane n) := ‖raw u‖

theorem pack_zero {n : ℕ} (t : ℝ) (u : Plane n) : pack t u 0=t := rfl
theorem pack_succ {n : ℕ} (t : ℝ) (u : Plane n) (i : Fin n) : pack t u i.succ=u i := by simp [pack]

theorem radius_sq {n : ℕ} (u : Plane n) : radius u^2=1+∑ i,(u i)^2 := by
  change ‖pack 1 u‖^2=_
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ];simp [pack_zero,pack_succ]

theorem radius_one_le {n : ℕ} (u : Plane n) : 1≤radius u := by
  have n := norm_nonneg (raw u)
  have s := Finset.sum_nonneg (s:=univ) fun i _ => sq_nonneg (u i)
  change 0≤radius u at n;nlinarith [radius_sq u]

theorem radius_pos {n : ℕ} (u : Plane n) : 0<radius u := zero_lt_one.trans_le (radius_one_le u)

def northChart {n : ℕ} (u : Plane n) : Sphere n :=
  ⟨(radius u)⁻¹ • raw u,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (radius_pos _).le)]
    exact inv_mul_cancel₀ (radius_pos u).ne')⟩

def northCoord {n : ℕ} (x : Sphere n) : Plane n := fun i => x.val i.succ/x.val 0

theorem chart_first {n : ℕ} (u : Plane n) : (northChart u).val 0=(radius u)⁻¹ := by
  change (radius u)⁻¹*pack 1 u 0=_;rw [pack_zero,mul_one]

theorem chart_tail {n : ℕ} (u : Plane n) (i : Fin n) : (northChart u).val i.succ=(radius u)⁻¹*u i := by
  change (radius u)⁻¹*pack 1 u i.succ=_;rw [pack_succ]

theorem chart_coord {n : ℕ} (u : Plane n) : northCoord (northChart u)=u := by
  funext i
  rw [northCoord,chart_tail,chart_first];field_simp [(radius_pos u).ne']

theorem coord_chart {n : ℕ} (x : Sphere n) (h : 0<x.val 0) : northChart (northCoord x)=x := by
  let t := x.val 0
  have tn : t≠0 := h.ne'
  have e : t • raw (northCoord x)=x.val := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change t*pack 1 (northCoord x) 0=t;simp [pack_zero]
    · change t*pack 1 (northCoord x) j.succ=x.val j.succ
      rw [pack_succ];unfold northCoord;change t*(_/t)=_;field_simp [tn]
  have norm := congrArg norm e
  change ‖t • raw (northCoord x)‖=‖x.val‖ at norm
  rw [norm_smul,Real.norm_of_nonneg h.le,sphere_norm] at norm
  have val : (radius (northCoord x))⁻¹=t := by
    rw [←one_div]
    exact ((eq_div_iff (radius_pos _).ne').mpr norm).symm
  apply Subtype.ext
  change (radius (northCoord x))⁻¹ • raw (northCoord x)=_
  rwa [val]

def surround {n : ℕ} (S : Set (Plane n)) := {x : Sphere n | 0<x.val 0 ∧ northCoord x∈S}
def cone {n : ℕ} (S : Set (Sphere n)) := Ioo (0:ℝ) 1 • (Subtype.val '' S)

theorem coord_measurable (n : ℕ) : Measurable (northCoord (n:=n)) := by
  apply measurable_pi_lambda
  intro i;unfold northCoord
  exact (by fun_prop : Measurable (fun x : Sphere n => x.val i.succ)).div (by fun_prop)

theorem surround_measurable {n : ℕ} {S : Set (Plane n)} (h : MeasurableSet S) : MeasurableSet (surround S) :=
  (measurableSet_lt (measurable_const (a:=(0:ℝ))) (by fun_prop : Measurable (fun x : Sphere n => x.val 0))).inter ((coord_measurable n) h)

theorem cone_iff {n : ℕ} (S : Set (Plane n)) (v : Ambient n) :
    v∈cone (surround S) ↔ 0<v 0 ∧ (fun i : Fin n => v i.succ/v 0)∈S ∧ ‖v‖<1 := by
  constructor
  · rintro ⟨t,ht,_,⟨x,⟨hx,xs⟩,rfl⟩,rfl⟩
    have h0 : 0<t*x.val 0 := mul_pos ht.1 hx
    refine ⟨h0,?_,?_⟩
    · convert xs using 1
      funext i;change t*x.val i.succ/(t*x.val 0)=x.val i.succ/x.val 0
      field_simp [ht.1.ne',hx.ne']
    · rw [norm_smul,Real.norm_of_nonneg ht.1.le,sphere_norm,mul_one];exact ht.2
  · rintro ⟨pos,coord,small⟩
    have nz : v≠0 := by intro e;rw [e] at pos;exact lt_irrefl _ pos
    let x : Sphere n := ⟨‖v‖⁻¹ • v,mem_sphere_zero_iff_norm.mpr (by simp [norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg v),nz])⟩
    have eq : northCoord x=(fun i : Fin n => v i.succ/v 0) := by
      funext i
      change ‖v‖⁻¹*v i.succ/(‖v‖⁻¹*v 0)=v i.succ/v 0;field_simp [pos.ne',norm_ne_zero_iff.mpr nz]
    refine ⟨‖v‖,⟨norm_pos_iff.mpr nz,small⟩,x.val,⟨x,⟨mul_pos (inv_pos.mpr (norm_pos_iff.mpr nz)) pos,eq ▸ coord⟩,rfl⟩,?_⟩
    change ‖v‖ • ‖v‖⁻¹ • v=v
    rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr nz),one_smul]

def sliceEquiv (n : ℕ) : Ambient n ≃ᵐ ℝ × Plane n :=
  (MeasurableEquiv.toLp 2 (Fin (n+1) → ℝ)).symm.trans (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0)

theorem slices_preserve (n : ℕ) : MeasurePreserving (sliceEquiv n) volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n+1))).trans
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) 0)

theorem slice_zero {n : ℕ} (v : Ambient n) : (sliceEquiv n v).1=v 0 := rfl
theorem slice_tail {n : ℕ} (v : Ambient n) (i : Fin n) : (sliceEquiv n v).2 i=v i.succ := by
  change v ((0 : Fin (n+1)).succAbove i)=v i.succ
  rw [Fin.succAbove_zero]

end ColdAttention
end

section
namespace ColdAttention
open MeasureTheory SphericalEntropy Real Finset Set Metric Filter
open scoped RealInnerProductSpace

def pole (n : ℕ) : Sphere n := northChart (0:Plane n)
def lengthSq {n : ℕ} (u : Plane n) := ∑ i,(u i)^2

theorem length_nonneg {n : ℕ} (u : Plane n) : 0≤lengthSq u := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem radius_zero (n : ℕ) : radius (0:Plane n)=1 := by
  have e := radius_sq (0:Plane n)
  simp only [Pi.zero_apply,zero_pow (by decide : (2:ℕ)≠0),sum_const_zero,add_zero] at e
  nlinarith [radius_one_le (0:Plane n)]

theorem pole_inner {n : ℕ} (x : Sphere n) : ⟪(pole n).val,x.val⟫=x.val 0 := by
  rw [PiLp.inner_apply,Fin.sum_univ_succ]
  simp only [pole,chart_first,chart_tail,radius_zero,inv_one,Pi.zero_apply,mul_zero,RCLike.inner_apply,
    conj_trivial,one_mul,mul_one,mul_zero,zero_mul,sum_const_zero,add_zero]

theorem kernel_pole {n : ℕ} (β : ℝ) (u : Plane n) :
    k β (pole n) (northChart u)=exp (-β*(1-(radius u)⁻¹)) := by
  rw [k_formula,pole_inner,chart_first];congr 1;ring

theorem kernel_off_north {n : ℕ} {β : ℝ} (bp : 0≤β) {x : Sphere n} (south : x.val 0≤0) :
    k β (pole n) x≤exp (-β) := by
  rw [k_formula,pole_inner,Real.exp_le_exp];nlinarith [mul_nonpos_of_nonneg_of_nonpos bp south]

theorem north_deficit {n : ℕ} (u : Plane n) :
    min 1 (lengthSq u)/4≤1-(radius u)⁻¹ ∧ 1-(radius u)⁻¹≤lengthSq u/2 := by
  let R := radius u
  let q := lengthSq u
  have one : 1≤R := radius_one_le _
  have pos : 0<R := radius_pos _
  have sq : R^2=1+q := radius_sq _
  have alg : (1-R⁻¹)*(R*(R+1))=q := by field_simp [pos.ne'];nlinarith
  have nn : 0≤1-R⁻¹ := sub_nonneg.mpr ((inv_le_one₀ pos).mpr one)
  have lower : 2≤R*(R+1) := by nlinarith [mul_nonneg (sub_nonneg.mpr one) (by linarith : 0≤R+2)]
  change min 1 q/4≤1-R⁻¹ ∧ 1-R⁻¹≤q/2
  refine ⟨?_,by nlinarith [mul_le_mul_of_nonneg_left lower nn]⟩
  by_cases small : q≤1
  · have sr : R≤2 := by nlinarith [sq_nonneg (R-2)]
    rw [min_eq_right small];nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : R*(R+1)≤4) nn]
  · rw [min_eq_left (le_of_not_ge small)]
    rw [←one_div,le_sub_iff_add_le,add_comm,←le_sub_iff_add_le]
    apply (div_le_iff₀ pos).mpr
    by_contra! bad
    have bad' : R<4/3 := by linarith
    have s := pow_lt_pow_left₀ bad' pos.le (by decide : (2:ℕ)≠0)
    nlinarith

theorem north_kernel_bound {n : ℕ} {β : ℝ} (bp : 0≤β) (u : Plane n) :
    exp (-β*lengthSq u/2)≤k β (pole n) (northChart u) ∧
    k β (pole n) (northChart u)≤exp (-β*min 1 (lengthSq u)/4) := by
  rw [kernel_pole];constructor <;> apply Real.exp_le_exp.mpr
  · nlinarith [mul_le_mul_of_nonneg_left (north_deficit u).2 bp]
  · nlinarith [mul_le_mul_of_nonneg_left (north_deficit u).1 bp]

theorem north_inner_deficit {n : ℕ} (u v : Plane n) :
    1-⟪(northChart u).val,(northChart v).val⟫≤lengthSq u+lengthSq v := by
  let x := (northChart u).val
  let y := (northChart v).val
  let p := (pole n).val
  have d (u : Plane n) : ‖(northChart u).val-p‖^2≤lengthSq u := by
    rw [norm_sub_sq_real,show ‖(northChart u).val‖=1 from sphere_norm _,show ‖p‖=1 from sphere_norm _,
      real_inner_comm,show ⟪p,(northChart u).val⟫=(northChart u).val 0 from pole_inner _,chart_first]
    nlinarith [(north_deficit u).2]
  have tr : ‖x-y‖≤‖x-p‖+‖y-p‖ := by simpa only [norm_sub_rev y p] using norm_sub_le_norm_sub_add_norm_sub x p y
  have sq := pow_le_pow_left₀ (norm_nonneg _) tr 2
  have sub : ‖x-y‖^2=2-2*⟪x,y⟫ := by rw [norm_sub_sq_real,show ‖x‖=1 from sphere_norm _,show ‖y‖=1 from sphere_norm _];ring
  change 1-⟪x,y⟫≤_
  nlinarith [d u,d v,sq_nonneg (‖x-p‖-‖y-p‖)]

end ColdAttention
end

section
namespace ColdAttention
open MeasureTheory SphericalEntropy InformationTheory Real Set Filter
open scoped ENNReal

def flat (n : ℕ) (β : ℝ) := potential β (surface n) (pole n)
def gap {n : ℕ} (β : ℝ) (μ : Measure (Sphere n)) := energy β μ-flat n β
def H {n : ℕ} (μ : Measure (Sphere n)) := (klDiv μ (surface n)).toReal
def eligible {n : ℕ} (μ : Measure (Sphere n)) := IsProbabilityMeasure μ ∧ μ≠surface n ∧ klDiv μ (surface n)≠∞
def quotients (n : ℕ) (β : ℝ) := {t : ℝ | ∃ μ : Measure (Sphere n), eligible μ ∧ t=H μ/gap β μ}
def threshold (n : ℕ) (β : ℝ) := sInf (quotients n β)
def tailMass {n : ℕ} (μ : Measure (Sphere n)) (M : ℝ) := ∫ x, max ((μ.rnDeriv (surface n) x).toReal-M) 0 ∂surface n

theorem gap_pos {n : ℕ} {β : ℝ} (b : 0<β) {μ : Measure (Sphere n)} (ad : eligible μ) : 0<gap β μ := by
  letI := ad.1
  exact sub_pos.mpr (nonuniform_positive b μ ad.2.1 (pole n))

theorem H_pos {n : ℕ} {μ : Measure (Sphere n)} (ad : eligible μ) : 0<H μ := by
  letI := ad.1
  exact ENNReal.toReal_pos (fun z => ad.2.1 (klDiv_eq_zero_iff.mp z)) ad.2.2

theorem bddQuotients (n : ℕ) {β : ℝ} (b : 0<β) : BddBelow (quotients n β) := by
  refine ⟨0,?_⟩;rintro t ⟨μ,ad,rfl⟩;exact div_nonneg (H_pos ad).le (gap_pos b ad).le

theorem trial_bound {n : ℕ} {β : ℝ} (b : 0<β) (μ : Measure (Sphere n)) (ad : eligible μ) :
    threshold n β≤H μ/gap β μ := csInf_le (bddQuotients n b) ⟨μ,ad,rfl⟩

theorem truncation_law {n : ℕ} {β : ℝ} (b : 0<β) (μ : Measure (Sphere n)) (ad : eligible μ)
    (M : ℝ) (hm : 1≤M) (hl : 1<log M) :
    √(gap β μ)≤√(flat n β*(4*M))*√(H μ)+tailMass μ M ∧
      0≤tailMass μ M ∧ tailMass μ M≤1 ∧ tailMass μ M*(log M-1)≤H μ := by
  letI := ad.1
  let σ := surface n
  let q (x : Sphere n) := (μ.rnDeriv σ x).toReal
  obtain ⟨ac,fi⟩ := klDiv_ne_top_iff.mp ad.2.2
  obtain ⟨hq,w⟩ := law_rn μ ac
  have alg (t : ℝ) : entropyIntegrand t=klFun t := by unfold entropyIntegrand klFun;ring
  have efi : Integrable (fun x => entropyIntegrand (q x)) σ := by
    simp_rw [alg];exact (integrable_klFun_rnDeriv_iff ac).mpr fi
  have int : (∫ x,entropyIntegrand (q x) ∂σ)=H μ := by
    simp_rw [alg];exact (toReal_klDiv_eq_integral_klFun ac).symm
  have one : (∫ x,q x ∂σ)=1 := (Measure.integral_toReal_rnDeriv ac).trans probReal_univ
  have c := clipped_norm b.le (pole n) q hq (Measure.measurable_rnDeriv μ σ).ennreal_toReal
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) one efi M hm hl
  dsimp only at c
  rw [←w] at c
  have eq : kernelNorm β (lawTest μ-lawTest σ)=√(gap β μ) :=
    congrArg Real.sqrt (uniform_gap β μ (pole n)).symm
  rw [eq,int] at c
  have an : 0≤flat n β := integral_nonneg fun _ => (exp_pos _).le
  refine ⟨?_,integral_nonneg (fun _ => le_max_right _ _),c.2⟩
  have h := c.1
  change _≤√(flat n β*(4*M*H μ))+tailMass μ M at h
  rwa [←mul_assoc,Real.sqrt_mul (mul_nonneg an (by positivity))] at h

theorem all_trials_lower {n : ℕ} {β : ℝ} (b : 0<β) (ex : (quotients n β).Nonempty)
    (M : ℝ) (hm : 1≤M) (hl : 1<log M) :
    (√(flat n β*(4*M))+(√(log M-1))⁻¹)⁻¹^2≤threshold n β := by
  apply le_csInf ex
  rintro _ ⟨μ,ad,rfl⟩
  obtain ⟨bd,hn,hu,tail⟩ := truncation_law b μ ad M hm hl
  exact ratio_bound (gap_pos b ad) (H_pos ad) (sub_pos.mpr hl) (sqrt_nonneg _) hn hu tail bd

end ColdAttention
end

section
namespace ColdAttention
open MeasureTheory SphericalEntropy Real Finset Set Metric Filter
open scoped Pointwise ENNReal Classical

theorem slice_pack {n : ℕ} (t : ℝ) (u : Plane n) : (sliceEquiv n).symm (t,u)=pack t u := by
  apply (sliceEquiv n).injective
  rw [MeasurableEquiv.apply_symm_apply]
  apply Prod.ext
  · rw [slice_zero,pack_zero]
  · funext i;rw [slice_tail,pack_succ]

theorem pack_scale {n : ℕ} (t : ℝ) (u : Plane n) : pack t (t • u)=t • raw u := by
  ext i;refine Fin.cases ?_ (fun j => ?_) i
  · change pack t (t • u) 0=t*pack 1 u 0;rw [pack_zero,pack_zero,mul_one]
  · change pack t (t • u) j.succ=t*pack 1 u j.succ;rw [pack_succ,pack_succ];rfl

theorem radius_measurable (n : ℕ) : Measurable (radius (n:=n)) := by
  have e : (fun u : Plane n => (sliceEquiv n).symm (1,u))=raw := funext (slice_pack 1)
  change Measurable (fun u : Plane n => ‖raw u‖)
  rw [←e]
  exact ((sliceEquiv n).symm.measurable.comp (measurable_const.prodMk measurable_id)).norm

def coneSlice {n : ℕ} (S : Set (Plane n)) := {z : ℝ × Plane n | 0<z.1 ∧ z.1⁻¹ • z.2∈S ∧ ‖(sliceEquiv n).symm z‖<1}

theorem slice_measurable {n : ℕ} {S : Set (Plane n)} (s : MeasurableSet S) : MeasurableSet (coneSlice S) :=
  (measurableSet_lt measurable_const measurable_fst).inter
    (((measurable_fst.inv.smul measurable_snd) s).inter (measurableSet_lt (sliceEquiv n).symm.measurable.norm measurable_const))

theorem cone_preimage {n : ℕ} (S : Set (Plane n)) :
    cone (surround S)=(sliceEquiv n) ⁻¹' coneSlice S := by
  ext v;rw [cone_iff]
  change _ ↔ 0<(sliceEquiv n v).1 ∧ (sliceEquiv n v).1⁻¹ • (sliceEquiv n v).2∈S ∧ ‖(sliceEquiv n).symm (sliceEquiv n v)‖<1
  rw [slice_zero,MeasurableEquiv.symm_apply_apply]
  have e : (v 0)⁻¹ • (sliceEquiv n v).2=(fun j : Fin n => v j.succ/v 0) := by
    funext j;change (v 0)⁻¹*(sliceEquiv n v).2 j=_;rw [slice_tail,div_eq_mul_inv,mul_comm]
  rw [e]

theorem section_scaled {n : ℕ} (S : Set (Plane n)) {t : ℝ} (ht : 0<t) :
    Prod.mk t ⁻¹' coneSlice S=t • (S ∩ {w : Plane n | t<(radius w)⁻¹}) := by
  have test (w : Plane n) : (t,t • w)∈coneSlice S ↔ w∈S ∧ t<(radius w)⁻¹ := by
    change (0<t ∧ t⁻¹ • t • w∈S ∧ ‖(sliceEquiv n).symm (t,t • w)‖<1) ↔ _
    rw [inv_smul_smul₀ ht.ne',slice_pack,pack_scale,norm_smul,Real.norm_of_nonneg ht.le,←one_div,lt_div_iff₀ (radius_pos w)]
    exact and_iff_right ht
  ext v;constructor
  · intro h
    let w := t⁻¹ • v
    have id : t • w=v := smul_inv_smul₀ ht.ne' _
    exact ⟨w,(test w).mp (id ▸ h),id⟩
  · rintro ⟨w,hw,rfl⟩;exact (test w).mpr hw

theorem cone_tonelli {n : ℕ} (S : Set (Plane n)) (hs : MeasurableSet S) :
    (volume : Measure (Ambient n)) (cone (surround S))=
      ∫⁻ w : Plane n,∫⁻ t : ℝ, (if w∈S ∧ 0<t ∧ t<(radius w)⁻¹ then ENNReal.ofReal (t^n) else 0) := by
  classical
  let L (t : ℝ) (w : Plane n) := if w∈S ∧ 0<t ∧ t<(radius w)⁻¹ then ENNReal.ofReal (t^n) else 0
  have lm : Measurable (Function.uncurry L) := by
    apply Measurable.ite
    · exact (measurable_snd hs).inter ((measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst ((radius_measurable n).comp measurable_snd).inv))
    · exact ENNReal.measurable_ofReal.comp (measurable_fst.pow_const n)
    · exact measurable_const
  have pt (t : ℝ) : (volume : Measure (Plane n)) (Prod.mk t ⁻¹' coneSlice S)=∫⁻ w,L t w := by
    by_cases ht : 0<t
    · rw [section_scaled S ht,Measure.addHaar_smul_of_nonneg _ ht.le]
      have dim : Module.finrank ℝ (Plane n)=n := by simp [Plane,Module.finrank_pi]
      rw [dim]
      let A := S ∩ {w : Plane n | t<(radius w)⁻¹}
      have am : MeasurableSet A := hs.inter (measurableSet_lt measurable_const (radius_measurable n).inv)
      have eq : L t=A.indicator (fun _ => ENNReal.ofReal (t^n)) := by
        funext w;by_cases h : w∈A
        · have g : w∈S ∧ t<(radius w)⁻¹ := h
          simp [L,g.1,g.2,ht,Set.indicator_of_mem h]
        · simpa only [Set.indicator_of_notMem h] using if_neg (show ¬(w∈S ∧ 0<t ∧ t<(radius w)⁻¹) from fun g => h ⟨g.1,g.2.2⟩)
      rw [eq,lintegral_indicator_const am]
    · have e : Prod.mk t ⁻¹' coneSlice S=∅ := by ext w;simp [coneSlice,ht]
      rw [e,measure_empty];simp [L,ht]
  rw [cone_preimage,(slices_preserve n).measure_preimage (slice_measurable hs).nullMeasurableSet]
  change (volume.prod volume) (coneSlice S)=_
  rw [Measure.prod_apply (slice_measurable hs)]
  simp_rw [pt]
  exact lintegral_lintegral_swap lm.aemeasurable

theorem radial_integral (n : ℕ) {R : ℝ} (hr : 0<R) :
    (∫⁻ t in Ioo (0:ℝ) R,ENNReal.ofReal (t^n))=ENNReal.ofReal (R^(n+1)/(n+1)) := by
  have hi : IntegrableOn (fun t : ℝ => t^n) (Ioo 0 R) :=
    ((continuous_id.pow n).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have nn : 0≤ᵐ[volume.restrict (Ioo (0:ℝ) R)] fun t => t^n :=
    (ae_restrict_mem measurableSet_Ioo).mono fun t h => pow_nonneg h.1.le _
  rw [←ofReal_integral_eq_lintegral_ofReal hi nn,←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hr.le,integral_pow]
  simp

theorem north_area {n : ℕ} (S : Set (Plane n)) (hs : MeasurableSet S) :
    ((volume : Measure (Ambient n)).toSphere (surround S))=
      ∫⁻ w in S,ENNReal.ofReal ((radius w)⁻¹^(n+1)) := by
  classical
  have inner (w : Plane n) : (∫⁻ t : ℝ,if w∈S ∧ 0<t ∧ t<(radius w)⁻¹ then ENNReal.ofReal (t^n) else 0)=
      S.indicator (fun w => ENNReal.ofReal ((radius w)⁻¹^(n+1)/(n+1))) w := by
    by_cases h : w∈S
    · simp only [h,true_and,Set.indicator_of_mem h]
      calc
        _ = ∫⁻ t,(Ioo 0 (radius w)⁻¹).indicator (fun t : ℝ => ENNReal.ofReal (t^n)) t := by
          apply lintegral_congr;intro t;by_cases ht : t ∈ Ioo 0 (radius w)⁻¹ <;> simp [Set.indicator,Set.mem_Ioo] at ht ⊢ <;> aesop
        _ = _ := (lintegral_indicator measurableSet_Ioo _).trans (radial_integral n (inv_pos.mpr (radius_pos w)))
    · simp [h]
  rw [Measure.toSphere_apply' _ (surround_measurable hs),show Module.finrank ℝ (Ambient n)=n+1 from finrank_euclideanSpace_fin]
  change (↑(n+1) : ℝ≥0∞)*(volume : Measure (Ambient n)) (cone (surround S))=_
  rw [cone_tonelli _ hs];simp_rw [inner]
  rw [lintegral_indicator hs,←lintegral_const_mul' _ _ (ENNReal.natCast_ne_top (n+1))]
  apply lintegral_congr;intro w
  have pos : 0<(n+1:ℝ) := by positivity
  rw [show (↑(n+1) : ℝ≥0∞)=ENNReal.ofReal (n+1:ℝ) by rw [ENNReal.ofReal_add (by positivity) (by positivity)];simp,←ENNReal.ofReal_mul pos.le]
  congr 1;field_simp

end ColdAttention
end

section
namespace ColdAttention
open MeasureTheory SphericalEntropy Real Set Filter
open scoped ENNReal

def north (n : ℕ) := {x : Sphere n | 0<x.val 0}
def area (n : ℕ) := (volume : Measure (Ambient n)).toSphere
def densityJ {n : ℕ} (u : Plane n) := (radius u)⁻¹^(n+1)
def chartMeasure (n : ℕ) : Measure (Plane n) := volume.withDensity (fun w => ENNReal.ofReal (densityJ w))

theorem measurable_north (n : ℕ) : MeasurableSet (north n) :=
  measurableSet_lt measurable_const (by fun_prop : Measurable fun x : Sphere n => x.val 0)

theorem north_chart_measurable (n : ℕ) : Measurable (northChart (n:=n)) := by
  apply Measurable.subtype_mk
  have rawM : Measurable (raw (n:=n)) := by
    rw [show raw (n:=n)=(fun u : Plane n => (sliceEquiv n).symm (1,u)) from (funext (slice_pack 1)).symm]
    exact (sliceEquiv n).symm.measurable.comp (measurable_const.prodMk measurable_id)
  exact (radius_measurable n).inv.smul rawM

theorem map_north_coord (n : ℕ) : ((area n).restrict (north n)).map northCoord=chartMeasure n := by
  apply Measure.ext
  intro S hs
  rw [Measure.map_apply (coord_measurable n) hs, Measure.restrict_apply ((coord_measurable n) hs), chartMeasure,
    withDensity_apply _ hs]
  have eq : (northCoord ⁻¹' S) ∩ north n=surround S := by ext x;exact and_comm
  rw [eq];exact north_area S hs

theorem map_chart (n : ℕ) : (chartMeasure n).map northChart=(area n).restrict (north n) := by
  rw [←map_north_coord,Measure.map_map (north_chart_measurable n) (coord_measurable n)]
  calc
    _ = ((area n).restrict (north n)).map id := Measure.map_congr ((ae_restrict_mem (measurable_north n)).mono fun x hx => coord_chart x hx)
    _ = _ := Measure.map_id

theorem integral_north {n : ℕ} (f : Sphere n → ℝ) (mf : Measurable f) :
    (∫ x in north n,f x ∂area n)=∫ u : Plane n,densityJ u * f (northChart u) := by
  rw [←map_chart,integral_map (north_chart_measurable n).aemeasurable mf.aestronglyMeasurable]
  unfold chartMeasure
  have d : Measurable (fun u : Plane n => ENNReal.ofReal (densityJ u)) := ENNReal.measurable_ofReal.comp ((radius_measurable n).inv.pow_const _)
  rw [integral_withDensity_eq_integral_toReal_smul d (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae;exact Eventually.of_forall fun u => by
    change (ENNReal.ofReal (densityJ u)).toReal*f (northChart u)=densityJ u*f (northChart u)
    rw [ENNReal.toReal_ofReal (show 0≤densityJ u from pow_nonneg (inv_nonneg.mpr (radius_pos u).le) _)]

theorem J_le {n : ℕ} (w : Plane n) : densityJ w≤1 := by
  exact pow_le_one₀ (inv_nonneg.mpr (radius_pos w).le) ((inv_le_one₀ (radius_pos w)).mpr (radius_one_le w))

end ColdAttention
end

section
namespace ColdAttention
open MeasureTheory SphericalEntropy Real Set Filter InformationTheory
open scoped ENNReal

def condition {X : Type*} [MeasurableSpace X] (μ : Measure X) (S : Set X) := (μ S)⁻¹ • μ.restrict S

theorem condition_prob {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (S : Set X)
    (pos : μ S≠0) : IsProbabilityMeasure (condition μ S) := by
  constructor
  rw [condition,Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,smul_eq_mul]
  exact ENNReal.inv_mul_cancel pos (measure_ne_top _ _)

theorem condition_ae {X : Type*} [MeasurableSpace X] (μ : Measure X) {S : Set X} (hs : MeasurableSet S) :
    ∀ᵐ x ∂condition μ S,x∈S := Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem hs)

theorem condition_entropy {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (S : Set X)
    (hs : MeasurableSet S) (pos : μ S≠0) :
    klDiv (condition μ S) μ≠∞ ∧ (klDiv (condition μ S) μ).toReal= -log (μ.real S) := by
  let ν := condition μ S
  let c := (μ S)⁻¹
  letI : IsProbabilityMeasure ν := condition_prob μ S pos
  have ac : ν≪μ := Measure.smul_absolutelyContinuous.trans Measure.restrict_le_self.absolutelyContinuous
  have cr : c≠∞ := ENNReal.inv_ne_top.mpr pos
  have eq : llr ν μ=ᵐ[ν] fun _ => -log (μ.real S) := by
    filter_upwards [condition_ae μ hs,ac.ae_le (Measure.rnDeriv_smul_left_of_ne_top (μ.restrict S) μ cr),
       ac.ae_le (Measure.rnDeriv_restrict_self μ hs)] with x hx e j
    change log ((c • μ.restrict S).rnDeriv μ x).toReal=_
    rw [e]
    change log (c*((μ.restrict S).rnDeriv μ x)).toReal=_
    rw [j,Set.indicator_of_mem hx]
    change log (c*1).toReal=_
    simp [c,Measure.real,Real.log_inv]
  have hi := (integrable_const (μ:=ν) (-log (μ.real S))).congr eq.symm
  refine ⟨klDiv_ne_top ac hi,?_⟩
  change (klDiv ν μ).toReal=_
  rw [toReal_klDiv ac hi,integral_congr_ae eq];simp

theorem patch_energy {n : ℕ} (β C : ℝ) {S : Set (Sphere n)} (hs : MeasurableSet S) (pos : surface n S≠0)
    (bounds : ∀ x∈S,∀ y∈S,C≤k β x y) : C≤energy β (condition (surface n) S) := by
  let μ := condition (surface n) S
  letI : IsProbabilityMeasure μ := condition_prob _ _ pos
  have aeS : ∀ᵐ x ∂μ,x∈S := condition_ae _ hs
  have ineq x (hx : x∈S) : C≤potential β μ x := by
    have h := integral_mono_ae (integrable_const (μ:=μ) C)
      (((k_cont β).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (aeS.mono (fun y hy => bounds x hx y hy))
    simpa [potential] using h
  have e := integral_mono_ae (integrable_const (μ:=μ) C)
    ((potential_cont β μ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (aeS.mono ineq)
  simpa [energy] using e

def box (n : ℕ) (r : ℝ) : Set (Plane n) := Set.pi Set.univ (fun _ => Icc (-r) r)

theorem box_measurable (n : ℕ) (r : ℝ) : MeasurableSet (box n r) := MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Icc)

theorem box_volume (n : ℕ) {r : ℝ} (rp : 0≤r) : (volume : Measure (Plane n)) (box n r)=ENNReal.ofReal ((2*r)^n) := by
  rw [box,volume_pi,Measure.pi_pi]
  simp [Real.volume_Icc,sub_neg_eq_add,←two_mul,ENNReal.ofReal_pow (by positivity : 0≤2*r)]

theorem box_sq {n : ℕ} {r : ℝ} {w : Plane n} (hw : w∈box n r) : lengthSq w≤n*r^2 := by
  have per i : |w i|≤r := abs_le.mpr (hw i (Set.mem_univ _))
  unfold lengthSq
  calc
    _ ≤ ∑ _ : Fin n,r^2 := Finset.sum_le_sum fun i _ => sq_le_sq.mpr (by rw [abs_of_nonneg ((abs_nonneg _).trans (per i))];exact per i)
    _ = _ := by simp

theorem box_K {n : ℕ} {β r : ℝ} (bp : 0≤β) {x y : Sphere n} (hx : x∈surround (box n r)) (hy : y∈surround (box n r)) :
    exp (-β*(2*n*r^2))≤k β x y := by
  have h := north_inner_deficit (northCoord x) (northCoord y)
  rw [coord_chart _ hx.1,coord_chart _ hy.1] at h
  apply Real.exp_le_exp.mpr
  change -β*(2*n*r^2)≤ -(β*(1-inner ℝ x.val y.val))
  have b : 1-inner ℝ x.val y.val≤2*n*r^2 := by linarith [box_sq hx.2,box_sq hy.2]
  nlinarith [mul_le_mul_of_nonneg_left b bp]

end ColdAttention
end

section
namespace ColdAttention
open MeasureTheory SphericalEntropy Real Finset Set Filter
open scoped ENNReal

def surfArea (n : ℕ) := (area n).real univ
def gaussian {n : ℕ} (b : ℝ) (u : Plane n) := exp (-b*lengthSq u)

theorem surfArea_pos (n : ℕ) : 0<surfArea n := by
  letI : IsFiniteMeasure (area n) := (inferInstance : IsFiniteMeasure (volume : Measure (Ambient n)).toSphere)
  exact ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _)) (measure_ne_top _ _)

theorem gauss_product {n : ℕ} (b : ℝ) (u : Plane n) : gaussian b u=∏ i,exp (-b*(u i)^2) := by
  unfold gaussian lengthSq;rw [Finset.mul_sum,Real.exp_sum]

theorem gauss_integrable {n : ℕ} {b : ℝ} (pos : 0<b) : Integrable (gaussian (n:=n) b) := by
  simp_rw [show gaussian (n:=n) b=fun u => ∏ i,exp (-b*(u i)^2) from funext (gauss_product b)]
  exact Integrable.fintype_prod (fun _ => integrable_exp_neg_mul_sq pos)

theorem gauss_integral {n : ℕ} (b : ℝ) : (∫ u : Plane n, gaussian b u)=(√(π/b))^n := by
  rw [show gaussian (n:=n) b=(fun u => ∏ i, exp (-b*(u i)^2)) from funext (gauss_product b)]
  change (∫ u : Plane n,∏ i, exp (-b*(u i)^2) ∂Measure.pi (fun _ => volume))=_
  have g := integral_fintype_prod_eq_pow (ι:=Fin n) (μ:=volume) (fun t : ℝ => exp (-b*t^2))
  rw [integral_gaussian,Fintype.card_fin] at g
  exact g

theorem gaussian_meas (n : ℕ) (b : ℝ) : Measurable (gaussian (n:=n) b) := by
  unfold gaussian lengthSq;fun_prop

theorem uniform_upper {n : ℕ} {β : ℝ} (pos : 0<β) (p : Sphere n) :
    potential β (surface n) p≤exp (-β/4)+(surfArea n)⁻¹*(√(π/(β/4)))^n := by
  classical
  let b := β/4
  have bp : 0<b := div_pos pos (by norm_num)
  let trial (x : Sphere n) := gaussian b (northCoord x)
  have mt : Measurable trial := (gaussian_meas _ _).comp (coord_measurable n)
  have int (μ : Measure (Sphere n)) [IsFiniteMeasure μ] : Integrable trial μ :=
    (integrable_const (1:ℝ)).mono' mt.aestronglyMeasurable (Eventually.of_forall fun x => by
      change |exp (-b*lengthSq (northCoord x))|≤1
      rw [abs_of_pos (exp_pos _),Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr bp.le) (length_nonneg _))
  have point (x : Sphere n) : k β (pole n) x≤exp (-β/4)+(north n).indicator trial x := by
    by_cases h : x∈north n
    · rw [Set.indicator_of_mem h];let u := northCoord x
      have eq : northChart u=x := coord_chart x h
      have upper := (north_kernel_bound pos.le u).2
      rw [eq] at upper
      by_cases small : lengthSq u≤1
      · rw [min_eq_right small] at upper
        change _≤exp (-β/4)+exp (-(β/4)*lengthSq u)
        have id : -(β/4)*lengthSq u= -β*lengthSq u/4 := by ring
        rw [id];linarith [exp_pos (-β/4)]
      · rw [min_eq_left (le_of_not_ge small),mul_one] at upper
        exact upper.trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    · rw [Set.indicator_of_notMem h,add_zero]
      exact (kernel_off_north pos.le (le_of_not_gt h)).trans (Real.exp_le_exp.mpr (by linarith))
  have hi : Integrable (k β (pole n)) (surface n) := ((k_cont β).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport (μ:=surface n)
    (HasCompactSupport.of_compactSpace _)
  have bound := integral_mono (f:=k β (pole n)) hi ((integrable_const (exp (-β/4))).add ((int (surface n)).indicator (measurable_north n))) point
  change (∫ x,k β (pole n) x ∂surface n)≤∫ x,exp (-β/4)+(north n).indicator trial x ∂surface n at bound
  rw [integral_add (integrable_const _) ((int (surface n)).indicator (measurable_north n)),integral_indicator (measurable_north n),integral_const,probReal_univ,one_smul] at bound
  rw [uniform_potential β p (pole n)]
  apply bound.trans
  apply add_le_add_right
  have scale : (∫ x in north n,trial x ∂surface n)=(surfArea n)⁻¹*(∫ x in north n,trial x ∂area n) := by
    change (∫ x in north n,trial x ∂((area n univ)⁻¹ • area n))=_
    rw [Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_inv];rfl
  rw [scale,integral_north trial mt]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (surfArea_pos _).le)
  rw [←gauss_integral]
  have hf : Integrable (fun u : Plane n => densityJ u*gaussian b u) :=
    (gauss_integrable bp).bdd_mul (((radius_measurable n).inv.pow_const _).aestronglyMeasurable) (Eventually.of_forall fun w => by
      change |(radius w)⁻¹^(n+1)|≤1;rw [abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (radius_pos _).le) _)];exact J_le _)
  change (∫ u : Plane n,densityJ u*gaussian b (northCoord (northChart u)))≤∫ u : Plane n,gaussian b u
  simp_rw [chart_coord]
  exact integral_mono hf (gauss_integrable bp) fun w => mul_le_of_le_one_left (exp_pos _).le (J_le w)

end ColdAttention
end

section
namespace ColdAttention
open MeasureTheory SphericalEntropy Real Set Filter
open scoped ENNReal

theorem box_mass {n : ℕ} {r : ℝ} (rp : 0<r) (small : (n:ℝ)*r^2≤1) :
    (surfArea n)⁻¹*((1/2:ℝ)^(n+1)*(2*r)^n)≤(surface n).real (surround (box n r)) := by
  let c := (1/2:ℝ)^(n+1)
  have cn : 0<c := by dsimp [c];positivity
  have j (u : Plane n) (hu : u∈box n r) : c≤densityJ u := by
    have sq := box_sq hu
    have sr : radius u≤2 := by
      have v : radius u^2=1+lengthSq u := radius_sq u
      nlinarith [radius_one_le u,sq_nonneg (radius u-2)]
    have l : (1/2:ℝ)≤(radius u)⁻¹ := by rw [←one_div,div_le_div_iff₀ (by norm_num) (radius_pos u)];linarith
    exact pow_le_pow_left₀ (by norm_num) l _
  have upper : ENNReal.ofReal (c*(2*r)^n)≤area n (surround (box n r)) := by
    rw [area,north_area _ (box_measurable _ _),ENNReal.ofReal_mul cn.le,←box_volume n rp.le,←setLIntegral_const]
    apply lintegral_mono_ae
    exact (ae_restrict_mem (box_measurable n r)).mono fun u hu => ENNReal.ofReal_le_ofReal (j u hu)
  have fin : area n (surround (box n r)) ≠∞ := measure_ne_top (volume : Measure (Ambient n)).toSphere _
  have mass := ENNReal.toReal_mono fin upper
  rw [ENNReal.toReal_ofReal (mul_nonneg cn.le (pow_nonneg (by positivity) _))] at mass
  change _≤(((area n univ)⁻¹ • area n).real (surround (box n r)))
  rw [measureReal_ennreal_smul_apply,ENNReal.toReal_inv]
  exact mul_le_mul_of_nonneg_left mass (inv_nonneg.mpr (surfArea_pos n).le)

theorem finite_cap_trial {n : ℕ} {r β : ℝ} (b : 0<β) (rp : 0<r) (small : (n:ℝ)*r^2≤1)
    (gap : flat n β<exp (-β*(2*n*r^2))) :
    (quotients n β).Nonempty ∧ threshold n β≤
      -log ((surfArea n)⁻¹*((1/2:ℝ)^(n+1)*(2*r)^n))/(exp (-β*(2*n*r^2))-flat n β) := by
  let σ := surface n
  let S := surround (box n r)
  let μ := condition σ S
  let m := (surfArea n)⁻¹*((1/2:ℝ)^(n+1)*(2*r)^n)
  have mp : 0<m := by dsimp [m];positivity [surfArea_pos n]
  have ml : m≤σ.real S := box_mass rp small
  have nn : σ S≠0 := fun h => (mp.trans_le ml).ne' (by simp [Measure.real,h])
  letI : IsProbabilityMeasure μ := condition_prob _ _ nn
  have sm := surround_measurable (box_measurable n r)
  obtain ⟨finite,ent⟩ := condition_entropy σ S sm nn
  have en : exp (-β*(2*n*r^2))≤energy β μ := patch_energy β _ sm nn (fun _ hx _ hy => box_K b.le hx hy)
  have strict : μ≠σ := by
    intro eq;rw [eq] at en
    have uniform : energy β σ=flat n β := by
      unfold energy;rw [show potential β σ=fun _ => flat n β from funext fun x => uniform_potential β x (pole n)];simp
    linarith
  have ad : eligible μ := ⟨inferInstance,strict,finite⟩
  refine ⟨⟨_,μ,ad,rfl⟩,(trial_bound b _ ad).trans ?_⟩
  have hE : exp (-β*(2*n*r^2))-flat n β≤ColdAttention.gap β μ := sub_le_sub_right en _
  have hH : H μ≤ -log m := (show H μ= -log (σ.real S) from ent).le.trans (neg_le_neg (Real.log_le_log mp ml))
  exact div_le_div₀ ((H_pos ad).le.trans hH) hH (sub_pos.mpr gap) hE

end ColdAttention
end

section
namespace ColdAttention
open Filter MeasureTheory Real SphericalEntropy
open scoped Topology

theorem decay {b : ℝ} (bp : 0<b) : Tendsto (fun t : ℝ => exp (-b*t)) atTop (𝓝 0) := by
  simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 b bp

theorem linear_decay {b : ℝ} (bp : 0<b) : Tendsto (fun t : ℝ => t*exp (-b*t)) atTop (𝓝 0) := by
  simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 b bp

theorem flat_scale (n : ℕ) : ∃ C : ℝ,0<C ∧ ∀ᶠ t : ℝ in atTop,flat n (exp t)≤C*exp (-((n:ℝ)/2)*t) := by
  let c : ℝ := n/2
  let C := (surfArea n)⁻¹*(√(4*π))^n
  have cp : 0<C := by dsimp [C];positivity [surfArea_pos n]
  refine ⟨1+C,by positivity,?_⟩
  have exc : Tendsto (fun t : ℝ => exp t/t) atTop atTop := by simpa using tendsto_exp_div_pow_atTop 1
  filter_upwards [exc.eventually_ge_atTop (4*c), eventually_gt_atTop (0:ℝ)] with t hb ht
  have first : exp (-exp t/4)≤exp (-c*t) := by apply exp_le_exp.mpr;have h := (le_div_iff₀ ht).mp hb;linarith
  have norm : √(π/(exp t/4))=√(4*π)*exp (-t/2) := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (mul_nonneg (sqrt_nonneg _) (exp_pos _).le)).mp
    rw [sq_sqrt (by positivity),mul_pow,sq_sqrt (by positivity),←exp_nat_mul]
    norm_num
    rw [show 2*(-t/2)= -t by ring,exp_neg];field_simp
  have upper := uniform_upper (exp_pos t) (pole n)
  rw [norm,mul_pow,←exp_nat_mul,show (n:ℝ)*(-t/2)= -c*t by dsimp [c];ring] at upper
  change flat n (exp t)≤(1+C)*exp (-c*t)
  change flat n (exp t)≤_ at upper
  dsimp [C];linarith

theorem flat_to_zero (n : ℕ) (np : 0<n) : Tendsto (fun t : ℝ => flat n (exp t)) atTop (𝓝 0) := by
  obtain ⟨C,cp,bd⟩ := flat_scale n
  apply squeeze_zero' (Eventually.of_forall fun t => integral_nonneg fun _ => (exp_pos _).le) bd
  simpa using (decay (show 0<(n:ℝ)/2 by positivity)).const_mul C

end ColdAttention
end

section
namespace ColdAttention
open Real MeasureTheory Filter SphericalEntropy
open scoped Topology

def capRadius (k t : ℝ) := exp (-k*t/2)
def trialEnergy (n : ℕ) (k t : ℝ) := exp (-(2*n)*exp (-(k-1)*t))

theorem cap_radius_sq (k t : ℝ) : (capRadius k t)^2=exp (-k*t) := by
  unfold capRadius;rw [←exp_nat_mul];congr 1;norm_num;ring

theorem trial_value (n : ℕ) (k t : ℝ) :
    exp (-exp t*(2*n*(capRadius k t)^2))=trialEnergy n k t := by
  rw [cap_radius_sq];unfold trialEnergy
  congr 1
  rw [show -(k-1)*t=t+ -k*t by ring,exp_add];ring

theorem trial_entropy (n : ℕ) (k t : ℝ) :
    -log ((surfArea n)⁻¹*((1/2:ℝ)^(n+1)*(2*capRadius k t)^n))=
      k*((n:ℝ)/2)*t+log (2*surfArea n) := by
  have sp := surfArea_pos n
  have rp : 0<capRadius k t := exp_pos _
  rw [log_mul (inv_ne_zero sp.ne') (by positivity),log_inv,
    log_mul (by positivity) (by positivity),log_pow,log_pow,
    log_mul (by norm_num) rp.ne', log_div (by norm_num) (by norm_num), log_one,
    log_mul (by norm_num) sp.ne']
  unfold capRadius;rw [log_exp];push_cast;ring

theorem upper_trial_limits {n : ℕ} (np : 0<n) {k : ℝ} (kp : 1<k) :
    ∃ u : ℝ → ℝ,Tendsto u atTop (𝓝 (k*((n:ℝ)/2))) ∧
      ∀ᶠ t in atTop,(quotients n (exp t)).Nonempty ∧ threshold n (exp t)/t≤u t := by
  let c : ℝ := n/2
  let d t := trialEnergy n k t-flat n (exp t)
  let a t := k*c*t+log (2*surfArea n)
  let u t := (a t/d t)/t
  have kp0 := zero_lt_one.trans kp
  have limE : Tendsto (trialEnergy n k) atTop (𝓝 1) := by
    have e := (decay (sub_pos.mpr kp)).const_mul (-(2*(n:ℝ)))
    change Tendsto (fun x : ℝ => exp (-(2*(n:ℝ))*exp (-(k-1)*x))) atTop (𝓝 1)
    simpa only [mul_zero,exp_zero,Function.comp_def] using (continuous_exp.tendsto _).comp e
  have dd : Tendsto d atTop (𝓝 1) := by simpa [d] using limE.sub (flat_to_zero n np)
  have lt : Tendsto (fun t : ℝ => log (2*surfArea n)/t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have aa : Tendsto (fun t => a t/t) atTop (𝓝 (k*c)) := by
    have e := (tendsto_const_nhds (x:=k*c)).add lt
    simp only [add_zero] at e
    apply e.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    dsimp [a];field_simp [ht.ne']
  have uu : Tendsto u atTop (𝓝 (k*c)) := by
    have e := aa.div dd (by norm_num);simp only [div_one] at e
    apply e.congr;intro t;dsimp [u];ring
  refine ⟨u,uu,?_⟩
  have small : ∀ᶠ t in atTop,(n:ℝ)*(capRadius k t)^2≤1 := by
    have f := (decay kp0).const_mul (n:ℝ)
    simp only [mul_zero] at f
    simpa [cap_radius_sq] using (f.eventually (eventually_lt_nhds zero_lt_one)).mono (fun t h => h.le)
  filter_upwards [small, dd.eventually (eventually_gt_nhds zero_lt_one),eventually_gt_atTop (0:ℝ)] with t sm pos ht
  have gap : flat n (exp t)<trialEnergy n k t := sub_pos.mp pos
  have e := finite_cap_trial (exp_pos t) (r:=capRadius k t) (exp_pos _) sm ((trial_value n k t).symm ▸ gap)
  rw [trial_value,trial_entropy] at e
  exact ⟨e.1,div_le_div_of_nonneg_right e.2 ht.le⟩

end ColdAttention
end

section
namespace ColdAttention
open Real Filter SphericalEntropy MeasureTheory
open scoped Topology

def clipLevel (c k t : ℝ) := exp (k*c*t)
def clipJ (c k t : ℝ) := k*c*t-1
def clippedError (n : ℕ) (k t : ℝ) := √(flat n (exp t)*(4*clipLevel (n/2) k t))
def adjustedError (n : ℕ) (k t : ℝ) := clippedError n k t*√(clipJ (n/2) k t)

theorem scaled_clipped_error {n : ℕ} (np : 0<n) {k : ℝ} (k0 : 0<k) (k1 : k<1) :
    Tendsto (adjustedError n k) atTop (𝓝 0) := by
  let c : ℝ := n/2
  have cp : 0<c := by dsimp [c];positivity
  obtain ⟨C,Cp,bd⟩ := flat_scale n
  let b := (1-k)*c
  have bp : 0<b := mul_pos (sub_pos.mpr k1) cp
  have limit : Tendsto (fun t : ℝ => (4*C*k*c)*(t*exp (-b*t))) atTop (𝓝 0) := by
    simpa using (linear_decay bp).const_mul (4*C*k*c)
  have jlarge : Tendsto (clipJ c k) atTop atTop  := by
    apply tendsto_atTop.2;intro b
    filter_upwards [eventually_ge_atTop ((b+1)/(k*c))] with t ht
    change b≤k*c*t-1
    have := (div_le_iff₀ (mul_pos k0 cp)).mp ht;linarith
  have sq : Tendsto (fun t => (adjustedError n k t)^2) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) _ limit
    filter_upwards [bd,jlarge.eventually_ge_atTop 0,eventually_gt_atTop (0:ℝ)] with t upper jn ht
    have an : 0≤flat n (exp t) := integral_nonneg fun _ => (exp_pos _).le
    have mp : 0<clipLevel c k t := exp_pos _
    change (√(flat n (exp t)*(4*clipLevel c k t))*√(clipJ c k t))^2≤_
    rw [mul_pow,sq_sqrt (mul_nonneg an (by positivity)),sq_sqrt jn]
    have e : exp (-c*t)*clipLevel c k t=exp (-b*t) := by
      unfold clipLevel;rw [←exp_add];congr 1;dsimp [b];ring
    calc
      _ ≤ ((C*exp (-c*t))*(4*clipLevel c k t))*(k*c*t) := by
        gcongr
        change k*c*t-1≤_;linarith
      _ = (4*C*k*c)*(t*(exp (-c*t)*clipLevel c k t)) := by ring
      _ = _ := by rw [e]
  have root := (continuous_sqrt.tendsto _).comp sq
  simp only [sqrt_zero,Function.comp_def,Real.sqrt_sq_eq_abs] at root
  apply root.congr
  intro t;apply abs_of_nonneg (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))

theorem lower_trial_limits {n : ℕ} (np : 0<n) {k : ℝ} (k0 : 0<k) (k1 : k<1) :
    ∃ v : ℝ → ℝ,Tendsto v atTop (𝓝 (k*((n:ℝ)/2))) ∧
      ∀ᶠ t in atTop,v t≤threshold n (exp t)/t := by
  let c : ℝ := n/2
  have cp : 0<c := by dsimp [c];positivity
  let J := clipJ c k
  let v t := (J t/t)/(1+adjustedError n k t)^2
  have jlarge : Tendsto J atTop atTop  := by
    apply tendsto_atTop.2;intro b
    filter_upwards [eventually_ge_atTop ((b+1)/(k*c))] with t ht
    change b≤k*c*t-1
    have := (div_le_iff₀ (mul_pos k0 cp)).mp ht;linarith
  have jlim : Tendsto (fun t : ℝ => J t/t) atTop (𝓝 (k*c)) := by
    have inv : Tendsto (fun t : ℝ => 1/t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have f := (tendsto_const_nhds (x:=k*c)).sub inv
    simp only [sub_zero] at f
    apply f.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    change k*c-1/t=(k*c*t-1)/t;field_simp [ht.ne']
  have den := ((tendsto_const_nhds (x:=(1:ℝ))).add (scaled_clipped_error np k0 k1)).pow 2
  simp only [add_zero,one_pow] at den
  have vl := jlim.div den (by norm_num)
  simp only [div_one] at vl
  refine ⟨v,vl,?_⟩
  obtain ⟨_,_,upper⟩ := upper_trial_limits (n:=n) np (k:=2) (by norm_num)
  filter_upwards [jlarge.eventually_gt_atTop 0,upper,eventually_gt_atTop (0:ℝ)] with t jp ex ht
  let M := clipLevel c k t
  have lm : log M=k*c*t := log_exp _
  have hm : 1≤M := (one_le_exp_iff.mpr (mul_pos (mul_pos k0 cp) ht).le)
  have hl : 1<log M := by rw [lm];exact sub_pos.mp jp
  have lower := all_trials_lower (exp_pos t) ex.1 M hm hl
  rw [lm] at lower
  have id : (√(flat n (exp t)*(4*M))+(√(k*c*t-1))⁻¹)⁻¹^2/t=v t := by
    let x := √(flat n (exp t)*(4*M))
    let s := √(J t)
    have sn : s≠0 := (sqrt_pos.mpr jp).ne'
    have xn : 0≤x := sqrt_nonneg _
    have sp : 0≤s := sqrt_nonneg _
    have den : 0<1+x*s := by positivity
    have h : x+s⁻¹=(1+x*s)/s := by field_simp [sn];ring
    change (x+s⁻¹)⁻¹^2/t=(J t/t)/(1+x*s)^2
    rw [h,inv_div,div_pow,show s^2=J t from sq_sqrt jp.le];ring
  rw [←id]
  exact div_le_div_of_nonneg_right lower ht.le

/-- The leading logarithmic threshold for the actual spherical exponential
interaction and the Kullback–Leibler variational problem. -/
theorem leading_threshold {n : ℕ} (np : 0<n) :
    Tendsto (fun β : ℝ => threshold n β/log β) atTop (𝓝 ((n:ℝ)/2)) := by
  let c : ℝ := n/2
  have cp : 0<c := by dsimp [c];positivity
  have main : Tendsto (fun t : ℝ => threshold n (exp t)/t) atTop (𝓝 c) := by
    apply tendsto_order.mpr;constructor
    · intro a ac
      let k := (max 0 a/c+1)/2
      have km : max 0 a<c := max_lt cp ac
      have kp : 0<k := by dsimp [k];positivity
      have k1 : k<1 := by dsimp [k];have := (div_lt_one cp).mpr km;linarith
      have low : a<k*c := by
        dsimp [k];field_simp [cp.ne'];linarith [le_max_right 0 a]
      obtain ⟨v,lim,bd⟩ := lower_trial_limits np kp k1
      filter_upwards [bd,lim.eventually (eventually_gt_nhds low)] with t h g;exact g.trans_le h
    · intro b cb
      let k := (b/c+1)/2
      have k1 : 1<k := by dsimp [k];have := (one_lt_div cp).mpr cb;linarith
      have high : k*c<b := by dsimp [k];field_simp [cp.ne'];linarith
      obtain ⟨u,lim,bd⟩ := upper_trial_limits np k1
      filter_upwards [bd,lim.eventually (eventually_lt_nhds high)] with t h g;exact h.2.trans_lt g
  apply (main.comp tendsto_log_atTop).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx;change threshold n (exp (log x))/log x=_;rw [exp_log hx]

end ColdAttention
end

section
namespace ColdAttention
open MeasureTheory Real SphericalEntropy Filter Set
open scoped Topology RealInnerProductSpace

def Coexist {n : ℕ} (β : ℝ) (μ : Measure (Sphere n)) := eligible μ ∧ H μ=threshold n β*gap β μ

theorem gap_upper {n : ℕ} {β : ℝ} (b : 0≤β) {μ : Measure (Sphere n)} (ad : eligible μ) : gap β μ≤1 := by
  letI := ad.1
  have up := integral_mono ((potential_cont β μ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (integrable_const (μ:=μ) (1:ℝ)) (potential_le_one b μ)
  have f : 0≤flat n β := integral_nonneg fun _ => (exp_pos _).le
  simp only [integral_const,probReal_univ,one_smul] at up
  change (∫ x,potential β μ x ∂μ)-flat n β≤1;linarith

theorem scaled_threshold {n : ℕ} (np : 0<n) :
    Tendsto (fun t : ℝ => threshold n (exp t)/t) atTop (𝓝 ((n:ℝ)/2)) := by
  simpa only [Function.comp_def,log_exp] using (leading_threshold np).comp tendsto_exp_atTop

theorem clip_ratio {n : ℕ} (np : 0<n) {k : ℝ} :
    Tendsto (fun t : ℝ => clipJ (n/2) k t/threshold n (exp t)) atTop (𝓝 k) := by
  let c : ℝ := n/2
  have cp : 0<c := by dsimp [c];positivity
  have inv : Tendsto (fun t : ℝ => 1/t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have seq := ((tendsto_const_nhds (x:=k*c)).sub inv).div (scaled_threshold np) cp.ne'
  have e : (k*c-0)/c=k := by rw [sub_zero,mul_div_cancel_right₀ k cp.ne']
  rw [e] at seq
  apply seq.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  change (k*c-1/t)/(threshold n (exp t)/t)=(k*c*t-1)/threshold n (exp t)
  field_simp [ht.ne']

theorem coex_gap {n : ℕ} (np : 0<n) {X : Type*} {l : Filter X} (β : X → ℝ) (μ : X → Measure (Sphere n))
    (large : Tendsto β l atTop) (eq : ∀ᶠ x in l,Coexist (β x) (μ x)) :
    Tendsto (fun x => gap (β x) (μ x)) l (𝓝 1) := by
  let c : ℝ := n/2
  have cp : 0<c := by dsimp [c];positivity
  let t x := log (β x)
  have time : Tendsto t l atTop := tendsto_log_atTop.comp large
  have be : ∀ᶠ x in l,exp (t x)=β x := (large.eventually_gt_atTop 0).mono fun x hx => exp_log hx
  apply tendsto_order.mpr;constructor
  · intro z z1
    let k := (1+√(max 0 z))/2
    have root : √(max 0 z)<1 := by simpa only [sqrt_one] using sqrt_lt_sqrt (le_max_left 0 z) (max_lt zero_lt_one z1)
    have k0 : 0<k := by dsimp [k];positivity
    have k1 : k<1 := by dsimp [k];linarith
    have zk : z<k^2 := by
      have low : √(max 0 z)<k := by dsimp [k];linarith
      have sq := pow_lt_pow_left₀ low (sqrt_nonneg _) (by decide : (2:ℕ)≠0)
      rw [sq_sqrt (le_max_left _ _)] at sq;exact (le_max_right _ _).trans_lt sq
    let A x := threshold n (exp (t x))
    let J x := clipJ c k (t x)
    let eps x := clippedError n k (t x)
    have ratio : Tendsto (fun x => J x/A x) l (𝓝 k) := (clip_ratio np).comp time
    have ps : ∀ᶠ x in l,0<J x/A x := ratio.eventually (eventually_gt_nhds k0)
    have adj : Tendsto (fun x => eps x*√(J x)) l (𝓝 0) := (scaled_clipped_error np k0 k1).comp time
    have elim := adj.div ((continuous_sqrt.tendsto _).comp ratio) (sqrt_pos.mpr k0).ne'
    rw [zero_div] at elim
    have er : Tendsto (fun x => eps x*√(A x)) l (𝓝 0) := by
      apply elim.congr'
      filter_upwards [eq,be,large.eventually_gt_atTop 0,ps] with x hx comm b pos
      have d := gap_pos b hx.1
      have ap : 0<A x := by change 0<threshold n (exp (t x));rw [comm];exact pos_of_mul_pos_left (hx.2 ▸ H_pos hx.1) d.le
      have jp : 0<J x := (div_pos_iff_of_pos_right ap).mp pos
      change eps x*√(J x)/√(J x/A x)=eps x*√(A x)
      rw [sqrt_div jp.le];field_simp [(sqrt_pos.mpr ap).ne',(sqrt_pos.mpr jp).ne']
    have ulim := (((tendsto_const_nhds (x:=(1:ℝ))).sub er).mul ratio).pow 2
    simp only [sub_zero,one_mul] at ulim
    filter_upwards [eq,be,large.eventually_gt_atTop 0,ps,er.eventually (eventually_lt_nhds zero_lt_one),
        ulim.eventually (eventually_gt_nhds zk)] with x hx comm b pos sm low
    have dp := gap_pos b hx.1
    have ap : 0<A x := by change 0<threshold n (exp (t x));rw [comm];exact pos_of_mul_pos_left (hx.2 ▸ H_pos hx.1) dp.le
    have jp : 0<J x := (div_pos_iff_of_pos_right ap).mp pos
    let M := clipLevel c k (t x)
    have lm : log M=k*c*t x := log_exp _
    have hl : 1<log M := by rw [lm];exact sub_pos.mp jp
    have hm : 1≤M := one_le_exp_iff.mpr (by linarith [sub_pos.mp jp])
    have v := truncation_law b _ hx.1 M hm hl
    have ce := coexistence_mass ap dp jp (h:=tailMass (μ x) M) (e:=eps x) (by simpa [A,comm] using hx.2)
      (by simpa [J,clipJ,lm] using v.2.2.2) (by simpa [eps,clippedError,M,comm] using v.1) (sub_nonneg.mpr sm.le)
    apply low.trans_le;convert ce.2 using 1;ring
  · intro z j
    filter_upwards [eq,large.eventually_gt_atTop 0] with x hx pos
    exact (gap_upper pos.le hx.1).trans_lt j

theorem coex_energy {n : ℕ} (np : 0<n) {X : Type*} {l : Filter X} (β : X → ℝ) (μ : X → Measure (Sphere n))
    (large : Tendsto β l atTop) (eq : ∀ᶠ x in l,Coexist (β x) (μ x)) :
    Tendsto (fun x => energy (β x) (μ x)) l (𝓝 1) := by
  have flatLim := (flat_to_zero n np).comp (tendsto_log_atTop.comp large)
  have f : Tendsto (fun x => flat n (β x)) l (𝓝 0) := flatLim.congr' ((large.eventually_gt_atTop 0).mono (fun x hx => by dsimp [Function.comp_def];rw [exp_log hx]))
  have lim := (coex_gap np β μ large eq).add f
  simpa only [gap,sub_add_cancel,add_zero] using lim

end ColdAttention
end

section
namespace ColdAttention
open MeasureTheory Filter Real SphericalEntropy Set
open scoped Topology RealInnerProductSpace

theorem kernel_chord {n : ℕ} (β : ℝ) (x y : Sphere n) : k β x y=exp (-β*dist x y^2/2) := by
  rw [k_formula]
  have v : dist x y^2=2-2*⟪x.val,y.val⟫ := by
    rw [Subtype.dist_eq,dist_eq_norm,norm_sub_sq_real,sphere_norm,sphere_norm];ring
  rw [v];congr 1;ring

theorem tail_potential {n : ℕ} {β : ℝ} (b : 0<β) (μ : Measure (Sphere n)) [IsProbabilityMeasure μ]
    (p : Sphere n) {δ : ℝ} (de : 0<δ) :
    μ.real {x | δ≤√β*dist p x}*(1-exp (-(δ^2)/2))≤1-potential β μ p := by
  let S := {x : Sphere n | δ≤√β*dist p x}
  have sm : MeasurableSet S := measurableSet_le measurable_const (by fun_prop)
  have c : 0<1-exp (-(δ^2)/2) := sub_pos.mpr (exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_pos de]))
  have pt (x : Sphere n) : S.indicator (fun _ => 1-exp (-(δ^2)/2)) x≤1-k β p x := by
    by_cases h : x∈S
    · rw [Set.indicator_of_mem h,kernel_chord]
      apply sub_le_sub_left;apply exp_le_exp.mpr
      have sq := pow_le_pow_left₀ de.le h 2
      rw [mul_pow,sq_sqrt b.le] at sq;linarith
    · rw [Set.indicator_of_notMem h];exact sub_nonneg.mpr (kernel_le_one b.le _ _)
  have hi : Integrable (k β p) μ := ((k_cont β).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e := integral_mono ((integrable_const (μ:=μ) _).indicator sm) ((integrable_const (1:ℝ)).sub hi) pt
  change (∫ x,S.indicator (fun _ => 1-exp (-(δ^2)/2)) x ∂μ)≤∫ x,1-k β p x ∂μ at e
  rw [integral_indicator sm,integral_const,integral_sub (integrable_const _) hi] at e
  simpa [potential,S] using e

/-- All nonuniform coexistence minimizers concentrate in a cap of radius
o(β⁻¹/²) centered at any global maximum of their actual potential. -/
theorem cluster_at_max {n : ℕ} (np : 0<n) {X : Type*} {l : Filter X} (β : X → ℝ)
    (μ : X → Measure (Sphere n)) (p : X → Sphere n) (large : Tendsto β l atTop)
    (coex : ∀ᶠ x in l,Coexist (β x) (μ x))
    (maximal : ∀ᶠ x in l,energy (β x) (μ x)≤potential (β x) (μ x) (p x))
    {δ : ℝ} (de : 0<δ) :
    Tendsto (fun x => (μ x).real {y | δ≤√(β x)*dist (p x) y}) l (𝓝 0) := by
  have jp : 0<1-exp (-(δ^2)/2) := sub_pos.mpr (exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_pos de]))
  have bound := ((tendsto_const_nhds (x:=(1:ℝ))).sub (coex_energy np β μ large coex)).div_const (1-exp (-(δ^2)/2))
  simp only [sub_self,zero_div] at bound
  apply squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) _ bound
  filter_upwards [large.eventually_gt_atTop 0,coex,maximal] with x bp ad m
  letI := ad.1.1
  apply (le_div_iff₀ jp).mpr
  exact (tail_potential bp (μ x) (p x) de).trans (sub_le_sub_left m 1)

end ColdAttention
end
