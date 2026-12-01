module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.Free

/-! Finite-dimensional determinant maximization and Gaussian coordinate reflections supply
arbitrarily large Gaussian mean-to-operator-norm ratios in every infinite-dimensional
real normed space. -/

@[expose] public section
noncomputable section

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
