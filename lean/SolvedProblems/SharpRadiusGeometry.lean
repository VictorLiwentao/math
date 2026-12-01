module

public import SolvedProblems.SharpRadiusDirectional
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section
noncomputable section
namespace IsotropicRadius
open Set MeasureTheory Function Real
open scoped RealInnerProductSpace
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

theorem directional_moment {n : ℕ} {K : Set (Space (n+1))} (ck : IsCompact K) (cv : Convex ℝ K) (sym : ∀ x∈K,-x∈K)
    {u : Space (n+1)} (unit : ‖u‖=1) {h : ℝ} (bound : ∀ x∈K, |⟪u,x⟫|≤h) :
    (∫ x in K,⟪u,x⟫^2)≤h^2/3 * volume.real K := by
  let j : Fin (n+1):=0
  let e : Space (n+1):=EuclideanSpace.single j (1:ℝ)
  let R:=(ℝ ∙ (u-e))ᗮ.reflection
  have act:R u=e := Submodule.reflection_sub (by simpa [e,unit] using unit)
  let T : Space (n+1) ≃L[ℝ] Coords (n+1) := R.toContinuousLinearEquiv.trans (PiLp.continuousLinearEquiv 2 ℝ _)
  have pres : MeasurePreserving T volume volume := (PiLp.volume_preserving_ofLp _).comp R.measurePreserving
  have apply_j (x : Space (n+1)) : (T x) j=⟪u,x⟫ := by
    rw [←R.inner_map_map,act]
    simp [T,e,EuclideanSpace.inner_single_left]
  have cp : IsCompact (T '' K) := ck.image T.continuous
  have co : Convex ℝ (T '' K) := cv.linear_image T.toLinearMap
  have sy : ∀ y∈T '' K,-y∈T '' K := by rintro _ ⟨x,hx,rfl⟩;exact ⟨-x,sym x hx,map_neg ..⟩
  have hb : ∀ y∈T '' K,|y j|≤h := by rintro _ ⟨x,hx,rfl⟩;rw [apply_j];exact bound _ hx
  have g:=coordinate_moment cp co sy j hb
  rw [pres.setIntegral_image_emb T.toHomeomorph.toMeasurableEquiv.measurableEmbedding (fun y=>(y j)^2) K] at g
  have veq:=pres.setIntegral_image_emb T.toHomeomorph.toMeasurableEquiv.measurableEmbedding (fun _=>(1:ℝ)) K
  simp only [setIntegral_const,smul_eq_mul,mul_one] at veq
  simpa only [apply_j,veq] using g

structure IsotropicDensity (d : ℕ) (f : Space d→ℝ) : Prop where
  nonneg : ∀ x,0≤f x
  measurable : Measurable f
  usc : UpperSemicontinuous f
  even : ∀ x,f (-x)=f x
  logConcave : ∀ x y, ∀ a b : ℝ, 0<a→0<b→a+b=1→(f x)^a*(f y)^b≤f (a • x+b • y)
  integrable : Integrable f
  mass : (∫ x,f x)=1
  integrableSecond : ∀ u : Space d,Integrable (fun x=>⟪u,x⟫^2 * f x)
  isotropic : ∀ u : Space d,(∫ x,⟪u,x⟫^2 * f x)=‖u‖^2

theorem IsotropicDensity.mode {d : ℕ} {f : Space d→ℝ} (hf : IsotropicDensity d f) (x : Space d) : f x≤f 0 := by
  have h:=hf.logConcave x (-x) (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
  rw [hf.even,smul_neg,add_neg_cancel] at h
  rcases (hf.nonneg x).eq_or_lt with hx|hx
  · rw [←hx];exact hf.nonneg 0
  · rwa [←Real.rpow_add hx,show (1/2:ℝ)+1/2=1 by norm_num,Real.rpow_one] at h

theorem IsotropicDensity.mode_pos {d : ℕ} {f : Space d→ℝ} (hf : IsotropicDensity d f) : 0<f 0 := by
  by_contra! h
  have zero : f=(fun _=>0) := funext fun x=>(le_trans (hf.mode x) h).antisymm (hf.nonneg x)
  have mass:=hf.mass;rw [zero] at mass;simp at mass

end IsotropicRadius
