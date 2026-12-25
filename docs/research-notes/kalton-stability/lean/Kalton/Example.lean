module

public import Kalton.Embedding
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # A separable reflexive space realizing the obstruction

An equivalent Hilbert norm is implemented as a graph in a product with
a space of bounded sequences. This avoids transporting normed space
structures. The graph norm is the maximum of the Hilbert norm and the
supremum of the absolute linear tests below.
-/

@[expose] public section

noncomputable section

open Filter Topology NormedSpace TopologicalSpace ENNReal

namespace Kalton.Sharp

abbrev H : Type := ↥(lp (fun _ : ℕ => ℝ) 2)
abbrev A : Type := ↥(lp (fun _ : ℕ × ℕ => ℝ) ∞)

lemma sep_H : SeparableSpace H := by
  let B : HilbertBasis ℕ ℝ H := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ H)
  have hc : IsSeparable (closure (↑(Submodule.span ℝ (Set.range B)) : Set H)) :=
    (Set.countable_range B).isSeparable.span.closure
  change IsSeparable (↑(Submodule.span ℝ (Set.range B)).topologicalClosure : Set H) at hc
  rw [B.dense_span] at hc
  exact isSeparable_univ_iff.mp hc

lemma ref_H : Reflexive H := by
  let J : H ≃L[ℝ] Dual H := (InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv
  intro G
  obtain ⟨x, hx⟩ := J.surjective (G.comp J.toContinuousLinearMap)
  refine ⟨x, ?_⟩
  apply ContinuousLinearMap.ext
  intro f
  obtain ⟨y, rfl⟩ := J.surjective f
  change J y x = G (J y)
  have hxy : J x y = G (J y) := by rw [hx]; rfl
  exact (real_inner_comm x y).trans hxy

lemma ref_of_equiv {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (T : H ≃L[ℝ] X) :
    Reflexive X := by
  intro G
  let P : Dual H →L[ℝ] Dual X := T.symm.toContinuousLinearMap.precomp ℝ
  obtain ⟨x, hx⟩ := ref_H (G.comp P)
  refine ⟨T x, ?_⟩
  apply ContinuousLinearMap.ext
  intro f
  let h : Dual H := f.comp T.toContinuousLinearMap
  have he : P h = f := by
    apply ContinuousLinearMap.ext
    intro y
    change f (T (T.symm y)) = f y
    rw [T.apply_symm_apply]
  change f (T x) = G f
  exact calc
    _ = (inclusionInDoubleDual ℝ H x) h := rfl
    _ = G (P h) := by rw [hx]; rfl
    _ = G f := by rw [he]

def score (x : H) (p : ℕ × ℕ) : ℝ :=
  if p.1 < p.2 then 3 * (x 0 + 2 * x (2*p.1+1) - 2 * x (2*p.2+2)) else 0

lemma score_bound (x : H) (p : ℕ × ℕ) : ‖score x p‖ ≤ 15 * ‖x‖ := by
  have hx (n : ℕ) : |x n| ≤ ‖x‖ := by
    rw [← Real.norm_eq_abs]
    exact lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x n
  unfold score
  split
  · rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [abs_le.mp (hx 0), abs_le.mp (hx (2*p.1+1)),
      abs_le.mp (hx (2*p.2+2))]
  · rw [norm_zero]
    positivity

def testMap : H →ₗ[ℝ] A where
  toFun x := ⟨score x, memℓp_infty ⟨15 * ‖x‖, by
    rintro _ ⟨p, rfl⟩
    exact score_bound x p⟩⟩
  map_add' x y := by
    apply lp.ext
    funext p
    change score (x+y) p = score x p + score y p
    simp only [score, lp.coeFn_add, Pi.add_apply]
    split <;> ring
  map_smul' r x := by
    apply lp.ext
    funext p
    change score (r • x) p = r * score x p
    simp only [score, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    split <;> ring

def graph : H →ₗ[ℝ] H × A := LinearMap.prod LinearMap.id testMap

abbrev Space : Type := ↥graph.range

def linear : H ≃ₗ[ℝ] Space :=
  LinearEquiv.ofInjective graph (fun _ _ h => congrArg Prod.fst h)

lemma linear_norm (x : H) : ‖linear x‖ = max ‖x‖ ‖testMap x‖ := rfl

def iso : H ≃L[ℝ] Space :=
  linear.toContinuousLinearEquivOfBounds 15 1
    (by
      intro x
      rw [linear_norm]
      apply max_le
      · linarith [norm_nonneg x]
      · exact lp.norm_le_of_forall_le (by positivity) (score_bound x))
    (by
      intro y
      obtain ⟨x, rfl⟩ := linear.surjective y
      rw [linear.symm_apply_apply, linear_norm, one_mul]
      exact le_max_left _ _)

lemma sep_space : SeparableSpace Space := by
  let : SeparableSpace H := sep_H
  exact iso.surjective.denseRange.separableSpace iso.continuous

lemma complete_space : CompleteSpace Space := by
  let T : H ≃ᵤ Space := ⟨iso.toEquiv, iso.toContinuousLinearMap.uniformContinuous,
    iso.symm.toContinuousLinearMap.uniformContinuous⟩
  exact T.completeSpace_iff.mp inferInstance

lemma ref_space : Reflexive Space := ref_of_equiv iso

lemma norm_le {x : H} {r : ℝ} (hx : ‖x‖ ≤ r) (ht : ∀ p, |score x p| ≤ r) : ‖iso x‖ ≤ r := by
  change ‖linear x‖ ≤ r
  rw [linear_norm]
  refine max_le hx (lp.norm_le_of_forall_le ((norm_nonneg x).trans hx) (fun p => ?_))
  rw [Real.norm_eq_abs]
  exact ht p

lemma le_norm (x : H) (p : ℕ × ℕ) : |score x p| ≤ ‖iso x‖ := by
  change ‖(testMap x) p‖ ≤ ‖linear x‖
  rw [linear_norm]
  exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (testMap x) p).trans (le_max_right _ _)

end Kalton.Sharp

