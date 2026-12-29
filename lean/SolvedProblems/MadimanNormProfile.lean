module

public import SolvedProblems.MadimanFiniteProjection
public import Mathlib.Analysis.Convex.StrictConvexSpace

/-! Convexity and strict midpoint separation for the profile of a normed plane. -/

@[expose] public section
noncomputable section
namespace RectangleMagnitude
open Real
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def norm_profile (e f : E) (v : ℝ) := ‖e + v • f‖

theorem profile_convex (e f : E) : ConvexOn ℝ Set.univ (norm_profile e f) := by
  refine ⟨convex_univ ..,?_⟩
  intro x _ y _ a b ha hb hab
  have h := norm_add_le (a • (e + x • f)) (b • (e + y • f))
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb,
    smul_add,smul_add,add_add_add_comm,← add_smul,hab,one_smul,
    smul_smul,smul_smul,← add_smul] at h
  exact h

theorem profile_lip (e f : E) (hf : ‖f‖=1) (x y : ℝ) :
    |norm_profile e f x - norm_profile e f y| ≤ |x-y| := by
  apply (abs_norm_sub_norm_le _ _).trans
  rw [add_sub_add_left_eq_sub,← sub_smul,norm_smul,hf,mul_one,Real.norm_eq_abs]

theorem profile_sym (e f : E) (hf : ‖f‖=1) (R : ℝ) (hR : 0≤R) :
    2*R ≤ norm_profile e f R + norm_profile e f (-R) := by
  have h := norm_sub_le (e + R • f) (e + (-R) • f)
  rw [add_sub_add_left_eq_sub,← sub_smul,norm_smul,hf,mul_one,Real.norm_of_nonneg (by linarith),
    show R - -R = 2*R by ring] at h
  exact h

theorem profile_positive (e f : E) (hi : LinearIndependent ℝ ![e,f]) (x : ℝ) :
    0<norm_profile e f x := by
  apply norm_pos_iff.mpr
  intro h
  have z := LinearIndependent.pair_iff.mp hi 1 x (by simpa using h)
  exact one_ne_zero z.1

variable [StrictConvexSpace ℝ E]

theorem profile_midpoint (e f : E) (hi : LinearIndependent ℝ ![e,f]) (x y : ℝ) (hne : x ≠ y) :
    2 * norm_profile e f ((x+y)/2) < norm_profile e f x + norm_profile e f y := by
  have h : ¬ SameRay ℝ (e + x • f) (e + y • f) := by
    rw [sameRay_iff_norm_smul_eq]
    intro h
    simp only [smul_add,smul_smul] at h
    obtain ⟨h₁,h₂⟩ := hi.eq_of_pair h
    rw [← h₁] at h₂
    exact hne (mul_left_cancel₀ (profile_positive e f hi x).ne' h₂.symm)
  have D := norm_add_lt_of_not_sameRay h
  have Eq : e + x • f + (e + y • f) = (2:ℝ) • (e + ((x+y)/2) • f) := by
    rw [add_add_add_comm,← add_smul,smul_add,smul_smul,show (2:ℝ)*((x+y)/2)=x+y by ring,two_smul]
  rw [Eq,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2)] at D
  exact D

theorem norm_properties (e f : E) (he : ‖e‖=1) (hf : ‖f‖=1) (hi : LinearIndependent ℝ ![e,f]) :
    ConvexOn ℝ Set.univ (norm_profile e f) ∧
    (∀ x y : ℝ, |norm_profile e f x - norm_profile e f y| ≤ |x-y|) ∧
    (∀ R : ℝ, 0≤R → 2*R ≤ norm_profile e f R + norm_profile e f (-R)) ∧
    (∀ x y : ℝ, x ≠ y → 2 * norm_profile e f ((x+y)/2) < norm_profile e f x + norm_profile e f y) ∧
    norm_profile e f 0 = 1 :=
  ⟨profile_convex e f,profile_lip e f hf,profile_sym e f hf,profile_midpoint e f hi,by simp [norm_profile,he]⟩

end RectangleMagnitude
