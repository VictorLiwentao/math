import DMM.AnalyticConic
import DMM.TorsionCurve
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Passing from the residual fiber to the compact-curve lower test.
The required distinct rays follow from the explicit diagonal lift theorem. -/
noncomputable section
namespace DMM
open Function Set InnerProductSpace

def rayLift (x : P3 ℂ) : V4 := WithLp.toLp 2 x.rep

lemma rayLift_nonzero (x : P3 ℂ) : rayLift x ≠ 0 :=
  fun e => x.rep_nonzero (congrArg WithLp.ofLp e)

lemma separate_projective {x y : P3 ℂ} (h : y ≠ x) (c : ℂ) :
    rayLift y ≠ c • rayLift x := by
  intro e
  have ve : c • x.rep = y.rep := congrArg WithLp.ofLp e.symm
  have eq := (Projectivization.mk_eq_mk_iff' ℂ _ _ y.rep_nonzero x.rep_nonzero).mpr ⟨c,ve⟩
  exact h (by simpa using eq)

/-- Every base-free fiber has two distinct rays, explicitly certified by
their different images on the diagonal. -/
theorem two_residual_rays {s : ℂ} (hs : BaseFree s) :
    ∃ x ∈ locus (onCurve s), ∃ y ∈ locus (onCurve s), ∀ c : ℂ, rayLift y ≠ c • rayLift x := by
  obtain ⟨x,hx,ex⟩ := diagonal_lift Complex.I hs 0
  obtain ⟨y,hy,ey⟩ := diagonal_lift Complex.I hs 1
  refine ⟨x,hx,y,hy,separate_projective ?_⟩
  intro e
  rw [e,ex] at ey
  exact zero_ne_one (diagonalPoint_injective _ ey)

/-- The source may be the curve itself or a compact connected
parametrization covering it. No degree or mass calculation is assumed. -/
theorem residual_green_nonharmonic {s : ℂ} (hs : BaseFree s)
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [PreconnectedSpace X]
    (π : X → P3 ℂ) (cover : range π = locus (onCurve s))
    (a : ∀ x, CurveLift (rayLift ∘ π) x) :
    ∃ x : X, ¬ HarmonicAt (fun z => greenValue (s,(a x).lift z)) 0 := by
  obtain ⟨x,hx,y,hy,hne⟩ := two_residual_rays hs
  rw [← cover] at hx hy
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  exact green_nonharmonic hs (rayLift ∘ π) (fun _ => rayLift_nonzero _)
    a (x := i) (y := j) hne

theorem explicit_green_nonharmonic
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [PreconnectedSpace X]
    (π : X → P3 ℂ) (cover : range π = locus (onCurve (0 : ℂ)))
    (a : ∀ x, CurveLift (rayLift ∘ π) x) :
    ∃ x : X, ¬ HarmonicAt (fun z => greenValue (0,(a x).lift z)) 0 :=
  residual_green_nonharmonic (basefree_zero ℂ) π cover a

end DMM
