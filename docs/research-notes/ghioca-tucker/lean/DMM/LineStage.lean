import DMM.AnalyticFactor
import DMM.BaseFree
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Smooth one-variable approximants along the invariant quadric. Their
convergence is uniform on the entire chart. After one iterate on the
family each finite-stage potential pulls back from a single chart up
to the logarithm of the change of lift. -/
noncomputable section
namespace DMM.BT
open Function Filter Topology

def lineStage (j : Side) (n : ℕ) (w : ℂ) := potential n (0,toLift (param j w))

theorem lineStage_smooth (j : Side) (n : ℕ) : ContDiff ℝ 2 (lineStage j n) := by
  have hd : Differentiable ℂ (fun z => (dyn 0)^[n] (toLift (param j z))) := by
    simp only [dyn_toLift_iter]
    apply (differentiable_piLp 2).mpr
    intro i z
    exact vector_diff (poly_iter_diff (t := fun _ => 0) (differentiableAt_const 0) (param_diff j z) n) i
  have hn (z : ℂ) : (dyn 0)^[n] (toLift (param j z)) ≠ 0 :=
    dyn_iter (basefree_zero ℂ) _ (param_ne j z) n
  have h := (hd.contDiff (n := 2)).restrict_scalars ℝ
  exact contDiff_const.mul ((h.norm ℂ hn).log (fun z => norm_ne_zero_iff.mpr (hn z)))

theorem lineStage_uniform (j : Side) :
    TendstoUniformly (lineStage j) (conicValue j) atTop := by
  have h := (canonical_rate (D := {(0:ℂ)}) isCompact_singleton
    (by rintro _ rfl; exact basefree_zero ℂ)).2
  apply tendstoUniformlyOn_univ.mp
  exact (h.comp (fun z => (0,toLift (param j z)))).mono (fun z _ => ⟨rfl,param_ne j z⟩)

theorem lineStage_tendsto (j : Side) (w : ℂ) :
    Tendsto (fun n => lineStage j n w) atTop (𝓝 (conicValue j w)) :=
  green_tendsto (basefree_zero ℂ) (param_ne j w)

theorem lineStage_eq {t : Patch → ℂ} {p : Patch → Point ℂ} {x : Patch}
    (hb : BaseFree (t x)) (_hp : vector (p x) ≠ 0) (hl : onCurve (t x) (p x))
    (j : Side) (hn : pivot j (F (t x) (p x)) ≠ 0) (n : ℕ) :
    5 * potential (n+1) (patchLift t p x) =
      Real.log ‖pivot j (F (t x) (p x))‖ + lineStage j n (coord j (F (t x) (p x))) := by
  rw [patchLift,← potential_shift,dyn_toLift]
  have e := congrArg toLift (conic_rep j (into_diagonal _ hl) hn)
  rw [scaled_toLift] at e
  rw [← e,potential_scale hb (param_ne j _) hn]
  unfold lineStage potential
  dsimp only
  rw [dyn_toLift_iter,dyn_toLift_iter,same_iterate (t x) (param_quadric j _)]

end DMM.BT
