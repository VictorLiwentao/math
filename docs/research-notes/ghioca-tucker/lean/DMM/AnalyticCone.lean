import DMM.Mixed
import DMM.Rate
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Differentiation of the actual family in homogeneous coordinates. -/
noncomputable section
namespace DMM
open Function Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def DiffLift (p : E → Point ℂ) (x : E) : Prop :=
  DifferentiableAt ℂ (fun y => (p y).x) x ∧
  DifferentiableAt ℂ (fun y => (p y).y) x ∧
  DifferentiableAt ℂ (fun y => (p y).z) x ∧
  DifferentiableAt ℂ (fun y => (p y).w) x

set_option maxHeartbeats 4800000 in
theorem quintic_diff {t : E → ℂ} {p : E → Point ℂ} {x : E}
    (ht : DifferentiableAt ℂ t x) (hp : DiffLift p x) :
    DiffLift (fun y => F (t y) (p y)) x := by
  obtain ⟨hX,hY,hZ,hW⟩ := hp
  change DiffLift (fun y => F (t y) ⟨(p y).x,(p y).y,(p y).z,(p y).w⟩) x
  dsimp only [DiffLift,F,fx,fy,fz,fw,q]
  exact ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop⟩

theorem poly_iter_diff {t : E → ℂ} {p : E → Point ℂ} {x : E}
    (ht : DifferentiableAt ℂ t x) (hp : DiffLift p x) (n : ℕ) :
    DiffLift (fun y => (F (t y))^[n] (p y)) x := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    rw [show (fun y => (F (t y))^[n+1] (p y)) =
        (fun y => F (t y) ((F (t y))^[n] (p y))) from
      funext fun _ => iterate_succ_apply' _ _ _]
    exact quintic_diff ht ih

theorem param_diff (j : Side) (x : ℂ) : DiffLift (param j) x := by
  cases j <;> dsimp only [DiffLift,param] <;>
    exact ⟨by fun_prop,by fun_prop,by fun_prop,by fun_prop⟩

theorem pivot_diff {p : E → Point ℂ} {x : E} (hp : DiffLift p x) (j : Side) :
    DifferentiableAt ℂ (fun y => pivot j (p y)) x := by
  cases j
  · exact hp.1
  · exact hp.2.2.2

theorem coord_diff {p : E → Point ℂ} {x : E} (hp : DiffLift p x) {j : Side}
    (hj : pivot j (p x) ≠ 0) : DifferentiableAt ℂ (fun y => coord j (p y)) x :=
  by
    simp only [coord, div_eq_mul_inv]
    exact hp.2.1.mul ((pivot_diff hp j).inv hj)

theorem vector_diff {p : E → Point ℂ} {x : E} (hp : DiffLift p x) (i : Fin 4) :
    DifferentiableAt ℂ (fun y => vector (p y) i) x := by
  fin_cases i
  · exact hp.1
  · exact hp.2.1
  · exact hp.2.2.1
  · exact hp.2.2.2

end DMM
