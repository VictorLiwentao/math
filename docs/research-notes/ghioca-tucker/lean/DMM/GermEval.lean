import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Analysis.Complex.Basic

/-! Evaluation of complex-valued germs at the centre. -/
namespace DMM
noncomputable section
open Filter Topology
def germAt (u : ℂ) : Germ (𝓝 u) ℂ →+* ℂ where
  toFun g := Germ.liftOn g (fun f => f u) (by intro f g h; exact h.eq_of_nhds)
  map_add' a b := Germ.inductionOn₂ a b (fun _ _ => rfl)
  map_mul' a b := Germ.inductionOn₂ a b (fun _ _ => rfl)
  map_zero' := rfl
  map_one' := rfl

@[simp] lemma germAt_coe (u : ℂ) (f : ℂ → ℂ) :
    germAt u (↑f : Germ (𝓝 u) ℂ) = f u := rfl
end
end DMM
