import DMM.SheetBase
import DMM.SheetLift

namespace DMM.CM
noncomputable section
open Set Function

lemma sheet_affine (w : ScalarCover αCM βCM) (j : ℕ) :
    ∃ (φ : Toroid →+ Toroid) (a : Toroid), dynamics^[j] ∘ coverMap w = (fun z => φ z + a) := by
  refine ⟨(iterHom dynamics j).comp (torus w.lin w.lin),(iterHom dynamics j) w.shift,?_⟩
  funext z
  exact map_add (iterHom dynamics j) (torus w.lin w.lin z) w.shift

lemma sheet_surj (w : ScalarCover αCM βCM) (j : ℕ) :
    Surjective (dynamics^[j] ∘ coverMap w) := by
  have sur : Surjective dynamics := torus_surj αCM_surj βCM_surj
  exact (sur.iterate j).comp (cover_surj w)

lemma sheet_eq (w : ScalarCover αCM βCM) (j : ℕ) (t : ℂ) :
    sheets w (normalCurve t) j = (dynamics^[j] ∘ coverMap w) ⁻¹' normalCurve t := by
  rw [preimage_comp]
  rfl

variable [TopologicalSpace (EP ℂ)] {F : Set (Set Toroid)} {t : ℂ}

lemma sheet_point (D : TorusGeometry F) (G : SheetGeometry F t)
    (w : ScalarCover αCM βCM) (hw : Continuous w.lin) (j : ℕ) (z : Toroid) :
    (dynamics^[j] ∘ coverMap w) ⁻¹' {z} ∈ F := by
  rw [preimage_comp]
  apply D.cover _ hw
  induction j with
  | zero => exact G.point _
  | succ j ih =>
    rw [iterate_succ,preimage_comp]
    exact D.pull _ ih

lemma sheet_push (D : TorusGeometry F) (G : SheetGeometry F t)
    (w : ScalarCover αCM βCM) (hw : Continuous w.lin) (j : ℕ) (V : Set Toroid) (hV : V ∈ F) :
    (dynamics^[j] ∘ coverMap w) '' V ∈ F := by
  rw [image_comp]
  induction j with
  | zero => simpa using G.push w hw V hV
  | succ j ih =>
    rw [iterate_succ',image_comp]
    exact D.direct _ ih

end
end DMM.CM
