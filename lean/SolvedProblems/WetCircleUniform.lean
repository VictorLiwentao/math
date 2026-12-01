module
public import SolvedProblems.WetHullTwoCircles
@[expose] public section
noncomputable section
namespace WetHull.TwoCircles
open MeasureTheory Set
open scoped Pointwise ENNReal
open Shell (Plane Sphere Ray angular surface)
def rotate (U : Plane ≃ₗᵢ[ℝ] Plane) (v : Sphere) : Sphere :=
  ⟨U v,by simpa using Shell.unit v⟩
theorem rotate_meas (U : Plane ≃ₗᵢ[ℝ] Plane) : Measurable (rotate U) := by unfold rotate;fun_prop
def cone (A : Set Sphere) : Set Plane := Ioo (0:ℝ) 1 • ((↑) '' A : Set Plane)
theorem rotated_cone (U : Plane ≃ₗᵢ[ℝ] Plane) (A : Set Sphere) :
    cone ((rotate U) ⁻¹' A)=U ⁻¹' cone A := by
  ext x
  constructor
  · rintro ⟨r,hr,_,⟨v,hv,rfl⟩,rfl⟩
    change U (r • (v:Plane))∈cone A
    rw [map_smul]
    exact ⟨r,hr,_,⟨rotate U v,hv,rfl⟩,rfl⟩
  · rintro ⟨r,hr,_,⟨v,hv,rfl⟩,eq⟩
    let w := rotate U.symm v
    have h : rotate U w=v := Subtype.ext (U.apply_symm_apply v)
    refine ⟨r,hr,_,⟨w,by simpa [h] using hv,rfl⟩,?_⟩
    apply U.injective;rw [map_smul]
    exact (show U (w:Plane)=(v:Plane) from U.apply_symm_apply v) ▸ eq
theorem angular_invariant (U : Plane ≃ₗᵢ[ℝ] Plane) : Measure.map (rotate U) angular=angular := by
  ext A ha
  rw [Measure.map_apply (rotate_meas U) ha,Shell.angular,Measure.smul_apply,Measure.smul_apply]
  congr 1
  rw [Shell.surface,Measure.toSphere_apply' _ ((rotate_meas U) ha),Measure.toSphere_apply' _ ha]
  congr 1
  change volume (cone ((rotate U) ⁻¹' A))=volume (cone A)
  rw [rotated_cone]
  exact U.measurePreserving.measure_preimage_emb U.toHomeomorph.measurableEmbedding (cone A)
theorem uniform_circle (r : Ray) (U : Plane ≃ₗᵢ[ℝ] Plane) : (circle r).map U=circle r := by
  let F := fun v : Sphere => (r:ℝ) • (v:Plane)
  have meas : Measurable F := by unfold F;fun_prop
  change (angular.map F).map U=angular.map F
  calc
    _ = angular.map (U ∘ F) := Measure.map_map U.continuous.measurable meas
    _ = angular.map (F ∘ rotate U) := by congr 1;funext v;exact U.map_smul _ _
    _ = (angular.map (rotate U)).map F := (Measure.map_map meas (rotate_meas U)).symm
    _ = _ := by rw [angular_invariant]
end WetHull.TwoCircles
