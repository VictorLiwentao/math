module
public import SolvedProblems.DistanceEnergyMagnitude
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
@[expose] public section
noncomputable section
namespace CubeMagnitude
open MeasureTheory Set
open scoped ENNReal
abbrev V := EuclideanSpace ℝ (Fin 4)
def cube (a b : ℝ) : Set V := {z | ∀ i, a≤z i ∧ z i≤b}
def unitCube := cube 0 1
theorem cube_preimage (a b : ℝ) : cube a b=(WithLp.ofLp : V→(Fin 4→ℝ)) ⁻¹' Icc (fun _ => a) (fun _ => b) := by
  ext z;exact ⟨fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩,fun h i => ⟨h.1 i,h.2 i⟩⟩
theorem cube_closed (a b : ℝ) : IsClosed (cube a b) := by rw [cube_preimage];exact isClosed_Icc.preimage (PiLp.continuous_ofLp ..)
theorem cube_volume (a b : ℝ) : volume (cube a b)=ENNReal.ofReal (b-a)^4 := by
  rw [cube_preimage,PiLp.volume_preserving_ofLp (Fin 4) |>.measure_preimage measurableSet_Icc.nullMeasurableSet,Real.volume_Icc_pi];simp
theorem cube_unit_mass : volume unitCube=1 := by simp [unitCube,cube_volume]
end CubeMagnitude
