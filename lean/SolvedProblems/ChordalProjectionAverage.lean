module

public import SolvedProblems.ChordalSphereMeasure

@[expose] public section
noncomputable section
namespace ChordalEquilibrium
open MeasureTheory Set Metric
open scoped RealInnerProductSpace
variable {ι : Type*} [Fintype ι] [Nonempty ι]

def projectionMean (z : Space ι) := ∫ u : Sphere ι,|⟪(u:Space ι),z⟫| ∂area ι

theorem mean_radial : Function.IsRadial (projectionMean (ι:=ι)) := by
  apply (Function.isRadial_iff_comp_linearIsometryEquiv _).mpr
  intro R
  funext z
  have eq := (area_invariant R).integral_comp (rotate R).toMeasurableEquiv.measurableEmbedding
    (fun u : Sphere ι => |⟪(u:Space ι),R z⟫|)
  change (∫ u : Sphere ι,|⟪(u:Space ι),R z⟫| ∂area ι)=_
  rw [←eq]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by change |⟪R _,R _⟫|=_;rw [R.inner_map_map]

theorem projectionMean_smul (c : ℝ) (z : Space ι) :
    projectionMean (c • z)=|c| *projectionMean z := by
  simp [projectionMean,real_inner_smul_right,abs_mul,integral_const_mul]

theorem projectionMean_pos (e : Sphere ι) : 0<projectionMean (e:Space ι) := by
  unfold projectionMean
  apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x:=e) (by fun_prop)
    (HasCompactSupport.of_compactSpace _) (fun _ => abs_nonneg _)
  have hn : ‖(e:Space ι)‖=1 := by simpa [Metric.mem_sphere] using e.property
  simp [real_inner_self_eq_norm_sq,hn]

/-- Euclidean norm as an average of one-dimensional projected distances
over the rotation-invariant Euclidean area measure. -/
theorem projectionMean_eq (e : Sphere ι) (z : Space ι) :
    projectionMean z=‖z‖*projectionMean (e:Space ι) := by
  have hn : ‖(e:Space ι)‖=1 := by simpa [Metric.mem_sphere] using e.property
  have eq := (mean_radial (ι:=ι)) (a:=z) (b:=‖z‖ • (e:Space ι)) (by simp [norm_smul,hn])
  simpa [projectionMean_smul] using eq

end ChordalEquilibrium
