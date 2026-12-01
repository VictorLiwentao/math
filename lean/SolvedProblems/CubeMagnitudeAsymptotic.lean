module
public import SolvedProblems.CubeMagnitudeFace
public import SolvedProblems.CubeMagnitudeSandwich
public import SolvedProblems.BoxFourierTests
@[expose] public section
noncomputable section
namespace CubeMagnitude
open Set MeasureTheory Real Filter FirstMagnitude
open scoped FourierTransform Topology
theorem schwartz_bound : finiteFourierBound := by
  intro S f h r hr
  simpa only [spectral,weight,BoxFourier.C_four,show (((4:ℕ):ℝ)+1)/2=(5:ℝ)/2 by norm_num] using
    BoxFourier.schwartz_ratio_upper (d := 4) f h hr

/-- The finite-test magnitude of the Euclidean four-cube has leading coefficient
its volume divided by 4! times the volume of the Euclidean unit four-ball. -/
theorem unitCube_limit :
    Tendsto (fun t : ℝ => magnitude unitCube t/t^4) atTop (𝓝 (1/(12*π^2))) :=
  unitCube_limit_of_fourier_bound schwartz_bound

/-- The actual common face of the two five-dimensional boxes has the same leading coefficient. -/
theorem common_face_limit :
    Tendsto (fun t : ℝ => magnitude (prism (-1) 0 ∩ prism 0 1) t/t^4) atTop (𝓝 (1/(12*π^2))) := by
  simpa only [common_face_magnitude] using unitCube_limit
end CubeMagnitude
