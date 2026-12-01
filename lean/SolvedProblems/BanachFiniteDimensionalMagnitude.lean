module
public import SolvedProblems.BanachFiniteCoordinateBound
public import SolvedProblems.BanachBochner
public import SolvedProblems.BanachCauchyMoments
public import SolvedProblems.BanachSpectralCutBound
@[expose] public section
noncomputable section
namespace BanachMagnitude
open Set MeasureTheory Finset Real
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {d : ℕ}

def powerProjectionsOfNorm (e : SpectralSpace d ≃L[ℝ] X)
    (ν : Measure (SpectralSpace d)) [IsProbabilityMeasure ν]
    (ch : ∀ z,charFun ν z=(exp (-‖e z‖):ℂ)) : PowerProjections ν (fun z => ‖e z‖) := by
  have hom (t : ℝ) (z : SpectralSpace d) : ‖e (t • z)‖=|t| * ‖e z‖ := by simp [norm_smul,Real.norm_eq_abs]
  have M := projection_moment ν (fun x => ‖e x‖) (fun _ => norm_nonneg _) hom ch
  exact ⟨fun _ => norm_nonneg _,cauchyMoment,
    fun {_p} p0 p1 => cauchy_moment_pos p0.le p1,
    fun x {_p} p0 p1 => (M x p0.le p1).1,fun x {_p} p0 p1 => (M x p0.le p1).2⟩

/-- In finite dimensions, every bounded subset of a real space of negative type has
bounded positive reciprocal finite-test energies, at every nonnegative distance scale. -/
theorem finite_dimensional_bounded_magnitude [FiniteDimensional ℝ X] (hn : distanceNegative X)
    {K : Set X} (hK : Bornology.IsBounded K) {t : ℝ} (ht : 0≤t) :
    BddAbove (ratios K t) := by
  let e : SpectralSpace (Module.finrank ℝ X) ≃L[ℝ] X := (toEuclidean : X ≃L[ℝ] _).symm
  obtain ⟨ν,hν,ch⟩ := spectral_probability e hn
  let : IsProbabilityMeasure ν := hν
  let m := powerProjectionsOfNorm e ν ch
  exact ratios_bdd_of_coordinate_energy e m.coordinateBudget
    (fun R hR x hx a => m.bounded_signed_energy R hR x hx a) hK ht

theorem finite_dimensional_compact_magnitude [FiniteDimensional ℝ X] (hn : distanceNegative X)
    {K : Set X} (hK : IsCompact K) {t : ℝ} (ht : 0<t) : BddAbove (ratios K t) :=
  finite_dimensional_bounded_magnitude hn hK.isBounded ht.le

end BanachMagnitude
