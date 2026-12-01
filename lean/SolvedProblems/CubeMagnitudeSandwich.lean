module
public import SolvedProblems.CubeMagnitudeCutoff
public import SolvedProblems.CubeMagnitudeSpectralScaling
public import SolvedProblems.CubeMagnitudeVolumeLower
@[expose] public section
noncomputable section
namespace CubeMagnitude
open Set MeasureTheory Real Filter FirstMagnitude
open scoped SchwartzMap FourierTransform Topology
/-- A Fourier variational upper bound for every finite test, specialized to the
dimension and normalization of the four-dimensional cube. -/
def finiteFourierBound : Prop := ∀ (S : Set V) (f : SchwartzMap V ℂ),
  (∀ x∈S,f x=1) → ∀ r∈ratios S 1,r ≤ spectral f/(12*π^2)

theorem upper_from_test (h : finiteFourierBound) {f : SchwartzMap V ℂ} (h1 : ∀ x∈unitCube,f x=1)
    {t : ℝ} (ht : 0<t) : BddAbove (ratios unitCube t) ∧
    magnitude unitCube t/t^4≤scaledSpectral f t/(12*π^2) := by
  have bound (r : ℝ) (hr : r∈ratios unitCube t) : r≤spectral (stretch f ht.ne')/(12*π^2) := by
    apply h ((t • ·) '' unitCube) (stretch f ht.ne') _ r (ratios_stretch ht hr)
    rintro _ ⟨x,hx,rfl⟩
    simpa [stretch_apply,smul_smul,ht.ne'] using h1 x hx
  refine ⟨⟨_,bound⟩,?_⟩
  have M := csSup_le (show (ratios unitCube t).Nonempty from ⟨0,Or.inl rfl⟩) (fun r hr => bound r hr)
  rw [stretch_spectral f ht] at M
  apply (div_le_iff₀ (show 0<t^4 by positivity)).mpr
  exact M.trans_eq (by ring)

theorem unitCube_limit_of_fourier_bound (h : finiteFourierBound) :
    Tendsto (fun t : ℝ => magnitude unitCube t/t^4) atTop (𝓝 (1/(12*π^2))) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨f,h1,_⟩ := cutoff (show (0:ℝ)<1 by norm_num)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact ha.trans_le (volume_lower ht (upper_from_test h h1 ht).1)
  · intro b hb
    let A (δ : ℝ) := (1+2*δ)^4/(12*π^2)
    have a0 : A 0=1/(12*π^2) := by simp [A]
    have hA : Continuous A := by unfold A;fun_prop
    have near := hA.continuousAt.eventually_lt (g := fun _ => b) continuousAt_const (a0 ▸ hb)
    obtain ⟨ε,hε,sub⟩ := Metric.eventually_nhds_iff.mp near
    let δ := ε/2
    have hp : 0<δ := by dsimp [δ];positivity
    have hδ : A δ<b := sub (by rw [Real.dist_eq,sub_zero,abs_of_pos hp];dsimp [δ];linarith)
    obtain ⟨f,h1,q⟩ := cutoff hp
    have lim := (scaledSpectral_limit f).div_const (12*π^2)
    have B : (∫ x,‖f x‖^2)/(12*π^2)<b := (div_le_div_of_nonneg_right q (by positivity)).trans_lt hδ
    filter_upwards [lim.eventually_lt_const B,eventually_gt_atTop (0:ℝ)] with t lt ht
    exact (upper_from_test h h1 ht).2.trans_lt lt
end CubeMagnitude
