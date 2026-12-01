module

public import SolvedProblems.InformationDensityBounds
public import Mathlib.MeasureTheory.Measure.Support

@[expose] public section
noncomputable section
namespace InformationDensityLimits
open MeasureTheory Real Set Filter InformationFluctuations
open scoped ENNReal Topology

theorem density_real_set {p : ℝ→ℝ} (mp : Measurable p) (np : ∀x,0≤p x) {S : Set ℝ} (ms : MeasurableSet S) :
    (densityMeasure p).real S=∫x in S,p x := by
  rw [←setIntegral_one_eq_measureReal,densityMeasure,setIntegral_withDensity_eq_setIntegral_smul₀ mp.real_toNNReal.aemeasurable _ ms]
  simp [NNReal.smul_def,Real.coe_toNNReal,np]

variable {μ : ProbabilityMeasure ℝ} {ν : ℕ→ProbabilityMeasure ℝ} {p : ℕ→ℝ→ℝ}
  (weak : Tendsto ν atTop (𝓝 μ)) (law : ∀ n,(ν n : Measure ℝ)=densityMeasure (p n))
  (dens : ∀n,Density (p n)) (mp : ∀n,Measurable (p n))
include weak law dens mp

theorem weak_anchor {a b : ℝ} (ab : a<b) (positive : 0<(μ : Measure ℝ) (Ioo a b)) :
    ∃ m : ℝ,0<m ∧ ∀ᶠ n in atTop,∃ z∈Ioo a b,m≤p n z := by
  let T:=Ioo a b
  let h:=(μ : Measure ℝ).real T/2
  have pos : 0<(μ : Measure ℝ).real T := ENNReal.toReal_pos positive.ne' (measure_ne_top (μ : Measure ℝ) T)
  have hp : 0<h := half_pos pos
  have ll : ENNReal.ofReal h<(μ : Measure ℝ) T := by
    rw [←ENNReal.ofReal_toReal (measure_ne_top (μ : Measure ℝ) T)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by exact pos)).mpr (half_lt_self pos)
  have ev := eventually_lt_of_lt_liminf (ll.trans_le (ProbabilityMeasure.le_liminf_measure_open_of_tendsto weak isOpen_Ioo))
  refine ⟨h/(b-a),div_pos hp (sub_pos.mpr ab),?_⟩
  filter_upwards [ev] with n hn
  by_contra! small
  have lower : h<(ν n : Measure ℝ).real T := by
    simpa [Measure.real,ENNReal.toReal_ofReal hp.le] using (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top (ν n : Measure ℝ) T)).mpr hn
  rw [law,density_real_set (mp n) (dens n).nonneg isOpen_Ioo.measurableSet] at lower
  have upper := setIntegral_mono_on (dens n).integrable.integrableOn (integrableOn_const (μ:=volume) (s:=T) (measure_Ioo_lt_top.ne)) isOpen_Ioo.measurableSet (fun z hz=>(small z hz).le)
  rw [setIntegral_const,smul_eq_mul,volume_real_Ioo_of_le ab.le] at upper
  exact (not_lt_of_ge (upper.trans_eq (by field_simp))) lower

/-- Two separated intervals of positive limiting mass provide a common upper
bound, including at points that move with n. -/
theorem uniform_density_bound {a b c e : ℝ} (ab : a<b) (bc : b<c) (ce : c<e)
    (left : 0<(μ : Measure ℝ) (Ioo a b)) (right : 0<(μ : Measure ℝ) (Ioo c e)) :
    ∃ M : ℝ,0<M ∧ ∀ᶠ n in atTop,∀ x,p n x≤M := by
  obtain ⟨u,hu,eu⟩:=weak_anchor weak law dens mp ab left
  obtain ⟨v,hv,ev⟩:=weak_anchor weak law dens mp ce right
  let m:=min u v
  let δ:=(c-b)/2
  have hm : 0<m := lt_min hu hv
  have hd : 0<δ := half_pos (sub_pos.mpr bc)
  refine ⟨max m ((2/δ)^2/m),hm.trans_le (le_max_left ..),?_⟩
  filter_upwards [eu,ev] with n ln rn
  obtain ⟨z,hz,hp⟩:=ln
  obtain ⟨w,hw,hq⟩:=rn
  intro x
  by_cases hx:x≤(b+c)/2
  · apply density_height (dens n) hm hd ((min_le_right ..).trans hq) (x:=x)
    exact (show δ≤w-x by dsimp [δ];linarith [hw.1]).trans (le_abs_self _)
  · apply density_height (dens n) hm hd ((min_le_left ..).trans hp) (x:=x)
    exact (show δ≤ -(z-x) by dsimp [δ];linarith [hz.2]).trans (neg_le_abs _)

end InformationDensityLimits
