module

public import SolvedProblems.RenyiSupportMass

@[expose] public section
noncomputable section
namespace PowerTail
open MeasureTheory Real Set Metric Filter
open scoped Topology ENNReal

def refFactor (n : ℕ) (a b : ℝ) := ((refMeasure n a b univ)⁻¹).toReal

theorem refFactor_pos (n : ℕ) {a b : ℝ} (ha : 0<a) (hb : 0<b) (hk : 0<exponent n a b) :
    0<refFactor n a b := by
  haveI:=finite_ref n ha hb hk
  unfold refFactor
  rw [ENNReal.toReal_inv];exact inv_pos.mpr (ENNReal.toReal_pos (ref_univ_ne n a b) (measure_ne_top _ _))

theorem measure_reference_formula {n : ℕ} (a b : ℝ) {A : Set (Space n)} (mA : MeasurableSet A) :
    (reference n a b).real A = refFactor n a b * ∫x in A,refDensity a b x := by
  rw [←integral_indicator_one mA,reference,integral_smul_measure,density_integral,smul_eq_mul]
  congr 1;rw [←integral_indicator mA];apply integral_congr_ae;filter_upwards with x
  by_cases h:x∈A <;> simp [h]

theorem density_sandwich {n : ℕ} {a b B : ℝ} (ha : 0<a) (hb : 0<b) {x : Space n} (h : ‖x‖≤B) :
    profile a b B≤refDensity a b x ∧ refDensity a b x≤1 := by
  unfold refDensity profile
  have hn:=Real.rpow_nonneg (norm_nonneg x) b
  exact ⟨Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (neg_nonpos.mpr ha.le),
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (neg_nonpos.mpr ha.le)⟩

theorem measure_reference_bounds {n : ℕ} {a b B : ℝ} (ha : 0<a) (hb : 0<b)
    {A : Set (Space n)} (mA : MeasurableSet A) (bd : ∀x∈A,‖x‖≤B) :
    refFactor n a b * (profile a b B * volume.real A) ≤ (reference n a b).real A ∧
    (reference n a b).real A ≤ refFactor n a b * volume.real A := by
  have incl : A⊆closedBall 0 B:=fun x hx=>by simpa using bd x hx
  have fin : volume A≠⊤:=(lt_of_le_of_lt (measure_mono incl) (measure_closedBall_lt_top)).ne
  have ic (t : ℝ):IntegrableOn (fun _ : Space n=>t) A volume:=integrableOn_const fin
  have iD : IntegrableOn (refDensity a b) A volume :=
    (ic 1).mono' (ref_meas n a b).aestronglyMeasurable (by filter_upwards [ae_restrict_mem mA] with x hx;simpa [Real.norm_eq_abs,abs_of_nonneg (ref_nonneg ..)] using (density_sandwich ha hb (bd x hx)).2)
  rw [measure_reference_formula _ _ mA]
  have k0 : 0≤refFactor n a b:=ENNReal.toReal_nonneg
  constructor
  · apply mul_le_mul_of_nonneg_left _ k0
    simpa [mul_comm] using setIntegral_mono_on (ic (profile a b B)) iD mA (fun x hx=>(density_sandwich ha hb (bd x hx)).1)
  · apply mul_le_mul_of_nonneg_left _ k0
    simpa using setIntegral_mono_on iD (ic 1) mA (fun x hx=>(density_sandwich ha hb (bd x hx)).2)

theorem small_complement {n : ℕ} (ν : Measure (Space n)) [IsProbabilityMeasure ν] {δ : ℝ} (hδ : 0<δ) :
    ∃B : ℝ,0<B ∧ ν.real (closedBall 0 B)ᶜ<δ := by
  let A (j : ℕ):=(closedBall (0 : Space n) (radius j))ᶜ
  have mA (j) : MeasurableSet (A j):=measurableSet_closedBall.compl
  have lim : Tendsto (fun j=>∫x,(A j).indicator (fun _=>(1:ℝ)) x ∂ν) atTop (𝓝 (∫_ : Space n,(0:ℝ) ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun _=>1) (fun j=>(measurable_const.indicator (mA j)).aestronglyMeasurable) (integrable_const _)
    · intro j;filter_upwards with x;by_cases h:x∈A j <;> simp [h]
    · filter_upwards with x
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖x‖)] with j hj
      have bd : ‖x‖≤radius j := by unfold radius;linarith
      simp [A,mem_closedBall_zero_iff,bd]
  simp only [integral_indicator_const _ (mA _),smul_eq_mul,mul_one,integral_zero] at lim
  obtain ⟨j,hj⟩:=(lim.eventually (gt_mem_nhds hδ)).exists
  exact ⟨radius j,by unfold radius;positivity,hj⟩

end PowerTail
