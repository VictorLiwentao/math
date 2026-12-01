module
public import SolvedProblems.QuarticAggregationEnergy
public import SolvedProblems.QuarticAggregationMoments
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Group.Integral
@[expose] public section
noncomputable section
namespace QuarticAggregation
open Set MeasureTheory Real Metric Filter
open scoped ENNReal Topology
theorem cost_measurable (b : ℝ) : Measurable (cost b) := by
  have rm : Measurable (raw b) := by
    change Measurable (fun r : ℝ => r^4/4-(if b=0 then log r else r^b/b))
    by_cases bz : b=0
    · simp only [bz,if_true];exact ((measurable_id.pow_const 4).div_const 4).sub Real.measurable_log
    · simp only [if_neg bz];exact ((measurable_id.pow_const 4).div_const 4).sub ((measurable_id.pow measurable_const).div_const b)
  exact Measurable.ite ((measurableSet_singleton (0:ℝ)).inter (MeasurableSet.const (b≤0))) measurable_const (rm.sub measurable_const).ennreal_ofReal

theorem radial_raw_integrable (k : ℕ) {b : ℝ} (bl : -(k+2:ℝ)<b) :
    IntegrableOn (fun x : Space k => raw b ‖x‖-raw b 1) (ball 0 3) := by
  let S : Set (Space k) := ball 0 3
  have deg : Module.finrank ℝ (Space k)=k+2 := by simp [Space]
  have finite : volume S≠⊤ := (measure_ball_lt_top ..).ne
  have constI (c : ℝ) : IntegrableOn (fun _ : Space k => c) S := integrableOn_const finite
  have powI (q : ℝ) (pq : -(k+2:ℝ)<q) : IntegrableOn (fun x : Space k => ‖x‖^q) S := by
    apply integrableOn_ball_of_norm_le_rpow (C:=1) (α:=-q) (by rw [deg];omega) (by rw [deg];push_cast;linarith)
    · exact .of_forall (fun x => by simp [Real.norm_of_nonneg (rpow_nonneg (norm_nonneg x) q)])
    · exact (measurable_norm.pow measurable_const).aestronglyMeasurable
  have quartic : IntegrableOn (fun x : Space k => ‖x‖^4/4) S := by
    simpa only [IntegrableOn,Real.rpow_ofNat] using (powI 4 (by linarith [Nat.cast_nonneg (α:=ℝ) k])).div_const 4
  by_cases bz : b=0
  · subst b
    have rp := powI (-1) (by linarith [Nat.cast_nonneg (α:=ℝ) k])
    have logI : IntegrableOn (fun x : Space k => log ‖x‖) S := by
      apply ((constI 3).add rp).mono'
      · exact (Real.measurable_log.comp measurable_norm).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae (volume.ae_ne (0:Space k))] with x hx nz
        have n := norm_pos_iff.mpr nz
        have less : ‖x‖<3 := by simpa [S] using hx
        have up := Real.log_le_sub_one_of_pos n
        have low := Real.log_le_sub_one_of_pos (inv_pos.mpr n)
        rw [Real.log_inv] at low
        change ‖log ‖x‖‖≤3+‖x‖^(-(1:ℝ))
        rw [Real.norm_eq_abs,Real.rpow_neg_one,abs_le]
        constructor <;> linarith [inv_nonneg.mpr n.le]
    simpa [raw,S,Pi.sub_def] using (quartic.sub logI).sub (constI (raw 0 1))
  · simpa [raw,S,bz,Pi.sub_def] using (quartic.sub ((powI b bl).div_const b)).sub (constI (raw b 1))

theorem inner_cost_finite (k : ℕ) {b : ℝ} (bl : -(k+2:ℝ)<b) :
    (∫⁻z : Space k in ball 0 3,cost b ‖z‖ ∂volume)<⊤ := by
  let S : Set (Space k) := ball 0 3
  have eq : (fun z : Space k => cost b ‖z‖) =ᵐ[volume.restrict S] fun z => ENNReal.ofReal (raw b ‖z‖-raw b 1) := by
    filter_upwards [ae_restrict_of_ae (volume.ae_ne (0:Space k))] with z nz
    simp [cost,norm_ne_zero_iff.mpr nz]
  rw [lintegral_congr_ae eq]
  exact (lintegral_ofReal_le_lintegral_enorm _).trans_lt (radial_raw_integrable k bl).2

def uniformBall (k : ℕ) : Measure (Space k) :=
  ((volume : Measure (Space k)) (ball 0 1))⁻¹ • volume.restrict (ball 0 1)
theorem uniformBall_probability (k : ℕ) : IsProbabilityMeasure (uniformBall k) := by
  constructor
  simp [uniformBall,ENNReal.inv_mul_cancel (measure_ball_pos volume (0:Space k) zero_lt_one).ne' (measure_ball_lt_top ..).ne]

theorem uniformBall_energy_finite (k : ℕ) {b : ℝ} (bl : -(k+2:ℝ)<b) :
    energy b (uniformBall k)<⊤ := by
  let S : Set (Space k) := ball 0 1
  let T : Set (Space k) := ball 0 3
  let c := ((volume : Measure (Space k)) S)⁻¹
  let K (z : Space k) := T.indicator (fun y => cost b ‖y‖) z
  have measK : Measurable K := ((cost_measurable b).comp measurable_norm).indicator measurableSet_ball
  have cf : c≠⊤ := ENNReal.inv_ne_top.mpr (measure_ball_pos volume _ zero_lt_one).ne'
  let J := ∫⁻z : Space k,K z
  have jf : J<⊤ := by
    unfold J K
    rw [lintegral_indicator measurableSet_ball]
    exact inner_cost_finite k bl
  have bound (x : Space k) (hx : x∈S) : (∫⁻y in S,cost b (dist x y) ∂volume)≤J := by
    rw [←lintegral_indicator measurableSet_ball]
    calc _ ≤ ∫⁻y,K (x-y) := by
             apply lintegral_mono
             intro y
             by_cases hy : y∈S
             · have ax : ‖x‖<1 := by simpa [S] using hx
               have ay : ‖y‖<1 := by simpa [S] using hy
               have small : x-y∈T := by
                 have := norm_sub_le x y
                 simpa [T] using (by linarith : ‖x-y‖<3)
               have yy : y∈ball 0 (1:ℝ) := hy
               simp [K,yy,small,dist_eq_norm]
             · have yy : y∉ball 0 (1:ℝ) := hy
               simp [yy]
         _ = J := (volume.measurePreserving_sub_left x).lintegral_comp_emb (Homeomorph.subLeft x).measurableEmbedding K
  have total : (∫⁻x in S,∫⁻y in S,cost b (dist x y) ∂volume ∂volume)≤J*volume S := by
    apply le_trans (lintegral_mono_ae (ae_restrict_mem measurableSet_ball |>.mono (fun x hx => bound x hx)))
    simp [S]
  unfold energy uniformBall
  change (∫⁻x,∫⁻y,cost b (dist x y) ∂c • volume.restrict S ∂c • volume.restrict S)<⊤
  simp only [lintegral_smul_measure,smul_eq_mul]
  rw [lintegral_const_mul' c _ cf]
  apply ENNReal.mul_lt_top cf.lt_top
  apply ENNReal.mul_lt_top cf.lt_top
  exact total.trans_lt (ENNReal.mul_lt_top jf (measure_ball_lt_top ..))

theorem minimizer_finite_energy (k : ℕ) {b : ℝ} (bl : -(k+2:ℝ)<b) {μ : Measure (Space k)} (hm : minimizes b μ) :
    energy b μ<⊤ := (hm.2 _ (uniformBall_probability k)).trans_lt (uniformBall_energy_finite k bl)
theorem singular_minimizer_atomless (k : ℕ) {b : ℝ} (bl : -(k+2:ℝ)<b) (bb : b≤0)
    {μ : Measure (Space k)} (hm : minimizes b μ) (x : Space k) : μ {x}=0 := by
  by_contra ne
  exact (minimizer_finite_energy k bl hm).ne (atom_forces_infinite bb μ x ne)
end QuarticAggregation
