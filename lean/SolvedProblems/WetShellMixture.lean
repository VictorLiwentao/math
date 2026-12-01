module
public import SolvedProblems.WetShellWindows
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
@[expose] public section
noncomputable section
namespace WetHull.Shell
open Set MeasureTheory Metric Filter Finset
open scoped ENNReal Topology ContDiff
def Z := ∑' k : ℕ,(weight k + weight (k+1))
theorem sums : Summable (fun k : ℕ => weight k+weight (k+1)) := weight_summable.add ((summable_nat_add_iff 1).mpr weight_summable)
theorem Zpos : 0<Z := (add_pos (weight_pos 0) (weight_pos (0+1))).trans_le (sums.le_tsum 0 fun k _ => add_nonneg (weight_pos k).le (weight_pos (k+1)).le)
def a (k : ℕ) := weight k/Z
theorem a_pos (k : ℕ) : 0<a k := div_pos (weight_pos k) Zpos
theorem a_sums : Summable a := weight_summable.div_const _
theorem a_next_sums : Summable (fun k : ℕ => a (k+1)) := (summable_nat_add_iff 1).mpr a_sums
theorem a_total : (∑' k : ℕ,(a k+a (k+1)))=1 := by
  simp_rw [a,←add_div]
  rw [tsum_div_const]; exact div_self Zpos.ne'
theorem a_tail (k : ℕ) : (∑' n : ℕ,a (n+k))≤2*a k := by
  simp only [a,tsum_div_const]
  rw [←mul_div_assoc]; exact div_le_div_of_nonneg_right (weight_tail _) Zpos.le

def term (k : ℕ) : Measure Plane := ENNReal.ofReal (a k) • mainLaw k + ENNReal.ofReal (a (k+1)) • bridgeLaw k
def law : Measure Plane := Measure.sum term
def val (A : Set Plane) (k : ℕ) := a k*(mainLaw k).real A+a (k+1)*(bridgeLaw k).real A
theorem val_nn (A : Set Plane) (k : ℕ) : 0≤val A k := add_nonneg (mul_nonneg (a_pos _).le measureReal_nonneg) (mul_nonneg (a_pos _).le measureReal_nonneg)
theorem val_le (A : Set Plane) (k : ℕ) : val A k≤a k+a (k+1) :=
  add_le_add (mul_le_of_le_one_right (a_pos _).le measureReal_le_one) (mul_le_of_le_one_right (a_pos _).le measureReal_le_one)
theorem val_summable (A : Set Plane) : Summable (val A) :=
  Summable.of_nonneg_of_le (val_nn A) (val_le A) (a_sums.add a_next_sums)
theorem law_apply (A : Set Plane) : law A = ENNReal.ofReal (∑' k,val A k) := by
  rw [law,Measure.sum_apply_of_countable,ENNReal.ofReal_tsum_of_nonneg (val_nn A) (val_summable A)]
  congr 1; funext k
  unfold val
  rw [ENNReal.ofReal_add (mul_nonneg (a_pos k).le measureReal_nonneg) (mul_nonneg (a_pos (k+1)).le measureReal_nonneg)]
  simp [term,Measure.smul_apply,smul_eq_mul,ENNReal.ofReal_mul (a_pos _).le,measureReal_def]
theorem law_real (A : Set Plane) : law.real A=∑' k,val A k := by rw [measureReal_def,law_apply,ENNReal.toReal_ofReal (tsum_nonneg (val_nn A))]
instance : IsProbabilityMeasure law where
  measure_univ := by simp [law_apply,val,a_total]

def densTerm (k : ℕ) (x : Plane) := a k*(mainWindow k).dens x+a (k+1)*(bridgeWindow k).dens x
def density (x : Plane) := ∑' k : ℕ,densTerm k x
theorem dt_nn (k : ℕ) (x : Plane) : 0≤densTerm k x := add_nonneg (mul_nonneg (a_pos _).le (Window.dens_nn ..)) (mul_nonneg (a_pos _).le (Window.dens_nn ..))
theorem dt_smooth (k : ℕ) : ContDiff ℝ ∞ (densTerm k) := (contDiff_const.mul (Window.dens_smooth _)).add (contDiff_const.mul (Window.dens_smooth _))
theorem local_zero (x : Plane) : ∃ K : ℕ,∀ y∈ball x 1,∀ k∉range K,densTerm k y=0 := by
  obtain ⟨K,HK⟩ := local_support x
  refine ⟨K,fun y hy k hk => ?_⟩
  obtain ⟨a,b⟩ := HK y hy k (by simpa using hk)
  simp [densTerm,a,b]
theorem dt_sums (x : Plane) : Summable (fun k => densTerm k x) := by
  obtain ⟨K,hK⟩ := local_zero x
  exact summable_of_ne_finset_zero (s:=range K) (hK x (mem_ball_self one_pos))
theorem density_pos (x : Plane) : 0<density x := by
  obtain ⟨k,hh⟩ := bridge_covers x
  have h : 0<densTerm k x := add_pos_of_nonneg_of_pos (mul_nonneg (a_pos _).le (Window.dens_nn ..)) (mul_pos (a_pos _) hh)
  exact h.trans_le ((dt_sums x).le_tsum k fun j _ => dt_nn j x)
theorem density_smooth : ContDiff ℝ ∞ density := by
  rw [contDiff_iff_contDiffAt]; intro x
  obtain ⟨K,hK⟩ := local_zero x
  have eq : density =ᶠ[𝓝 x] (fun y => ∑ k ∈range K,densTerm k y) := by
    filter_upwards [ball_mem_nhds x one_pos] with y hy
    exact tsum_eq_sum (hK y hy)
  exact ((ContDiff.sum (fun k _ => dt_smooth k)).contDiffAt).congr_of_eventuallyEq eq
theorem radial {x y : Plane} (hxy : ‖x‖=‖y‖) : density x=density y := by simp [density,densTerm,Window.dens,Window.F,hxy]

theorem law_density : law=volume.withDensity (fun x => ENNReal.ofReal (density x)) := by
  have funEq : (fun x => ENNReal.ofReal (density x))=∑' k : ℕ,(fun x => ENNReal.ofReal (densTerm k x)) := by
    funext x;rw [ENNReal.tsum_apply,density,ENNReal.ofReal_tsum_of_nonneg (fun k => dt_nn k x) (dt_sums x)]
  rw [law,funEq,withDensity_tsum (fun k => (dt_smooth k).continuous.measurable.ennreal_ofReal)]
  congr 1;funext k
  have he (j : ℕ) (w : Window) :
      ENNReal.ofReal (a j) • polarLaw w.rayMeasure = volume.withDensity (fun x : Plane => ENNReal.ofReal (a j*w.dens x)) := by
    rw [w.law_eq,←withDensity_smul (ENNReal.ofReal (a j)) w.dens_smooth.continuous.measurable.ennreal_ofReal]
    congr 1;funext x;exact (ENNReal.ofReal_mul (a_pos _).le).symm
  change ENNReal.ofReal (a k) • polarLaw _ + ENNReal.ofReal (a (k+1)) • polarLaw _=_
  rw [he k (mainWindow k),he (k+1) (bridgeWindow k),←withDensity_add_left]
  · congr 1;funext x;exact (ENNReal.ofReal_add (mul_nonneg (a_pos _).le (Window.dens_nn ..)) (mul_nonneg (a_pos _).le (Window.dens_nn ..))).symm
  · exact (measurable_const.mul (Window.dens_smooth _).continuous.measurable).ennreal_ofReal

end WetHull.Shell
