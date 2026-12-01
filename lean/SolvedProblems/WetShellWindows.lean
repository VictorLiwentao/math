module
public import SolvedProblems.WetShellCaps
public import SolvedProblems.WetShellProfiles
public import SolvedProblems.WetShellWeights
@[expose] public section
noncomputable section
namespace WetHull.Shell
open Set MeasureTheory Metric Filter
open scoped ENNReal Topology ContDiff InnerProductSpace
def thicknessExists (k : ℕ) := outer_halfspace (div_pos (weight_pos (k+1)) (weight_pos k)) (lt_of_lt_of_le (by norm_num) (radius_four k))
def h (k : ℕ) := (thicknessExists k).choose
theorem hpos (k : ℕ) : 0<h k := (thicknessExists k).choose_spec.1
theorem htiny (k : ℕ) : h k≤1/10 := (thicknessExists k).choose_spec.2.1
def mainWindow (k : ℕ) : Window where
  l := radius k^2
  u := (radius k+h k)^2
  lu := by nlinarith [hpos k,radius_four k,mul_pos (hpos k) (by linarith [radius_four k] : 0<radius k)]
  up := sq_pos_of_pos (by linarith [hpos k,radius_four k])
def bridgeWindow (k : ℕ) : Window where
  l := if k=0 then -1 else (radius k/2)^2
  u := (3*radius k)^2
  lu := by split <;> nlinarith [sq_nonneg (radius k),radius_four k]
  up := sq_pos_of_pos (by linarith [radius_four k])
def mainLaw (k : ℕ) := polarLaw (mainWindow k).rayMeasure
def bridgeLaw (k : ℕ) := polarLaw (bridgeWindow k).rayMeasure
instance (k : ℕ) : IsProbabilityMeasure (mainLaw k) := inferInstanceAs (IsProbabilityMeasure (polarLaw _))
instance (k : ℕ) : IsProbabilityMeasure (bridgeLaw k) := inferInstanceAs (IsProbabilityMeasure (polarLaw _))
theorem mainRay (k : ℕ) : ∀ᵐ (r : Ray) ∂(mainWindow k).rayMeasure,radius k≤r ∧ (r:ℝ)≤radius k+h k := by
  filter_upwards [(mainWindow k).ray_support] with r hr
  change radius k^2 < (r:ℝ)^2 ∧ (r:ℝ)^2<(radius k+h k)^2 at hr
  constructor
  · by_contra! bad;exact (not_lt_of_ge (pow_le_pow_left₀ r.2.le bad.le 2)) hr.1
  · by_contra! bad;exact (not_lt_of_ge (pow_le_pow_left₀ (by linarith [radius_four k,hpos k]) bad.le 2)) hr.2
theorem window_ae (w : Window) : ∀ᵐ x ∂polarLaw w.rayMeasure,w.l<‖x‖^2 ∧ ‖x‖^2<w.u := by
  have sqm : Measurable (fun x : Plane => ‖x‖^2) := continuous_norm.measurable.pow_const 2
  have measurable : MeasurableSet {x : Plane | w.l<‖x‖^2 ∧ ‖x‖^2<w.u} := (measurableSet_lt measurable_const sqm).inter (measurableSet_lt sqm measurable_const)
  rw [polarLaw,ae_map_iff rayPoint_meas.aemeasurable measurable]
  simpa only [rayPoint_norm] using (Measure.quasiMeasurePreserving_snd (μ:=angular)).ae w.ray_support
theorem main_ae (k : ℕ) : ∀ᵐ x ∂mainLaw k,radius k≤‖x‖ ∧ ‖x‖≤radius k+h k := by
  filter_upwards [window_ae (mainWindow k)] with x hx
  change radius k^2 < ‖x‖^2 ∧ ‖x‖^2<(radius k+h k)^2 at hx
  constructor <;> nlinarith [norm_nonneg x,radius_four k,hpos k]
theorem bridge_ae (k : ℕ) : ∀ᵐ x ∂bridgeLaw k,‖x‖≤3*radius k := by
  filter_upwards [window_ae (bridgeWindow k)] with x hx
  have hi : ‖x‖^2<(3*radius k)^2 := hx.2
  nlinarith [norm_nonneg x,radius_four k]
theorem main_cap (k : ℕ) {x : Plane} (hx : radius k≤‖x‖) :
    (mainLaw k).real (half x x) ≤ weight (k+1)/weight k :=
  (thicknessExists k).choose_spec.2.2 _ ((mainRay k).mono (fun _ h => h.2)) _ hx
theorem close_misses {x : Plane} {r : ℝ} {ν : Measure Plane} (hr : ∀ᵐ z ∂ν,‖z‖≤r) (hx : r<‖x‖) :
    ν.real (half x x)=0 := by
  have no : ∀ᵐ z ∂ν,z∉half x x := by
    filter_upwards [hr] with z hz
    intro hit
    change 0≤⟪x,z-x⟫_ℝ at hit
    rw [inner_sub_right,real_inner_self_eq_norm_sq] at hit
    have xpos : 0<‖x‖ := (norm_nonneg z).trans_lt (hz.trans_lt hx)
    nlinarith [real_inner_le_norm x z,mul_pos xpos (sub_pos.mpr (hz.trans_lt hx))]
  have zero : ν (half x x)=0 := by simpa using ae_iff.mp no
  simp [measureReal_def,zero]
theorem main_before {j k : ℕ} (lt : j<k) : radius j+h j<radius k := by
  have inc := radius_mono (show j+1≤k from lt)
  rw [radius_next] at inc; linarith [radius_four j,htiny j]
theorem bridge_before {j k : ℕ} (lt : j<k) : 3*radius j<radius k := by
  have inc := radius_mono (show j+1≤k from lt)
  rw [radius_next] at inc;linarith [radius_four j]
theorem bridge_covers (x : Plane) : ∃ k,0<(bridgeWindow k).dens x := by
  have ex : ∃ k : ℕ, ‖x‖<3*radius k := by
    obtain ⟨k,hk⟩ := exists_nat_gt ‖x‖
    exact ⟨k,by linarith [radius_cofinal k,radius_four k]⟩
  let k := Nat.find ex
  have upper : ‖x‖<3*radius k := Nat.find_spec ex
  refine ⟨k,(bridgeWindow k).dens_pos ⟨?_,by dsimp [bridgeWindow];nlinarith [norm_nonneg x,radius_four k]⟩⟩
  cases e : k with
  | zero => simp [bridgeWindow];linarith [sq_nonneg ‖x‖]
  | succ j =>
    have below : 3*radius j ≤ ‖x‖ := le_of_not_gt (Nat.find_min ex (by omega : j<k))
    simp only [bridgeWindow,Nat.succ_ne_zero,if_false,radius_next]
    nlinarith [norm_nonneg x,radius_four j,sq_nonneg (‖x‖-3*radius j)]
theorem local_support (x : Plane) : ∃ K : ℕ,∀ y∈ball x 1,∀ k≥K,(mainWindow k).dens y=0 ∧ (bridgeWindow k).dens y=0 := by
  obtain ⟨K,hK⟩ := exists_nat_gt (2*(‖x‖+1)+2)
  refine ⟨K,fun y hy k hk => ?_⟩
  have bound : ‖y‖<radius k/2 := by
    have tr := norm_le_insert' y x
    have d : ‖y-x‖<1 := by simpa [Metric.mem_ball,dist_eq_norm] using hy
    have inc : (K:ℝ)≤(k:ℝ) := by exact_mod_cast hk
    linarith [radius_cofinal k]
  have nz : k≠0 := by intro eq;subst k;norm_num at hk;subst K; norm_num at hK; linarith [norm_nonneg x]
  have z (w : Window) (hh : ‖y‖^2≤w.l):w.dens y=0 := by
    have no : ¬0<w.f ‖y‖ := fun h => (not_lt_of_ge hh) (w.pos_iff.mp h).1
    simp [Window.dens,Window.F,le_antisymm (le_of_not_gt no) (w.nn _)]
  constructor
  · apply z;change _≤radius k^2
    nlinarith [norm_nonneg y,radius_four k,sq_nonneg (radius k/2-‖y‖)]
  · apply z;simp only [bridgeWindow,nz,if_false]
    exact sq_le_sq' (by linarith [norm_nonneg y,radius_four k]) bound.le
end WetHull.Shell
