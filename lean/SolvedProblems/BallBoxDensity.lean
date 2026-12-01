module

public import SolvedProblems.BallBoxRays
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section
noncomputable section
namespace SharpBallBody
open Real MeasureTheory Set Metric Filter
open scoped Topology
def rawPotential {k : ℕ} (x : Coordinates k) : ℝ := 1+|x.1|
theorem raw_pos {k : ℕ} (x : Coordinates k) : 0<rawPotential x := by unfold rawPotential;positivity
theorem box_inside {k : ℕ} {L : ℝ} (h : 1≤L) : closedBall (0 : Coordinates k) 1⊆box k L := by
  intro x hx
  have b : max |x.1| ‖x.2‖≤1 := by simpa [Prod.norm_def] using hx
  exact ⟨(le_max_left ..).trans (b.trans h),(le_max_right ..).trans b⟩
theorem box_outside {k : ℕ} {L : ℝ} (h : 1≤L) : box k L⊆closedBall 0 L := by
  intro x hx
  have m := max_le hx.1 (hx.2.trans h)
  simpa [Prod.norm_def] using m
theorem box_compact (k : ℕ) {L : ℝ} (h : 1≤L) : IsCompact (box k L) :=
  (isCompact_closedBall 0 L).of_isClosed_subset (box_closed ..) (box_outside h)
theorem raw_cont (k : ℕ) : Continuous (@rawPotential k) := by unfold rawPotential;fun_prop
theorem raw_convex (k : ℕ) : ConvexOn ℝ univ (@rawPotential k) := by
  have hc := ((convexOn_norm (E:=ℝ) convex_univ).comp_linearMap (LinearMap.fst ℝ ℝ (Fin (k+1) → ℝ))).add_const 1
  convert hc using 1
  · simp
  · funext x
    change 1+|x.1|=|x.1|+1
    ring
theorem transverse_convex (k : ℕ) : ConvexOn ℝ univ (fun x : Coordinates k => ‖x.2‖) := by
  simpa [Function.comp_def] using (convexOn_norm (E:=Fin (k+1)→ℝ) convex_univ).comp_linearMap (LinearMap.snd ℝ ℝ (Fin (k+1)→ℝ))
theorem box_convex (k : ℕ) (L : ℝ) : Convex ℝ (box k L) := by
  intro x hx y hy a b ha hb hab
  have ex := (raw_convex k).2 (mem_univ x) (mem_univ y) ha hb hab
  have ey := (transverse_convex k).2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [rawPotential,smul_eq_mul] at ex ey
  constructor
  · nlinarith only [ex,hab,mul_le_mul_of_nonneg_left hx.1 ha,mul_le_mul_of_nonneg_left hy.1 hb,congrArg (fun c:ℝ => c*L) hab]
  · nlinarith only [ey,hab,mul_le_mul_of_nonneg_left hx.2 ha,mul_le_mul_of_nonneg_left hy.2 hb]
theorem box_positive {k : ℕ} {β L : ℝ} {x : Coordinates k} (hx : x∈box k L) : 0<boxDensity β L x := by
  rw [boxDensity,indicator_of_mem hx]
  exact Real.rpow_pos_of_pos (raw_pos x) _
theorem box_nonnegative {k : ℕ} (β L : ℝ) (x : Coordinates k) : 0≤boxDensity β L x := by
  by_cases hx : x∈box k L
  · exact (box_positive hx).le
  · simp [boxDensity,indicator_of_notMem hx]
theorem box_support (k : ℕ) (β L : ℝ) : Function.support (@boxDensity k β L)=box k L := by
  ext x
  by_cases hx : x∈box k L
  · exact ⟨fun _ => hx,fun _ => (box_positive hx).ne'⟩
  · simp [Function.support,boxDensity,indicator_of_notMem hx,hx]
theorem box_even {k : ℕ} (β L : ℝ) (x : Coordinates k) : boxDensity β L (-x)=boxDensity β L x := by
  have h : -x∈box k L ↔ x∈box k L := by simp [box]
  by_cases hx : x∈box k L
  · simp [boxDensity,hx,h.mpr hx]
  · simp [boxDensity,hx,mt h.mp hx]
theorem box_measure (k : ℕ) (β L : ℝ) : Measurable (@boxDensity k β L) :=
  (((raw_cont k).measurable).pow measurable_const).indicator (box_closed ..).measurableSet
theorem box_le_one {k : ℕ} {β : ℝ} (hb : 0≤β) (L : ℝ) (x : Coordinates k) : boxDensity β L x≤1 := by
  by_cases hx : x∈box k L
  · rw [boxDensity,indicator_of_mem hx]
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg x.1] : 1≤1+|x.1|) (neg_nonpos.mpr hb)
  · simp [boxDensity,indicator_of_notMem hx]
theorem box_mass (k : ℕ) (β : ℝ) {L : ℝ} (h : 1≤L) :
    Integrable (@boxDensity k β L) ∧ 0<∫ x,boxDensity β L (x : Coordinates k) := by
  have cont : Continuous (fun x : Coordinates k => (rawPotential x)^(-β)) :=
    (raw_cont k).rpow_const (fun x => Or.inl (raw_pos x).ne')
  have int : Integrable (@boxDensity k β L) := ((cont.continuousOn.integrableOn_compact (box_compact k h)).integrable_indicator (box_closed k L).measurableSet)
  refine ⟨int,(integral_pos_iff_support_of_nonneg (box_nonnegative β L) int).mpr ?_⟩
  rw [box_support]
  exact (measure_ball_pos volume (0 : Coordinates k) zero_lt_one).trans_le (measure_mono (ball_subset_closedBall.trans (box_inside h)))
theorem box_power (k : ℕ) {β : ℝ} (b : 0<β) (L : ℝ) :
    ConvexOn ℝ (box k L) (fun x => (boxDensity β L x)^(-(1/β))) := by
  apply ((raw_convex k).subset (subset_univ _) (box_convex k L)).congr
  intro x hx
  have val : boxDensity β L x=(rawPotential x)^(-β) := Set.indicator_of_mem hx _
  simp only [val,←Real.rpow_mul (raw_pos x).le,show (-β)*(-(1/β))=1 by field_simp,Real.rpow_one]
end SharpBallBody
