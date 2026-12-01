module

public import SolvedProblems.BallCuspTilt
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
namespace SharpBallBody
open Real MeasureTheory Set Metric
open scoped Topology Interval
abbrev Coordinates (k : ℕ) := ℝ × (Fin (k+1) → ℝ)
def box (k : ℕ) (L : ℝ) : Set (Coordinates k) := {x | |x.1|≤L ∧ ‖x.2‖≤1}
def boxDensity {k : ℕ} (β L : ℝ) (x : Coordinates k) :=
  (box k L).indicator (fun y => (1+|y.1|)^(-β)) x

def rayIntegrand {k : ℕ} (p : ℝ) (f : Coordinates k→ℝ) (v : Coordinates k) (r : ℝ) :=
  r^(p-1)*f (r • v)
def gauge {k : ℕ} (p : ℝ) (f : Coordinates k→ℝ) (v : Coordinates k) :=
  (p*∫ r in Ioi 0,rayIntegrand p f v r)^(-(1/p))
def axis (k : ℕ) : Coordinates k := (1,0)
def lateral (k : ℕ) (R : ℝ) : Coordinates k := (0,(1/R) • (1 : Fin (k+1)→ℝ))
theorem box_closed (k : ℕ) (L : ℝ) : IsClosed (box k L) :=
  (isClosed_le continuous_fst.abs continuous_const).inter (isClosed_le continuous_snd.norm continuous_const)
theorem cutoff_ray {k : ℕ} {β L p B : ℝ} {v : Coordinates k} (hp : 0≤B)
    (cut : ∀ r>0,r • v∈box k L ↔ r≤B) :
    (∫ r in Ioi 0,rayIntegrand p (boxDensity β L) v r)=∫ r in 0..B,r^(p-1)*(1+|r*v.1|)^(-β) := by
  let h (r : ℝ) := r^(p-1)*(1+|r*v.1|)^(-β)
  calc _ = ∫ r in Ioi 0,(Ioc 0 B).indicator h r := by
             apply setIntegral_congr_fun measurableSet_Ioi
             intro r hr
             by_cases rb : r≤B
             · rw [Set.indicator_of_mem (show r∈Ioc 0 B from ⟨hr,rb⟩)]
               simp only [rayIntegrand,boxDensity,Set.indicator_of_mem ((cut r hr).mpr rb)]
               rfl
             · rw [Set.indicator_of_notMem (fun h : r∈Ioc 0 B => rb h.2)]
               simp [rayIntegrand,boxDensity,Set.indicator_of_notMem (fun h => rb ((cut r hr).mp h))]
       _ = _ := by rw [setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr (fun _ hx => hx.1),intervalIntegral.integral_of_le hp]

theorem axis_cut (k : ℕ) {R r : ℝ} (hr : 0<r) : r • axis k∈box k (2*R) ↔ r≤2*R := by
  simp [box,axis,abs_of_pos hr]
theorem lateral_cut (k : ℕ) {R r : ℝ} (hp : 0<R) (hr : 0<r) : r • lateral k R∈box k (2*R) ↔ r≤R := by
  change |r*0|≤2*R ∧ ‖r • ((1/R) • (1 : Fin (k+1)→ℝ))‖≤1 ↔ _
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hr,abs_of_pos (one_div_pos.mpr hp),norm_one,mul_one]
  simp only [mul_zero,abs_zero,show 0≤2*R by positivity,true_and,mul_one_div]
  exact (div_le_one hp)
theorem tilted_cut (k : ℕ) {R r : ℝ} (hp : 0<R) (hr : 0<r) : r • (axis k+lateral k R)∈box k (2*R) ↔ r≤R := by
  change |r*(1+0)|≤2*R ∧ ‖r • ((0 : Fin (k+1)→ℝ)+(1/R) • 1)‖≤1 ↔ _
  rw [add_zero,mul_one,abs_of_pos hr,zero_add,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hr,abs_of_pos (one_div_pos.mpr hp),norm_one,mul_one,mul_one_div,div_le_one hp]
  exact ⟨And.right,fun h => ⟨by linarith,h⟩⟩
theorem horizontal_gauge (k : ℕ) {β p B L : ℝ} (v : Coordinates k) (hx : v.1=1) (b : 0≤B)
    (cut : ∀ r>0,r • v∈box k L ↔ r≤B) : gauge p (boxDensity β L) v=value β p B := by
  unfold gauge value moment
  rw [cutoff_ray b cut]
  congr 2
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le b]
  intro r hr
  simp [hx,abs_of_nonneg hr.1,radialIntegrand]
theorem lateral_gauge (k : ℕ) {β p R : ℝ} (pp : 0<p) (hp : 0<R) :
    gauge p (boxDensity β (2*R)) (lateral k R)=1/R := by
  unfold gauge
  rw [cutoff_ray hp.le (fun r => lateral_cut k hp)]
  simp only [lateral,mul_zero,abs_zero,add_zero,Real.one_rpow,mul_one]
  rw [integral_rpow (Or.inl (by linarith : -1<p-1)),sub_add_cancel,Real.zero_rpow pp.ne',sub_zero,mul_div_cancel₀ _ pp.ne',
      ←Real.rpow_mul hp.le,show p*(-(1/p))= -1 by field_simp,Real.rpow_neg_one,one_div]
/-- Strict failure of the triangle inequality of the actual integral gauge
on the (k+2)-dimensional symmetric rectangular example. -/
theorem compact_violation (k : ℕ) {β p : ℝ} (b : 2≤β) (hp : β-1<p) :
    ∃ R : ℝ,1≤R ∧
      gauge p (boxDensity β (2*R)) (axis k)+gauge p (boxDensity β (2*R)) (lateral k R)<
      gauge p (boxDensity β (2*R)) (axis k+lateral k R) := by
  obtain ⟨R,r,h⟩ := tilt_exists b hp
  have rp : 0<R := zero_lt_one.trans_le r
  have pp : 0<p := by linarith
  exact ⟨R,r,by rw [horizontal_gauge k _ rfl (by positivity : 0≤2*R) (fun _ => axis_cut k),
      horizontal_gauge k _ (by simp [axis,lateral]) rp.le (fun _ => tilted_cut k rp),
      lateral_gauge k pp rp];exact h⟩
end SharpBallBody
