module

public import SolvedProblems.ProcessInformationTensor
public import SolvedProblems.SharpSectionPrekopa

@[expose] public section
noncomputable section
namespace ProcessInformation
open MeasureTheory Real Set InformationFluctuations
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def MulConcave (p:E→ℝ) : Prop := ∀ (x y:E) (a b:ℝ),0<a→0<b→a+b=1→(p x)^a*(p y)^b≤p (a • x+b • y)

theorem mulConcave_of_log {p:E→ℝ} (nn:∀x,0≤p x) (lc:LogDensity p) : MulConcave p := by
  intro x y a b ha hb hab
  rcases (nn x).eq_or_lt with zero|px
  · simp [←zero,Real.zero_rpow ha.ne',nn]
  rcases (nn y).eq_or_lt with zero|py
  · simp [←zero,Real.zero_rpow hb.ne',nn]
  have pz : 0<p (a • x+b • y) := lc.1 px py ha.le hb.le hab
  have H := lc.2 px py ha.le hb.le hab
  change -(log (p (a • x+b • y)))≤a*(-log (p x))+b*(-log (p y)) at H
  apply (Real.log_le_log_iff (mul_pos (rpow_pos_of_pos px _) (rpow_pos_of_pos py _)) pz).mp
  rw [Real.log_mul (rpow_pos_of_pos px _).ne' (rpow_pos_of_pos py _).ne',Real.log_rpow px,Real.log_rpow py];linarith

theorem log_of_mulConcave {p:E→ℝ} (nn:∀x,0≤p x) (lc:MulConcave p) : LogDensity p := by
  have cv : Convex ℝ {x|0<p x} := by
    intro x hx y hy a b ha hb hab
    rcases ha.eq_or_lt with e|ap
    · rw [←e,zero_add] at hab;simpa [←e,hab] using hy
    rcases hb.eq_or_lt with e|bp
    · rw [←e,add_zero] at hab;simpa [←e,hab] using hx
    exact lt_of_lt_of_le (mul_pos (rpow_pos_of_pos hx _) (rpow_pos_of_pos hy _)) (lc x y a b ap bp hab)
  refine ⟨cv,?_⟩
  intro x hx y hy a b ha hb hab
  rcases ha.eq_or_lt with e|ap
  · rw [←e,zero_add] at hab;simp [←e,hab]
  rcases hb.eq_or_lt with e|bp
  · rw [←e,add_zero] at hab;simp [←e,hab]
  have H := Real.log_le_log (mul_pos (rpow_pos_of_pos hx _) (rpow_pos_of_pos hy _)) (lc x y a b ap bp hab)
  rw [Real.log_mul (rpow_pos_of_pos hx _).ne' (rpow_pos_of_pos hy _).ne',Real.log_rpow hx,Real.log_rpow hy] at H
  change -(log (p (a • x+b • y)))≤a*(-log (p x))+b*(-log (p y));linarith

/-- Integrating a compactly supported coordinate of a log-concave density preserves log-concavity. -/
theorem dropCoordinate {p:ℝ×E→ℝ} (nn:∀x,0≤p x) (lc:LogDensity p)
    (int:∀y,Integrable (fun z=>p (z,y))) (support:∀z y,0<p (z,y)→z∈Icc (-1) 1) :
    LogDensity (fun y=>∫z,p (z,y)) := by
  have C:=mulConcave_of_log nn lc
  apply log_of_mulConcave (fun _=>integral_nonneg fun _=>nn _)
  intro x y a b ha hb hab
  have slice (u:E) : RadiusSections.ConcaveDensity (fun z=>p (z,u)) := by
    intro s t c d cp dp cd
    have H:=C (s,u) (t,u) c d cp dp cd
    change p (s,u)^c*p (t,u)^d≤p (c*s+d*t,c • u+d • u) at H
    rwa [←add_smul,cd,one_smul] at H
  apply RadiusSections.prekopa (fun _=>nn _) (fun _=>nn _) (fun _=>nn _) (int x) (int y) (int _) (slice x) (slice y)
    ⟨-1,fun _ hz=>(support _ x hz).1⟩ ⟨1,fun _ hz=>(support _ x hz).2⟩
    ⟨-1,fun _ hz=>(support _ y hz).1⟩ ⟨1,fun _ hz=>(support _ y hz).2⟩ ha hb hab
  intro s t;exact C (s,x) (t,y) a b ha hb hab

end ProcessInformation
