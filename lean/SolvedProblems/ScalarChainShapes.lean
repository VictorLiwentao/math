module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace ScalarChain
noncomputable section

def relu (x : ℝ) := max 0 x

/-- A scalar ramp with a possibly finite height. -/
def ramp (m : Option ℝ) (z : ℝ) :=
  match m with
  | none => relu z
  | some b => min (relu z) (relu b)

theorem ramp_nonneg (m : Option ℝ) (z : ℝ) : 0 ≤ ramp m z := by
  cases m <;> simp [ramp,relu]

theorem cut_left (m : Option ℝ) (z t : ℝ) (ht : 0 ≤ t) :
    relu (ramp m z-t) = ramp (m.map (·-t)) (z-t) := by
  cases m <;> simp only [ramp,relu,Option.map_some,Option.map_none]
  all_goals simp only [max_def,min_def]; split_ifs <;> linarith

def shorten (m : Option ℝ) (t : ℝ) := match m with
  | none => t
  | some b => min (relu b) t

theorem cut_right (m : Option ℝ) (z t : ℝ) (ht : 0 ≤ t) :
    min (ramp m z) t = ramp (some (shorten m t)) z := by
  cases m <;> simp [ramp,shorten,relu,min_assoc,ht]

structure Shape where
  start : ℝ
  cap : Option ℝ
  slope : ℝ
  bias : ℝ

def Shape.eval (s : Shape) (x : ℝ) := s.slope * ramp s.cap (x-s.start) + s.bias

theorem apply_gate (s : Shape) (w b : ℝ) : ∃ k : Shape, ∀ x, relu (w*s.eval x+b) = k.eval x := by
  let v := w*s.slope
  let u := w*s.bias+b
  have expand (x) : w*s.eval x+b = v*ramp s.cap (x-s.start)+u := by dsimp [Shape.eval,v,u]; ring
  rcases lt_trichotomy v 0 with hn | hz | hp
  · by_cases hu : u ≤ 0
    · refine ⟨⟨0,none,0,0⟩,fun x => ?_⟩
      rw [expand]
      have := mul_nonpos_of_nonpos_of_nonneg hn.le (ramp_nonneg s.cap (x-s.start))
      simp [Shape.eval,relu,max_eq_left (show v*ramp s.cap (x-s.start)+u ≤ 0 by linarith)]
    · let t := -u/v
      have ht : 0 ≤ t := (le_div_iff_of_neg hn).mpr (by linarith)
      have vt : v*t = -u := by dsimp [t]; field_simp [hn.ne]
      refine ⟨⟨s.start,some (shorten s.cap t),v,u⟩,fun x => ?_⟩
      rw [expand]
      change max 0 _ = v * ramp (some (shorten s.cap t)) (x-s.start)+u
      rw [← cut_right _ _ _ ht]
      by_cases h : ramp s.cap (x-s.start) ≤ t
      · rw [min_eq_left h,max_eq_right (by nlinarith [mul_le_mul_of_nonpos_left h hn.le])]
      · rw [min_eq_right (le_of_not_ge h),max_eq_left (by nlinarith [mul_le_mul_of_nonpos_left (le_of_not_ge h) hn.le]),vt]
        ring
  · refine ⟨⟨0,none,0,relu u⟩,fun x => ?_⟩
    rw [expand]
    simp [hz,Shape.eval]
  · by_cases hu : 0 ≤ u
    · refine ⟨⟨s.start,s.cap,v,u⟩,fun x => ?_⟩
      rw [expand]
      exact max_eq_right (add_nonneg (mul_nonneg hp.le (ramp_nonneg _ _)) hu)
    · let t := -u/v
      have ht : 0 ≤ t := div_nonneg (by linarith) hp.le
      have vt : v*t = -u := by dsimp [t]; field_simp [hp.ne']
      refine ⟨⟨s.start+t,s.cap.map (·-t),v,0⟩,fun x => ?_⟩
      rw [expand]
      change max 0 _ = v*ramp _ (x-(s.start+t))+0
      rw [show x-(s.start+t)=x-s.start-t by ring,← cut_left _ _ _ ht,add_zero]
      unfold relu
      by_cases h : 0 ≤ ramp s.cap (x-s.start)-t
      · rw [max_eq_right h,max_eq_right (by nlinarith [mul_nonneg hp.le h])]
        nlinarith
      · rw [max_eq_left (le_of_not_ge h),max_eq_left (by nlinarith [mul_nonpos_of_nonneg_of_nonpos hp.le (le_of_not_ge h)]),mul_zero]

def chain (layers : List (ℝ × ℝ)) (z : ℝ) := layers.foldl (fun h l => relu (l.1*h+l.2)) z

theorem normal_form (layers : List (ℝ × ℝ)) : ∃ s : Shape, ∀ x, chain layers (relu x) = s.eval x := by
  suffices h : ∀ (ls : List (ℝ × ℝ)) (q : Shape), ∃ s : Shape, ∀ x, chain ls (q.eval x) = s.eval x by
    obtain ⟨s,hs⟩ := h layers ⟨0,none,1,0⟩
    exact ⟨s,by simpa [Shape.eval,ramp] using hs⟩
  intro ls
  induction ls with
  | nil => exact fun q => ⟨q,fun _ => rfl⟩
  | cons l ls ih =>
    intro q
    obtain ⟨k,hk⟩ := apply_gate q l.1 l.2
    obtain ⟨s,hs⟩ := ih k
    exact ⟨s,fun x => by change chain ls (relu _) = _; rw [hk,hs]⟩

end
end ScalarChain
