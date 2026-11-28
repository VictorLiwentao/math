module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace FiniteDataRelu

/-- Fully connected biased architecture 2 → 1 → 2 → 1. -/
structure Net where
  a : ℝ
  b : ℝ
  c : ℝ
  w : ℝ
  u : ℝ
  v : ℝ
  z : ℝ
  p : ℝ
  q : ℝ
  d : ℝ

noncomputable section

def profile (n : Net) (t : ℝ) : ℝ :=
  n.p * max 0 (n.w * max 0 t + n.u) + n.q * max 0 (n.v * max 0 t + n.z) + n.d

def output (n : Net) (x y : ℝ) := profile n (n.a*x+n.b*y+n.c)

abbrev Line := ℝ × ℝ
def value (l : Line) (x : ℝ) := l.1*x+l.2

def hinge (a b : ℝ) (low : Bool) : Line :=
  if a = 0 then (0,max 0 b) else
    if low = decide (a < 0) then (a,b) else (0,0)

theorem hinge_correct (a b x : ℝ) :
    max 0 (a*x+b) = value (hinge a b (decide (x ≤ -b/a))) x := by
  rcases lt_trichotomy a 0 with hn | rfl | hp
  · by_cases h : x ≤ -b/a
    · have hx := (le_div_iff_of_neg hn).mp h
      simp [hinge,value,hn.ne,hn,h,max_eq_right (show 0 ≤ a*x+b by linarith [mul_comm a x])]
    · have hx := (div_lt_iff_of_neg hn).mp (lt_of_not_ge h)
      simp [hinge,value,hn.ne,hn,h,max_eq_left (show a*x+b ≤ 0 by linarith [mul_comm a x])]
  · simp [hinge,value]
  · by_cases h : x ≤ -b/a
    · have hx := (le_div_iff₀ hp).mp h
      simp [hinge,value,hp.ne',not_lt.mpr hp.le,h,max_eq_left (show a*x+b ≤ 0 by linarith [mul_comm a x])]
    · have hx := (div_lt_iff₀ hp).mp (lt_of_not_ge h)
      simp [hinge,value,hp.ne',not_lt.mpr hp.le,h,max_eq_right (show 0 ≤ a*x+b by linarith [mul_comm a x])]

def combine (n : Net) (s t : Bool) : Line :=
  let l := hinge n.w n.u s
  let m := hinge n.v n.z t
  (n.p*l.1+n.q*m.1,n.p*l.2+n.q*m.2+n.d)

theorem four_lines (n : Net) : ∃ l : Fin 4 → Line, ∀ x, ∃ j, profile n x = value (l j) x := by
  let a := -n.u/n.w
  let b := -n.z/n.v
  let l : Fin 4 → Line := ![(0, profile n 0),combine n true true,
    combine n (decide (b < a)) (decide (a ≤ b)),combine n false false]
  refine ⟨l,fun x => ?_⟩
  by_cases hx : x ≤ 0
  · exact ⟨0,by simp [l,profile,value,max_eq_left hx]⟩
  have base : profile n x = value (combine n (decide (x ≤ a)) (decide (x ≤ b))) x := by
    unfold profile
    rw [max_eq_right (le_of_not_ge hx),hinge_correct n.w n.u x,hinge_correct n.v n.z x]
    dsimp [combine,value,a,b]
    ring
  by_cases ha : x ≤ a <;> by_cases hb : x ≤ b
  · exact ⟨1,by simpa [l,ha,hb] using base⟩
  · have ba := (lt_of_not_ge hb).trans_le ha
    exact ⟨2,by simpa [l,ha,hb,ba,not_le.mpr ba] using base⟩
  · have ab := (lt_of_not_ge ha).trans_le hb
    exact ⟨2,by simpa [l,ha,hb,ab.le,not_lt.mpr ab.le] using base⟩
  · exact ⟨3,by simpa [l,ha,hb] using base⟩

def target (x : Fin 6) (y : Fin 5) : ℝ :=
  if x.val = 0 then (y.val:ℝ)/4 else (x.val:ℝ)+1

def loss (n : Net) : ℝ :=
  ∑ x : Fin 6, ∑ y : Fin 5, (output n x.val ((y.val:ℝ)/4) - target x y)^2

theorem no_interpolant (n : Net) :
    ¬ ∀ (x : Fin 6) (y : Fin 5), output n x.val ((y.val:ℝ)/4) = target x y := by
  intro h
  have bn : n.b ≠ 0 := by
    intro b
    have u := h 0 0
    have v := h 0 4
    norm_num [output,target,b] at u v
    linarith
  obtain ⟨l,lines⟩ := four_lines n
  have plate (i : Fin 5) : ∃ j, (l j).2 = (i.val:ℝ)+2 := by
    let t (y : Fin 5) := n.a * (i.val+1:ℝ) + n.b * ((y.val:ℝ)/4) + n.c
    have hit (y : Fin 5) : profile n (t y) = (i.val:ℝ)+2 := by
      have := h i.succ y
      norm_num [t,output,target,Fin.val_succ,Nat.cast_add,Nat.cast_one,add_assoc] at this ⊢
      exact this
    choose j hj using fun y => lines (t y)
    obtain ⟨x,y,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt j (by decide)
    have xy : t x ≠ t y := by
      intro e
      apply ne
      apply Fin.ext
      have z : n.b * ((x.val:ℝ)/4 - (y.val:ℝ)/4) = 0 := by dsimp [t] at e; linarith
      have := (mul_eq_zero.mp z).resolve_left bn
      exact_mod_cast (show (x.val:ℝ) = y.val by linarith)
    have h1 := (hj x).symm.trans (hit x)
    have h2 := (hj y).symm.trans (hit y)
    rw [eq] at h1
    unfold value at h1 h2
    have z : (l (j y)).1 * (t x - t y) = 0 := by linarith
    have slope := (mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr xy)
    exact ⟨j y,by simpa [slope] using h2⟩
  choose j hj using plate
  obtain ⟨x,y,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt j (by decide)
  have h1 := hj x
  rw [eq,hj y] at h1
  exact ne (Fin.ext (by exact_mod_cast (show (x.val:ℝ) = y.val by linarith)))

theorem loss_pos (n : Net) : 0 < loss n := by
  have nonneg : 0 ≤ loss n := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply lt_of_le_of_ne nonneg
  intro eq
  apply no_interpolant n
  intro x y
  have row := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp
    (show (∑ i : Fin 6, ∑ j : Fin 5, (output n i.val ((j.val:ℝ)/4) - target i j)^2) = 0 from eq.symm) x (Finset.mem_univ _)
  have cell := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp row y (Finset.mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp cell)

def near (e : ℝ) : Net := ⟨1,e,0,1,0,1,-e,1/e,1-1/e,0⟩

theorem approximation {e : ℝ} (he : 0 < e) (h1 : e < 1) : loss (near e) ≤ 30*e^2 := by
  have bound (x : Fin 6) (y : Fin 5) : (output (near e) x.val ((y.val:ℝ)/4)-target x y)^2 ≤ e^2 := by
    let t : ℝ := (y.val:ℝ)/4
    have lo : 0 ≤ t := by dsimp [t]; positivity
    have hi : t ≤ 1 := by
      have : (y.val:ℝ) ≤ 4 := by exact_mod_cast (show y.val ≤ 4 by omega)
      dsimp [t]; linarith
    have pos : 0 ≤ (x.val:ℝ)+e*t := add_nonneg (Nat.cast_nonneg _) (mul_nonneg he.le lo)
    change (output (near e) x.val t - target x y)^2 ≤ e^2
    simp only [output,near,profile,one_mul,add_zero,max_eq_right pos,target]
    by_cases hx : x.val = 0
    · simp only [hx,Nat.cast_zero,zero_add,ite_true]
      rw [max_eq_left (show e*t + -e ≤ 0 by nlinarith [mul_nonneg he.le (sub_nonneg.mpr hi)])]
      change (1/e*(e*t)+(1-1/e)*0-t)^2 ≤ e^2
      rw [show 1/e*(e*t) = t by field_simp]
      simpa using sq_nonneg e
    · have hx' : (1:ℝ) ≤ x.val := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hx)
      rw [max_eq_right (show 0 ≤ x.val+e*t + -e by linarith [mul_nonneg he.le lo])]
      simp only [hx,ite_false]
      have err : 1/e*(x.val+e*t)+(1-1/e)*(x.val+e*t + -e)-(x.val+1) = e*(t-1) := by
        field_simp; ring
      rw [err,mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [mul_nonneg lo (sub_nonneg.mpr hi)])
  calc loss (near e) ≤ ∑ _ : Fin 6, ∑ _ : Fin 5, e^2 :=
         Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => bound x y
       _ = _ := by simp; ring

/-- The 30 examples have zero squared-loss infimum, with strict positive
loss at every possible network parameter vector. -/
theorem nonattainment : sInf (Set.range loss) = 0 ∧ ∀ n, 0 < loss n := by
  refine ⟨IsGLB.csInf_eq ⟨?_,?_⟩ ⟨_,near 1,rfl⟩,loss_pos⟩
  · rintro _ ⟨n,rfl⟩
    exact (loss_pos n).le
  · intro b hb
    by_contra! h
    let e := min (b/60) (1/2)
    have ep : 0 < e := lt_min (by linarith) (by norm_num)
    have eh : e ≤ 1/2 := min_le_right _ _
    have eb : e ≤ b/60 := min_le_left _ _
    have upper := approximation ep (by linarith : e < 1)
    have lower := hb (Set.mem_range_self (near e))
    nlinarith [mul_nonneg ep.le (sub_nonneg.mpr eh)]

end
end FiniteDataRelu
