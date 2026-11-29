module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

section

namespace TianCone
noncomputable section
open Real Set

def h0 (x : ℝ) := sin x + (π-x)*cos x
def g0 (x : ℝ) := (π-x)*sin x
def A (b : ℝ) := π^2-(h0 b)^2
def B (b : ℝ) := g0 b*h0 b
def C (b : ℝ) := π*g0 b
def D (b : ℝ) := B b - C b*cos b
def P (b : ℝ) := A b - C b*sin b
def q (x : ℝ) := x*cos x/sin x
def q1 (x : ℝ) := (sin x*cos x-x)/(sin x)^2

theorem h_deriv (x : ℝ) : HasDerivAt h0 (-g0 x) x := by
  convert (hasDerivAt_sin x).add (((hasDerivAt_id x).const_sub π).mul (hasDerivAt_cos x)) using 1 <;> first | rfl | (dsimp [h0,g0]; ring)

theorem g_deriv (x : ℝ) : HasDerivAt g0 ((π-x)*cos x-sin x) x := by
  convert ((hasDerivAt_id x).const_sub π).mul (hasDerivAt_sin x) using 1 <;> first | rfl | (dsimp [g0]; ring)

theorem g_positive {x : ℝ} (hx : x ∈ Ioo 0 π) : 0 < g0 x :=
  mul_pos (sub_pos.mpr hx.2) (sin_pos_of_pos_of_lt_pi hx.1 hx.2)

theorem h_decreasing : StrictAntiOn h0 (Icc 0 π) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc ..) (fun x _ => (h_deriv x).continuousAt.continuousWithinAt)
  rw [interior_Icc]
  intro x hx
  rw [(h_deriv x).deriv]
  exact neg_neg_of_pos (g_positive hx)

theorem h_bounds {x : ℝ} (hx : x ∈ Ioo 0 π) : 0 < h0 x ∧ h0 x < π := by
  constructor
  · simpa [h0] using h_decreasing (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr pi_pos.le) hx.2
  · simpa [h0] using h_decreasing (left_mem_Icc.mpr pi_pos.le) (Ioo_subset_Icc_self hx) hx.1

theorem sin_sub_pos {x : ℝ} (hx : x ∈ Ioo 0 π) : 0 < sin x-x*cos x := by
  have sm : StrictMonoOn (fun t : ℝ => sin t-t*cos t) (Icc 0 π) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) (by fun_prop)
    rw [interior_Icc]
    intro t ht
    change 0 < deriv (sin - id * cos) t
    rw [((hasDerivAt_sin t).sub ((hasDerivAt_id t).mul (hasDerivAt_cos t))).deriv]
    dsimp
    nlinarith [mul_pos ht.1 (sin_pos_of_pos_of_lt_pi ht.1 ht.2)]
  simpa using sm (left_mem_Icc.mpr pi_pos.le) (Ioo_subset_Icc_self hx) hx.1

theorem D_positive {b : ℝ} (hb : b ∈ Ioo 0 π) : 0 < D b := by
  have e : D b = g0 b*(sin b-b*cos b) := by unfold D B C h0; ring
  rw [e]
  exact mul_pos (g_positive hb) (sin_sub_pos hb)

theorem P_deriv (x : ℝ) : HasDerivAt P
    (sin x*(2*(π-x)*(sin x-x*cos x)+π*sin x)) x := by
  convert ((hasDerivAt_const x (π^2)).sub ((h_deriv x).pow 2)).sub (((g_deriv x).const_mul π).mul (hasDerivAt_sin x)) using 1 <;> first | rfl | (dsimp [P,A,C,h0,g0]; ring)

theorem P_positive {b : ℝ} (hb : b ∈ Ioo 0 π) : 0 < P b := by
  have sm : StrictMonoOn P (Icc 0 π) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) (fun x _ => (P_deriv x).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro x hx
    rw [(P_deriv x).deriv]
    have s := sin_pos_of_pos_of_lt_pi hx.1 hx.2
    exact mul_pos s (add_pos (mul_pos (mul_pos two_pos (sub_pos.mpr hx.2)) (sin_sub_pos hx)) (mul_pos pi_pos s))
  simpa [P,A,C,g0,h0] using sm (left_mem_Icc.mpr pi_pos.le) (Ioo_subset_Icc_self hb) hb.1

theorem sin_cos_lt {x : ℝ} (hx : x ∈ Ioo 0 π) : sin x*cos x < x := by
  have s := sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have l := sin_lt hx.1
  nlinarith [mul_nonneg s.le (sub_nonneg.mpr (cos_le_one x))]

theorem q_deriv {x : ℝ} (s : sin x ≠ 0) : HasDerivAt q (q1 x) x := by
  convert (((hasDerivAt_id x).mul (hasDerivAt_cos x)).div (hasDerivAt_sin x) s) using 1 <;> try rfl
  dsimp [q,q1] <;> try rfl
  field_simp
  linear_combination x*(sin_sq_add_cos_sq x)

theorem q1_deriv {x : ℝ} (s : sin x ≠ 0) :
    HasDerivAt q1 (2*(x*cos x-sin x)/(sin x)^3) x := by
  convert ((((hasDerivAt_sin x).mul (hasDerivAt_cos x)).sub (hasDerivAt_id x)).div ((hasDerivAt_sin x).pow 2) (pow_ne_zero _ s)) using 1 <;> try rfl
  dsimp [q1] <;> try rfl
  field_simp
  linear_combination sin x*(sin_sq_add_cos_sq x)

theorem q_decreasing : StrictAntiOn q (Ioo 0 π) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo ..) (fun x h => (q_deriv (sin_pos_of_pos_of_lt_pi h.1 h.2).ne').continuousAt.continuousWithinAt)
  rw [isOpen_Ioo.interior_eq]
  intro x h
  rw [(q_deriv (sin_pos_of_pos_of_lt_pi h.1 h.2).ne').deriv]
  exact div_neg_of_neg_of_pos (sub_neg.mpr (sin_cos_lt h)) (sq_pos_of_pos (sin_pos_of_pos_of_lt_pi h.1 h.2))

theorem q1_decreasing : StrictAntiOn q1 (Ioo 0 π) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo ..) (fun x h => (q1_deriv (sin_pos_of_pos_of_lt_pi h.1 h.2).ne').continuousAt.continuousWithinAt)
  rw [isOpen_Ioo.interior_eq]
  intro x h
  rw [(q1_deriv (sin_pos_of_pos_of_lt_pi h.1 h.2).ne').deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos (by linarith [sin_sub_pos h])) (pow_pos (sin_pos_of_pos_of_lt_pi h.1 h.2) _)

end
end TianCone

end

section

namespace TianCone
noncomputable section
open Real Set

def h (x : ℝ) := sin (arccos (cos x)) + (π - arccos (cos x))*cos x
def g (x : ℝ) := (π - arccos (cos x))*sin x
def F (b x : ℝ) := A b*g x + B b*h x - C b*h (x-b)

theorem h_principal {x : ℝ} (hx : x ∈ Icc 0 π) : h x = h0 x := by
  simp [h,h0,arccos_cos hx.1 hx.2]

theorem g_principal {x : ℝ} (hx : x ∈ Icc 0 π) : g x = g0 x := by
  simp [g,g0,arccos_cos hx.1 hx.2]

theorem h_neg (x : ℝ) : h (-x) = h x := by simp [h]
theorem h_flip (x : ℝ) : h (2*π-x) = h x := by simp [h,cos_two_pi_sub]
theorem g_flip (x : ℝ) : g (2*π-x) = -g x := by simp [g,cos_two_pi_sub,sin_two_pi_sub]
theorem F_b {b : ℝ} (hb : b ∈ Icc 0 π) : F b b = 0 := by
  rw [F,sub_self,h_principal hb,g_principal hb,h_principal (left_mem_Icc.mpr pi_pos.le)]
  simp [A,B,C,h0]; ring

theorem F_zero {b : ℝ} (hb : b ∈ Icc 0 π) : F b 0 = 0 := by
  simp only [F,zero_sub,h_neg,h_principal hb,g,g0,sin_zero,mul_zero,zero_add,
    h_principal (left_mem_Icc.mpr pi_pos.le)]
  simp [B,C,h0]; ring

def exterior (b t : ℝ) :=
    P b*t+D b-C b*b*sin b - D b*(t+π)*cos t/sin t

theorem exterior_identity {b t : ℝ} (hb : b ∈ Ioo 0 π) (ht : 0 < t) (hle : t ≤ π-b) :
    F b (π-t) = sin t*exterior b t := by
  have htπ : t < π := by linarith [hb.1]
  have ss := (sin_pos_of_pos_of_lt_pi ht htπ).ne'
  rw [F,g_principal ⟨by linarith,by linarith⟩,h_principal ⟨by linarith,by linarith⟩,
    h_principal ⟨by linarith,by linarith [hb.1]⟩]
  simp only [exterior,P,D,g0,h0,sin_pi_sub,cos_pi_sub,show π-t-b=π-(t+b) by ring,
    sin_add,cos_add]
  unfold B C g0 h0
  field_simp
  ring

def interiorValue (b x : ℝ) := π*A b+B b-C b*((π-b)*sin b-cos b) -
    (A b+C b*sin b)*x - (B b+C b*cos b)*q x

theorem interior_identity {b x : ℝ} (hb : b ∈ Ioo 0 π) (hx : 0 < x) (hle : x ≤ b) :
    F b x = sin x*interiorValue b x := by
  have ss := (sin_pos_of_pos_of_lt_pi hx (hle.trans_lt hb.2)).ne'
  rw [F,g_principal ⟨hx.le,hle.trans hb.2.le⟩,h_principal ⟨hx.le,hle.trans hb.2.le⟩,
    show x-b= -(b-x) by ring,h_neg,h_principal ⟨by linarith,by linarith [hb.2]⟩]
  simp only [interiorValue,q,g0,h0,sin_sub,cos_sub]
  unfold B C g0 h0
  field_simp
  ring

theorem opposite_identity {b t : ℝ} (hb : b ∈ Ioo 0 π) (ht : 0 ≤ t) (hle : t ≤ b) :
    F b (π+t) = -A b*t*sin t + B b*(sin t-t*cos t) - C b*h0 (π+t-b) := by
  rw [F,show π+t=2*π-(π-t) by ring,g_flip,h_flip,g_principal ⟨by linarith [hb.2],by linarith⟩,
    h_principal ⟨by linarith [hb.2],by linarith⟩,show 2*π-(π-t)-b=π+t-b by ring,
    h_principal ⟨by linarith [hb.2],by linarith⟩]
  simp [g0,h0,sin_pi_sub,cos_pi_sub]; ring

def finalValue (b z : ℝ) := -P b*(π-z)+D b*(1-q z)-C b*b*sin b

theorem final_identity {b z : ℝ} (hb : b ∈ Ioo 0 π) (hz : 0 < z) (hle : z ≤ π-b) :
    F b (2*π-z) = sin z*finalValue b z := by
  have zlt : z < π := by linarith [hb.1]
  have ss := (sin_pos_of_pos_of_lt_pi hz zlt).ne'
  rw [F,g_flip,h_flip,g_principal ⟨hz.le,zlt.le⟩,h_principal ⟨hz.le,zlt.le⟩,
    show 2*π-z-b = 2*π-(z+b) by ring,h_flip,h_principal ⟨by linarith [hb.1],by linarith⟩]
  simp only [finalValue,P,D,q,g0,h0,sin_add,cos_add]
  unfold B C g0 h0
  field_simp
  ring

end
end TianCone

end

section

namespace TianCone
noncomputable section
open Real Set

theorem exterior_deriv {b t : ℝ} (s : sin t ≠ 0) :
    HasDerivAt (exterior b) (P b+D b*((t+π)-sin t*cos t)/(sin t)^2) t := by
  have h := ((((hasDerivAt_id t).const_mul (P b)).add_const (D b)).sub_const (C b*b*sin b)).sub
    (((((hasDerivAt_id t).add_const π).const_mul (D b)).mul (hasDerivAt_cos t)).div (hasDerivAt_sin t) s)
  convert h using 1 <;> try rfl
  dsimp
  field_simp
  linear_combination -D b*(t+π)*(sin_sq_add_cos_sq t)

theorem exterior_increasing {b : ℝ} (hb : b ∈ Ioo 0 π) : StrictMonoOn (exterior b) (Ioo 0 π) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo ..) (fun x hx => (exterior_deriv (b:=b)
    (sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne').continuousAt.continuousWithinAt)
  rw [isOpen_Ioo.interior_eq]
  intro t ht
  rw [(exterior_deriv (sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne').deriv]
  exact add_pos (P_positive hb) (div_pos (mul_pos (D_positive hb) (by linarith [sin_cos_lt ht,pi_pos]))
    (sq_pos_of_pos (sin_pos_of_pos_of_lt_pi ht.1 ht.2)))

theorem first_exterior {b x : ℝ} (hb : b ∈ Ioo 0 π) (bx : b < x) (xp : x < π) : F b x < 0 := by
  have hpb : π-b ∈ Ioo 0 π := ⟨by linarith [hb.2],by linarith [hb.1]⟩
  have hpx : π-x ∈ Ioo 0 π := ⟨by linarith,by linarith [hb.1]⟩
  have base := exterior_identity hb hpb.1 le_rfl
  rw [sub_sub_cancel,F_b (Ioo_subset_Icc_self hb)] at base
  have zero : exterior b (π-b)=0 :=
    (mul_eq_zero.mp base.symm).resolve_left (sin_pos_of_pos_of_lt_pi hpb.1 hpb.2).ne'
  have cmp := exterior_increasing hb hpx hpb (by linarith)
  rw [zero] at cmp
  have ident := exterior_identity hb hpx.1 (by linarith)
  rw [sub_sub_cancel] at ident
  rw [ident]
  exact mul_neg_of_pos_of_neg (sin_pos_of_pos_of_lt_pi hpx.1 hpx.2) cmp

def innerSlope (b x : ℝ) := -(A b+C b*sin b)-(B b+C b*cos b)*q1 x

theorem interior_deriv {b x : ℝ} (s : sin x ≠ 0) :
    HasDerivAt (interiorValue b) (innerSlope b x) x := by
  have h := (((hasDerivAt_id x).const_mul (A b+C b*sin b)).const_sub
    (π*A b+B b-C b*((π-b)*sin b-cos b))).sub ((q_deriv s).const_mul (B b+C b*cos b))
  convert h using 1 <;> first | rfl | (dsimp [innerSlope]; ring)

theorem slope_at_boundary {b : ℝ} (hb : b ∈ Ioo 0 π) : innerSlope b b < 0 := by
  have s := sin_pos_of_pos_of_lt_pi hb.1 hb.2
  have e : innerSlope b b = -(P b+D b*(2*π-b+sin b*cos b)/(sin b)^2) := by
    unfold innerSlope P D B C A g0 h0 q1
    field_simp
    linear_combination -2*π*sin b*(π-b)*(sin_sq_add_cos_sq b)
  have hu : π-b ∈ Ioo 0 π := ⟨by linarith [hb.2],by linarith [hb.1]⟩
  have cmp := sin_cos_lt hu
  rw [sin_pi_sub,cos_pi_sub] at cmp
  rw [e]
  exact neg_neg_of_pos (add_pos (P_positive hb) (div_pos (mul_pos (D_positive hb) (by linarith [pi_pos])) (sq_pos_of_pos s)))

theorem slope_negative {b x : ℝ} (hb : b ∈ Ioo 0 π) (hx : 0 < x) (lt : x < b) : innerSlope b x < 0 := by
  have xx : x ∈ Ioo 0 π := ⟨hx,lt.trans hb.2⟩
  have qq : q1 x < 0 := div_neg_of_neg_of_pos (sub_neg.mpr (sin_cos_lt xx))
    (sq_pos_of_pos (sin_pos_of_pos_of_lt_pi hx xx.2))
  by_cases h : 0 ≤ B b + C b*cos b
  · have qle := q1_decreasing xx hb lt
    have sb := slope_at_boundary hb
    unfold innerSlope at *
    linarith [mul_le_mul_of_nonneg_left qle.le h]
  · have s := sin_pos_of_pos_of_lt_pi hb.1 hb.2
    have c : 0 < C b := mul_pos pi_pos (g_positive hb)
    have pa := P_positive hb
    unfold P at pa
    unfold innerSlope
    nlinarith [mul_pos c s,mul_nonneg (neg_nonneg.mpr (le_of_not_ge h)) (neg_nonneg.mpr qq.le)]

theorem interior_positive {b x : ℝ} (hb : b ∈ Ioo 0 π) (hx : 0 < x) (lt : x < b) : 0 < F b x := by
  have xb : x ≤ b := lt.le
  have sm : StrictAntiOn (interiorValue b) (Icc x b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) (fun t ht => (interior_deriv (b:=b)
      (sin_pos_of_pos_of_lt_pi (hx.trans_le ht.1) (ht.2.trans_lt hb.2)).ne').continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro y hy
    rw [(interior_deriv (sin_pos_of_pos_of_lt_pi (hx.trans hy.1) (hy.2.trans hb.2)).ne').deriv]
    exact slope_negative hb (hx.trans hy.1) hy.2
  have bval := interior_identity hb hb.1 le_rfl
  rw [F_b (Ioo_subset_Icc_self hb)] at bval
  have zero := (mul_eq_zero.mp bval.symm).resolve_left (sin_pos_of_pos_of_lt_pi hb.1 hb.2).ne'
  have rise := sm (left_mem_Icc.mpr xb) (right_mem_Icc.mpr xb) lt
  rw [zero] at rise
  rw [interior_identity hb hx xb]
  exact mul_pos (sin_pos_of_pos_of_lt_pi hx (lt.trans hb.2)) rise

end
end TianCone

end

section

namespace TianCone
noncomputable section
open Real Set

def w (t : ℝ) := 1/t - cos t/sin t

theorem w_increasing : StrictMonoOn w (Ioo 0 π) := by
  have der (t) (ht : t ∈ Ioo 0 π) : HasDerivAt w
      (1/(sin t)^2 - 1/t^2) t := by
    have s := (sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
    have hh := ((hasDerivAt_const t (1:ℝ)).div (hasDerivAt_id t) ht.1.ne').sub
      ((hasDerivAt_cos t).div (hasDerivAt_sin t) s)
    convert hh using 1 <;> try rfl
    dsimp
    field_simp
    linear_combination -(sin_sq_add_cos_sq t)
  apply strictMonoOn_of_deriv_pos (convex_Ioo ..) (fun t ht => (der t ht).continuousAt.continuousWithinAt)
  rw [isOpen_Ioo.interior_eq]
  intro t ht
  rw [(der t ht).deriv]
  have s := sin_pos_of_pos_of_lt_pi ht.1 ht.2
  exact sub_pos.mpr (one_div_lt_one_div_of_lt (sq_pos_of_pos s) (by nlinarith [sin_lt ht.1,sq_nonneg (t-sin t)]))

theorem boundary_gap {b : ℝ} (hb : b ∈ Ioo 0 π) : B b*w b < A b := by
  have hs := sin_pos_of_pos_of_lt_pi hb.1 hb.2
  have he : A b-B b*w b = π^2 - π*h0 b*sin b/b := by
    unfold w B A h0 g0
    field_simp [hs.ne',hb.1.ne']
    ring
  have h1 := (h_bounds hb).2
  have h2 := sin_lt hb.1
  have hh := mul_lt_mul h1 h2.le hs pi_pos.le
  have rhs : π*h0 b*sin b/b < π^2 := by
    rw [div_lt_iff₀ hb.1]
    nlinarith [mul_lt_mul_of_pos_left hh pi_pos]
  linarith

theorem opposite_sign {b t : ℝ} (hb : b ∈ Ioo 0 π) (ht : 0 ≤ t) (hle : t ≤ b) :
    F b (π+t) < 0 := by
  rw [opposite_identity hb ht hle]
  have c : 0 < C b := mul_pos pi_pos (g_positive hb)
  have hv : π+t-b ∈ Icc 0 π := ⟨by linarith [hb.2],by linarith⟩
  have last : 0 ≤ h0 (π+t-b) := by
    have m := h_decreasing.antitoneOn hv (right_mem_Icc.mpr pi_pos.le) hv.2
    simpa [h0] using m
  rcases ht.eq_or_lt with rfl | ht
  · have hv' : π+0-b ∈ Ioo 0 π := ⟨by linarith [hb.2],by linarith [hb.1]⟩
    simpa using mul_pos c (h_bounds hv').1
  have s := sin_pos_of_pos_of_lt_pi ht (hle.trans_lt hb.2)
  have bpos : 0 < B b := mul_pos (g_positive hb) (h_bounds hb).1
  have bound := (mul_le_mul_of_nonneg_left
    (w_increasing.monotoneOn ⟨ht,hle.trans_lt hb.2⟩ hb hle) bpos.le).trans_lt (boundary_gap hb)
  have eq : -A b*t*sin t+B b*(sin t-t*cos t) = (B b*w t-A b)*(t*sin t) := by
    unfold w; field_simp [ht.ne',s.ne']; ring
  rw [eq]
  exact sub_neg_of_lt (lt_of_lt_of_le (mul_neg_of_neg_of_pos (sub_neg.mpr bound) (mul_pos ht s))
    (mul_nonneg c.le last))

theorem final_exterior {b z : ℝ} (hb : b ∈ Ioo 0 π) (hz : 0 < z) (hle : z ≤ π-b) :
    F b (2*π-z) < 0 := by
  have zπ : z < π := by linarith [hb.1]
  have ep : π-b ∈ Ioo 0 π := ⟨by linarith [hb.2],by linarith [hb.1]⟩
  have neg := opposite_sign hb hb.1.le le_rfl
  have base := final_identity hb ep.1 le_rfl
  rw [show 2*π-(π-b)=π+b by ring] at base
  rw [base] at neg
  have eneg : finalValue b (π-b) < 0 := by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonneg (sin_pos_of_pos_of_lt_pi ep.1 ep.2).le hn)) neg
  have qle := q_decreasing.antitoneOn ⟨hz,zπ⟩ ep hle
  have small : finalValue b z ≤ finalValue b (π-b) := by
    unfold finalValue
    nlinarith only [mul_nonneg (P_positive hb).le (sub_nonneg.mpr hle),
      mul_nonneg (D_positive hb).le (sub_nonneg.mpr qle)]
  rw [final_identity hb hz hle]
  exact mul_neg_of_pos_of_neg (sin_pos_of_pos_of_lt_pi hz zπ) (small.trans_lt eneg)

/-- Residual after two-ray interpolation, in the positively oriented angles of
Tian's equations (11)–(14). The removed component proportional to h(x)
is reproduced exactly by the two-ray interpolant. -/
def residual (b x : ℝ) := sin b * (g x - g0 b*(π*h (x-b)-h0 b*h x)/(π^2-(h0 b)^2))

theorem residual_formula {b : ℝ} (hb : b ∈ Ioo 0 π) (x : ℝ) :
    residual b x = (sin b/A b)*F b x := by
  have a : 0 < A b := by
    unfold A
    nlinarith [mul_pos (sub_pos.mpr (h_bounds hb).2) (add_pos pi_pos (h_bounds hb).1)]
  unfold residual F B C
  change _ = sin b / A b * _
  change sin b * (g x - g0 b*(π*h (x-b)-h0 b*h x)/A b) = _
  field_simp [a.ne']; ring

/-- Tian's in-plane cone-sign conjecture for every noncollinear opening. The
angles are expressed in the orientation starting at the first ray. Choosing the
other ray first and reversing orientation gives the same assertion for L21. -/
theorem cone_sign {b : ℝ} (hb : 0 < b) (bp : b < π) :
    residual b 0 = 0 ∧ residual b b = 0 ∧
    (∀ x ∈ Ioo 0 b, 0 < residual b x) ∧ (∀ x ∈ Ioo b (2*π), residual b x < 0) := by
  have openB : b ∈ Ioo 0 π := ⟨hb,bp⟩
  have a : 0 < A b := by
    unfold A
    nlinarith [mul_pos (sub_pos.mpr (h_bounds openB).2) (add_pos pi_pos (h_bounds openB).1)]
  have front := div_pos (sin_pos_of_pos_of_lt_pi hb bp) a
  simp only [residual_formula openB,F_zero (Ioo_subset_Icc_self openB),F_b (Ioo_subset_Icc_self openB),mul_zero,true_and]
  constructor
  · intro x hx; exact mul_pos front (interior_positive openB hx.1 hx.2)
  · intro x hx
    apply mul_neg_of_pos_of_neg front
    by_cases below : x < π
    · exact first_exterior openB hx.1 below
    by_cases middle : x ≤ π+b
    · simpa using opposite_sign openB (t:=x-π) (by linarith) (by linarith)
    · have f := final_exterior openB (z:=2*π-x) (by linarith [hx.2]) (by linarith)
      simpa only [sub_sub_cancel] using f
end
end TianCone

end
