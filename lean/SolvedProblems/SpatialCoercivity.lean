module

public import SolvedProblems.SpatialTailIntegrals

@[expose] public section
noncomputable section
namespace SpatialPowerQuantiles
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology
variable {d : ℕ} (P : Measure (Space d)) [IsProbabilityMeasure P]

theorem centered_integrable {p : ℝ} (hp : 2≤p) (hp' : p≤3)
    (moment : Integrable (fun x : Space d => ‖x‖^2) P) {w : Space d} (hw : ‖w‖≤1) (c : Space d) :
    Integrable (fun x => loss p w (x-c)-loss p w x) P := by
  let K := 2*p*‖c‖
  have hi : Integrable (fun x : Space d => K*(3*(1+‖x‖^2+‖c‖^2))) P :=
    ((((integrable_const (1:ℝ)).add moment).add (integrable_const (‖c‖^2))).const_mul 3).const_mul K
  have sm : Continuous (fun x : Space d => loss p w (x-c)-loss p w x) :=
    ((loss_continuous hp w).comp (continuous_id.sub continuous_const)).sub (loss_continuous hp w)
  apply hi.mono' sm.aestronglyMeasurable
  filter_upwards with x
  let L := 1+‖x‖+‖c‖
  have hl : 1≤L := by dsimp [L]; linarith [norm_nonneg x,norm_nonneg c]
  have dxy := loss_difference hp hw (x:=x-c) (y:=x) (L:=L)
    (by dsimp [L]; linarith [norm_sub_le x c]) (by dsimp [L]; linarith [norm_nonneg c])
  rw [sub_sub_cancel_left,norm_neg] at dxy
  have hpow : L^(p-1) ≤ L^2 := by
    simpa using (Real.rpow_le_rpow_of_exponent_le hl (by linarith : p-1≤(2:ℝ)))
  have hpoly : L^2 ≤ 3*(1+‖x‖^2+‖c‖^2) := by
    dsimp [L]; nlinarith [sq_nonneg (‖x‖-‖c‖),sq_nonneg (1-‖x‖),sq_nonneg (1-‖c‖)]
  rw [Real.norm_eq_abs]
  have mult := mul_le_mul_of_nonneg_left (hpow.trans hpoly) (show 0≤2*p*‖c‖ by positivity)
  exact dxy.trans (by dsimp [K]; linarith only [mult])

theorem pair_lower {p : ℝ} (hp : 2≤p) (hp' : p≤3) {w c : Space d} (hw : ‖w‖≤1)
    (hR : 0<‖c‖) (z : Space d × Space d) :
    coefficient p*(transverse w (z.1-z.2)-pairError ‖c‖ z) ≤
      2*(((loss p w (z.1-c)-loss p w z.1)/‖c‖^(p-2)+errorBound p ‖c‖ z.1)+
         ((loss p w (z.2-c)-loss p w z.2)/‖c‖^(p-2)+errorBound p ‖c‖ z.2)) := by
  have A := normalized_lower hp hp' hw hR z.1
  have B := normalized_lower hp hp' hw hR z.2
  have pos : 0≤ coefficient p := by unfold coefficient; positivity
  have ln (x : Space d) : 0≤localTransverse p w c x := by
    unfold localTransverse; split_ifs <;> first | exact mul_nonneg pos (transverse_nonneg hw _) | exact le_rfl
  by_cases h : ‖z.1‖≤‖c‖/2 ∧ ‖z.2‖≤‖c‖/2
  · simp [pairError,h]
    simp [localTransverse,h.1] at A
    simp [localTransverse,h.2] at B
    have q := transverse_pair hw (z.1-c) (z.2-c)
    rw [sub_sub_sub_cancel_right] at q
    linarith [mul_le_mul_of_nonneg_left q pos]
  · rw [pairError,if_neg h]
    have qb := pair_bound hw z
    rw [Real.norm_eq_abs,abs_of_nonneg (transverse_nonneg hw _)] at qb
    linarith [mul_nonpos_of_nonneg_of_nonpos pos (sub_nonpos.mpr qb),ln z.1,ln z.2]

theorem integral_lower {p : ℝ} (hp : 2≤p) (hp' : p≤3) (moment : Integrable (fun x : Space d => ‖x‖^2) P)
    {w c : Space d} (hw : ‖w‖≤1) (hR : 0<‖c‖) :
    coefficient p*(variance P w-∫ z, pairError ‖c‖ z ∂P.prod P) ≤
      4*(objective P p w c/‖c‖^(p-2)+∫ x, errorBound p ‖c‖ x ∂P) := by
  let H (x : Space d) := (loss p w (x-c)-loss p w x)/‖c‖^(p-2)+errorBound p ‖c‖ x
  have hi : Integrable H P := ((centered_integrable P hp hp' moment hw c).div_const _).add
    (error_integrable P hp hR moment)
  have hf := (pair_integrable P moment).mono' (pair_cont w).aestronglyMeasurable (.of_forall (pair_bound hw))
  have ab := integral_mono ((hf.sub (pairError_integrable P moment ‖c‖)).const_mul (coefficient p))
    (((hi.comp_fst P).add (hi.comp_snd P)).const_mul 2) (pair_lower hp hp' hw hR)
  change (∫ z, coefficient p*(transverse w (z.1-z.2)-pairError ‖c‖ z) ∂P.prod P) ≤
    ∫ z, 2*(H z.1 + H z.2) ∂P.prod P at ab
  rw [integral_const_mul,integral_sub hf (pairError_integrable P moment ‖c‖),
    integral_const_mul,integral_add (hi.comp_fst P) (hi.comp_snd P),integral_fun_fst,integral_fun_snd] at ab
  simp only [probReal_univ,one_smul] at ab
  have hx : (∫ x, H x ∂P) = objective P p w c/‖c‖^(p-2)+∫ x, errorBound p ‖c‖ x ∂P := by
    unfold H objective
    rw [integral_add ((centered_integrable P hp hp' moment hw c).div_const _) (error_integrable P hp hR moment),
      integral_div]
  rw [hx] at ab
  unfold variance
  linarith only [ab]

/-- The centered loss tends to infinity uniformly in every direction of the closed unit ball,
assuming exactly a finite second moment and absence of affine-line concentration. -/
theorem uniform_coercivity {p : ℝ} (hp : 2<p) (hp' : p<3)
    (moment : Integrable (fun x : Space d => ‖x‖^2) P) (nonlin : Noncollinear P) :
    ∀ A : ℝ, ∃ R : ℝ, ∀ w c : Space d, ‖w‖≤1 → R≤‖c‖ → A≤objective P p w c := by
  obtain ⟨v,hv,hvmin⟩ := variance_floor P moment nonlin
  have co : 0<coefficient p := by unfold coefficient; positivity
  intro A
  have e := (error_limit P hp moment).eventually_lt_const (show 0<coefficient p*v/16 by positivity)
  have q := (pairError_limit P moment).eventually_lt_const (show 0<v/2 by positivity)
  have a := (tendsto_rpow_atTop (sub_pos.mpr hp)).eventually_ge_atTop (A/(coefficient p*v/16))
  obtain ⟨R,hR⟩ := eventually_atTop.1 ((eventually_gt_atTop (0:ℝ)).and (e.and (q.and a)))
  refine ⟨R,fun w c hw hc => ?_⟩
  obtain ⟨hr,he,hq,ha⟩ := hR ‖c‖ hc
  have lb := integral_lower P hp.le hp'.le moment hw hr
  have low : coefficient p*v/16 ≤ objective P p w c/‖c‖^(p-2) := by
    nlinarith [mul_le_mul_of_nonneg_left (hvmin w hw) co.le,mul_lt_mul_of_pos_left hq co]
  exact ((div_le_iff₀ (by positivity : 0<coefficient p*v/16)).mp ha).trans
    (by simpa [mul_comm] using (le_div_iff₀ (Real.rpow_pos_of_pos hr _)).mp low)

end SpatialPowerQuantiles
