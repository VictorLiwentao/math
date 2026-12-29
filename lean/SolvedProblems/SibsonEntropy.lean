module

public import SolvedProblems.SibsonKL

/-! The entropy consequences of the hinge order, including Shannon entropy
when both log moments are integrable. Small and large thresholds are
integrated separately so no difference of infinite integrals is used. -/

@[expose] public section
noncomputable section
namespace RadialMixture.Sibson
open MeasureTheory Set Filter
open scoped ENNReal Topology

def hi (x : ℝ) := if x ≤ 1 then 0 else x * Real.log x - x + 1
def lo (x : ℝ) := if x ≤ 1 then x - x * Real.log x else 1

theorem log_nn {x : ℝ} (hx : 0≤x) : 0 ≤ x * Real.log x - x + 1 := by
  rcases hx.eq_or_lt with h|h
  · simp [←h]
  have k := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at k
  nlinarith [mul_le_mul_of_nonneg_left k h.le,mul_inv_cancel₀ h.ne']

theorem hi_nn {x : ℝ} (hx : 0≤x) : 0 ≤ hi x := by
  unfold hi
  split
  · exact le_rfl
  · exact log_nn hx

theorem lo_nn {x : ℝ} (hx : 0≤x) : 0 ≤ lo x := by
  unfold lo
  split
  next h => linarith [mul_nonpos_of_nonneg_of_nonpos hx (Real.log_nonpos hx h)]
  next => norm_num

def over (b r : ℝ) := if b ≤ 1 then 0 else hinge b r
def under (b r : ℝ) := if b ≤ 1 then min r b else 0
def cost (φ : ℝ → ℝ → ℝ) (r : ℝ) :=
  ∫⁻ b in Ioi (0:ℝ), ENNReal.ofReal b⁻¹ * ENNReal.ofReal (φ b r)

theorem cost_hi {r : ℝ} (hr : 0 ≤ r) : cost over r = ENNReal.ofReal (hi r) := by
  have e (t : ℝ) : over t r = gap t 1 (max r 1) := by
    unfold over gap hinge
    split
    next h => rw [max_eq_right (sub_nonpos.mpr (h.trans (le_max_right _ _)))]
    next h =>
      rcases le_total r 1 with a|a
      · rw [max_eq_right a,max_eq_right (sub_nonpos.mpr (a.trans (not_le.mp h).le)),
          max_eq_right (sub_nonpos.mpr (not_le.mp h).le)]
      · rw [max_eq_left a]
  unfold cost
  simp_rw [e]
  rw [scalar_gap zero_lt_one (hr.trans (le_max_left _ _)),div_one]
  unfold hi
  split
  next h => simp [max_eq_right h]
  next h => rw [max_eq_left (not_le.mp h).le]

theorem cost_lo {r : ℝ} (hr : 0 ≤ r) : cost under r = ENNReal.ofReal (lo r) := by
  have e (b : ℝ) (hb : 0 < b) :
      gap b 1 (min r 1) + under b r = gap b 1 0 := by
    unfold gap under hinge
    split
    next h =>
      rw [sub_zero,max_eq_left hb.le]
      rcases le_total r b with a|a
      · rw [min_eq_left (a.trans h),min_eq_left a,max_eq_left (sub_nonneg.mpr a)]
        ring
      · rw [min_eq_right a,max_eq_right (sub_nonpos.mpr (le_min a h)),zero_add]
    next h =>
      have a := not_le.mp h
      rw [max_eq_right (sub_nonpos.mpr ((min_le_right _ _).trans a.le)),
        max_eq_right (sub_nonpos.mpr hb.le),add_zero]
  have hmeas : Measurable (fun b : ℝ => ENNReal.ofReal b⁻¹ *
      ENNReal.ofReal (gap b 1 (min r 1))) := by
    unfold gap hinge
    refine Measurable.mul (by fun_prop) (Measurable.ennreal_ofReal ?_)
    exact Measurable.ite (measurableSet_le measurable_id measurable_const) (by fun_prop) (by fun_prop)
  have hm := le_min hr zero_le_one
  have g := scalar_gap zero_lt_one hm
  rw [div_one] at g
  have eq : ENNReal.ofReal (min r 1 * Real.log (min r 1) - min r 1 + 1) + cost under r = 1 := by
    unfold cost
    rw [←g,←lintegral_add_left hmeas]
    have z := scalar_gap zero_lt_one (le_refl (0:ℝ))
    norm_num at z
    rw [←z]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with b hb
    have a : 0 ≤ under b r := by
      unfold under
      split
      · exact le_min hr (le_of_lt hb)
      · exact le_rfl
    rw [←mul_add,←ENNReal.ofReal_add (gap_nn _ _ _) a,e b hb]
  apply (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp
  rw [eq,←ENNReal.ofReal_add (log_nn hm) (lo_nn hr)]
  rcases le_total r 1 with h|h
  · rw [min_eq_left h,lo,ite_eq_left h]
    ring_nf
    simp
  · rw [min_eq_right h]
    rcases h.eq_or_lt with a|a
    · simp [←a,lo]
    · simp [lo,not_le.mpr a]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {f g : E → ℝ}

theorem transfer_cost {φ : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ}
    (hm : Measurable (Function.uncurry φ))
    (he : ∀ r : ℝ, 0 ≤ r → cost φ r = ENNReal.ofReal (ψ r))
    (hf : Measurable f) (hn : ∀ x,0 ≤ f x) :
    (∫⁻ x, ENNReal.ofReal (ψ (f x))) =
      ∫⁻ b in Ioi (0:ℝ), ENNReal.ofReal b⁻¹ * ∫⁻ x, ENNReal.ofReal (φ b (f x)) := by
  simp_rw [←fun x => he _ (hn x),cost]
  rw [lintegral_lintegral_swap]
  · apply lintegral_congr
    intro b
    exact lintegral_const_mul _ ((hm.comp (measurable_const.prodMk hf)).ennreal_ofReal)
  · apply Measurable.aemeasurable
    exact (by fun_prop : Measurable (fun p : E × ℝ => ENNReal.ofReal p.2⁻¹)).mul
      ((hm.comp (measurable_snd.prodMk (hf.comp measurable_fst))).ennreal_ofReal)

theorem entropy_high (h : Majorizes f g) (hf : Measurable f) (hg : Measurable g)
    (fi : Integrable f) (gi : Integrable g) (fnn : ∀ x,0 ≤ f x) (gnn : ∀ x,0 ≤ g x) :
    (∫⁻ x, ENNReal.ofReal (hi (f x))) ≤ ∫⁻ x, ENNReal.ofReal (hi (g x)) := by
  have hm : Measurable (Function.uncurry over) := by
    unfold Function.uncurry over hinge
    exact Measurable.ite (measurableSet_le measurable_fst measurable_const) (by fun_prop) (by fun_prop)
  rw [transfer_cost hm (fun _ h => cost_hi h) hf fnn,
      transfer_cost hm (fun _ h => cost_hi h) hg gnn]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with b hb
  have p : 0 ≤ b := le_of_lt hb
  by_cases h' : b ≤ 1
  · simp [over,h']
  simp only [over,h',ite_false]
  apply mul_le_mul_right
  rw [← ofReal_integral_eq_lintegral_ofReal (hinge_integrable fi fnn p)
        (ae_of_all _ (fun _ => le_max_right _ _)),
      ← ofReal_integral_eq_lintegral_ofReal (hinge_integrable gi gnn p)
        (ae_of_all _ (fun _ => le_max_right _ _))]
  exact ENNReal.ofReal_le_ofReal (h.2 b p)

theorem minor (h : Majorizes f g) (fi : Integrable f) (gi : Integrable g)
    (fnn : ∀ x,0 ≤ f x) (gnn : ∀ x,0 ≤ g x) {b : ℝ} (p : 0 ≤ b) :
    (∫⁻ x, ENNReal.ofReal (min (g x) b)) ≤ ∫⁻ x, ENNReal.ofReal (min (f x) b) := by
  have eval (v : E → ℝ) (hi : Integrable v) (hn : ∀ x, 0 ≤ v x) :
      (∫⁻ x, ENNReal.ofReal (min (v x) b)) =
        ENNReal.ofReal ((∫ x, v x) - ∫ x, hinge b (v x)) := by
    have ha := hinge_integrable hi hn p
    rw [← integral_sub hi ha]
    symm
    simp_rw [min_eq]
    apply ofReal_integral_eq_lintegral_ofReal (hi.sub ha)
    exact ae_of_all _ fun x => by
      change 0 ≤ v x - hinge b (v x)
      rw [← min_eq]
      exact le_min (hn x) p
  rw [eval f fi fnn,eval g gi gnn,h.1]
  exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (h.2 b p) _)

theorem entropy_low (h : Majorizes f g) (hf : Measurable f) (hg : Measurable g)
    (fi : Integrable f) (gi : Integrable g) (fnn : ∀ x,0 ≤ f x) (gnn : ∀ x,0 ≤ g x) :
    (∫⁻ x, ENNReal.ofReal (lo (g x))) ≤ ∫⁻ x, ENNReal.ofReal (lo (f x)) := by
  have hm : Measurable (Function.uncurry under) := by
    unfold Function.uncurry under
    exact Measurable.ite (measurableSet_le measurable_fst measurable_const) (by fun_prop) (by fun_prop)
  rw [transfer_cost hm (fun _ h => cost_lo h) hf fnn,
      transfer_cost hm (fun _ h => cost_lo h) hg gnn]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with b hb
  by_cases h' : b ≤ 1
  · simp only [under,h',ite_true]
    exact mul_le_mul_right (minor h fi gi fnn gnn (le_of_lt hb)) _
  · simp [under,h']

theorem log_split (hf : Measurable f) (fi : Integrable f)
    (fnn : ∀ x, 0 ≤ f x) (fl : Integrable (fun x => f x * Real.log (f x))) :
    Integrable (fun x => hi (f x)) ∧ Integrable (fun x => lo (f x)) ∧
    (∫ x,f x*Real.log (f x)) = (∫ x,hi (f x)) - (∫ x,lo (f x)) + ∫ x,f x := by
  have eq (r : ℝ) : r*Real.log r = hi r-lo r+r := by
    unfold hi lo
    split <;> ring
  have high : Integrable (fun x => hi (f x)) := by
    apply fl.norm.mono' (Measurable.aestronglyMeasurable ?_)
    · exact ae_of_all _ fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (hi_nn (fnn x)), Real.norm_eq_abs]
        unfold hi
        split
        · exact abs_nonneg _
        next h => linarith [le_abs_self (f x*Real.log (f x))]
    · unfold hi
      exact Measurable.ite (measurableSet_le hf measurable_const) (by fun_prop) (by fun_prop)
  have low : Integrable (fun x => lo (f x)) := by
    refine ((high.add fi).sub fl).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply,Pi.add_apply]
    linarith only [eq (f x)]
  refine ⟨high,low,?_⟩
  simp_rw [fun x => eq (f x)]
  have ii : Integrable (fun x => hi (f x)-lo (f x)) := high.sub low
  rw [integral_add ii fi,integral_sub high low]

theorem shannon (h : Majorizes f g) (hf : Measurable f) (hg : Measurable g)
    (fi : Integrable f) (gi : Integrable g) (fnn : ∀ x,0 ≤ f x) (gnn : ∀ x,0 ≤ g x)
    (fl : Integrable (fun x => f x * Real.log (f x)))
    (gl : Integrable (fun x => g x * Real.log (g x))) :
    -(∫ x,g x*Real.log (g x)) ≤ -(∫ x,f x*Real.log (f x)) := by
  obtain ⟨fh,fu,ef⟩ := log_split hf fi fnn fl
  obtain ⟨gh,gu,eg⟩ := log_split hg gi gnn gl
  have a := entropy_high h hf hg fi gi fnn gnn
  have b := entropy_low h hf hg fi gi fnn gnn
  rw [←ofReal_integral_eq_lintegral_ofReal fh (ae_of_all _ fun x=>hi_nn (fnn x)),
    ←ofReal_integral_eq_lintegral_ofReal gh (ae_of_all _ fun x=>hi_nn (gnn x)),
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x=>hi_nn (gnn x))] at a
  rw [←ofReal_integral_eq_lintegral_ofReal gu (ae_of_all _ fun x=>lo_nn (gnn x)),
    ←ofReal_integral_eq_lintegral_ofReal fu (ae_of_all _ fun x=>lo_nn (fnn x)),
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x=>lo_nn (fnn x))] at b
  rw [ef,eg,h.1]
  linarith

/-- Order zero, expressed as the measure of the positive set. -/
theorem support_order (h : Majorizes f g) (hf : Measurable f) (hg : Measurable g)
    (fi : Integrable f) (gi : Integrable g) (fnn : ∀ x,0 ≤ f x) (gnn : ∀ x,0 ≤ g x) :
    volume {x | 0 < g x} ≤ volume {x | 0 < f x} := by
  let R (n : ℕ) : ℝ := 1 / (n+1:ℝ)
  let S (n : ℕ) := {x | R n < g x}
  let T := {x | 0 < f x}
  have hr (n : ℕ) : 0 < R n := by unfold R;positivity
  have U : {x | 0 < g x} = ⋃ n, S n := by
    ext x
    simp only [mem_ofPred_eq,mem_iUnion,S]
    exact ⟨fun h => exists_nat_one_div_lt h,fun ⟨n,hn⟩ => (hr n).trans hn⟩
  have mon : Monotone S := by
    intro i j hij x hx
    have h : R j ≤ R i := by unfold R;gcongr
    exact lt_of_le_of_lt h hx
  rw [U,mon.measure_iUnion]
  apply iSup_le
  intro n
  let v := ENNReal.ofReal (R n)
  have vp : v ≠ 0 := (ENNReal.ofReal_pos.mpr (hr n)).ne'
  apply (ENNReal.mul_le_mul_iff_right vp ENNReal.ofReal_ne_top).mp
  have layer {A : Set E} (ha : MeasurableSet A) :
      v * volume A = ∫⁻ x, A.indicator (fun _ => v) x := by
    rw [lintegral_indicator ha,setLIntegral_const]
  rw [layer (measurableSet_lt measurable_const hg : MeasurableSet (S n)),
    layer (measurableSet_lt measurable_const hf : MeasurableSet T)]
  refine le_trans ?_ ((minor h fi gi fnn gnn (hr n).le).trans ?_)
  · apply lintegral_mono
    intro x
    by_cases hx : x ∈ S n
    · rw [indicator_of_mem hx]
      change ENNReal.ofReal (R n) ≤ ENNReal.ofReal (min (g x) (R n))
      exact ENNReal.ofReal_le_ofReal (le_min (le_of_lt hx) le_rfl)
    · rw [indicator_of_notMem hx]
      exact bot_le
  · apply lintegral_mono
    intro x
    by_cases hx : x ∈ T
    · rw [indicator_of_mem hx]
      exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
    · rw [indicator_of_notMem hx]
      exact le_of_eq (ENNReal.ofReal_eq_zero.mpr ((min_le_left _ _).trans (le_of_not_gt hx)))

/-- Order infinity, by comparison of all almost-everywhere upper bounds. -/
theorem peak_order (h : Majorizes f g) (fi : Integrable f) (fnn : ∀ x,0 ≤ f x)
    {b : ℝ} (hb : 0 ≤ b) (hs : ∀ᵐ x ∂volume, g x ≤ b) : ∀ᵐ x ∂volume, f x ≤ b := by
  have z : (∫ x, hinge b (g x)) = 0 := by
    have e : (fun x => hinge b (g x)) =ᵐ[volume] (fun _ => (0:ℝ)) := by
      filter_upwards [hs] with x hx
      exact max_eq_right (sub_nonpos.mpr hx)
    rw [integral_congr_ae e,integral_zero]
  have nn : 0 ≤ (fun x => hinge b (f x)) := fun x => le_max_right _ _
  have hh := (integral_eq_zero_iff_of_nonneg nn (hinge_integrable fi fnn hb)).mp
    (le_antisymm ((h.2 b hb).trans_eq z) (integral_nonneg nn))
  filter_upwards [hh] with x hx
  exact sub_nonpos.mp (le_trans (le_max_left (f x-b) 0) (le_of_eq hx))

end RadialMixture.Sibson
