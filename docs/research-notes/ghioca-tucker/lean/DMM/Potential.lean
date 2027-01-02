import DMM.Projective
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FunProp
noncomputable section
namespace DMM
open Function Filter Topology
abbrev V4 := EuclideanSpace ℂ (Fin 4)
def dyn (t : ℂ) (x : V4) : V4 := WithLp.toLp 2 (coneMap t x.ofLp)

/- The Euclidean lift of the actual quintic family is jointly continuous. -/
set_option maxHeartbeats 3200000 in
theorem dyn_continuous : Continuous (fun x : ℂ × V4 => dyn x.1 x.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℂ)).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp [coneMap,vector,point,F,fx,fy,fz,fw,q] <;> fun_prop

theorem dyn_ne {t : ℂ} (h : BaseFree t) (x : V4) (hx : x ≠ 0) : dyn t x ≠ 0 := by
  intro e
  exact h x.ofLp (fun eq => hx (congrArg (WithLp.toLp 2) eq)) (congrArg WithLp.ofLp e)

theorem dyn_iter {t : ℂ} (h : BaseFree t) (x : V4) (hx : x ≠ 0) (n : ℕ) :
    (dyn t)^[n] x ≠ 0 := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [iterate_succ_apply']
    exact dyn_ne h _ ih

/-- The sphere estimate is uniform in the parameter as well as the direction. -/
theorem quintic_estimate {D : Set ℂ} (hc : IsCompact D) (hf : ∀ t ∈ D, BaseFree t) :
    ∃ M : ℝ, ∀ t ∈ D, ∀ x : V4, x ≠ 0 →
      ‖Real.log ‖dyn t x‖ - 5 * Real.log ‖x‖‖ ≤ M := by
  have hs := hc.prod (isCompact_sphere (0 : V4) 1)
  obtain ⟨M,hm⟩ := hs.exists_bound_of_continuousOn
    (dyn_continuous.norm.continuousOn.log (by
      intro a ha
      apply norm_ne_zero_iff.mpr
      apply dyn_ne (hf _ ha.1)
      have hx := ha.2
      simp only [Metric.mem_sphere,dist_zero_right] at hx
      exact norm_ne_zero_iff.mp (hx.symm ▸ one_ne_zero)))
  refine ⟨M, fun t ht x hx => ?_⟩
  have hn := norm_ne_zero_iff.mpr hx
  have e := hm (t, (↑‖x‖ : ℂ)⁻¹ • x)
    ⟨ht,by rw [Metric.mem_sphere,dist_zero_right]; exact norm_smul_inv_norm (𝕜 := ℂ) hx⟩
  have sc (c : ℂ) : dyn t (c • x) = c^5 • dyn t x := by
    unfold dyn
    rw [WithLp.ofLp_smul,coneScale,WithLp.toLp_smul]
  change ‖Real.log ‖dyn t ((↑‖x‖ : ℂ)⁻¹ • x)‖‖ ≤ M at e
  rw [sc,norm_smul,norm_pow,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg x),
    Real.log_mul (pow_ne_zero 5 (inv_ne_zero hn)) (norm_ne_zero_iff.mpr (dyn_ne (hf t ht) x hx)),
    Real.log_pow,Real.log_inv] at e
  norm_num at e
  simpa [Real.norm_eq_abs,sub_eq_add_neg,add_comm] using e

def potential (k : ℕ) (p : ℂ × V4) : ℝ :=
  (1/5 : ℝ)^k * Real.log ‖(dyn p.1)^[k] p.2‖
def liveCone (D : Set ℂ) : Set (ℂ × V4) := {p | p.1 ∈ D ∧ p.2 ≠ 0}

lemma potential_continuous {D : Set ℂ} (hf : ∀ t ∈ D, BaseFree t) (k : ℕ) :
    ContinuousOn (potential k) (liveCone D) := by
  have co (n : ℕ) : Continuous (fun p : ℂ × V4 => (dyn p.1)^[n] p.2) := by
    induction n with
    | zero => exact continuous_snd
    | succ n ih =>
      have a : Continuous (fun p : ℂ × V4 => (p.1, (dyn p.1)^[n] p.2)) := continuous_fst.prodMk ih
      have b := dyn_continuous.comp a
      simp only [Function.comp_def] at b
      rw [show (fun p : ℂ × V4 => (dyn p.1)^[n+1] p.2) = (fun p => dyn p.1 ((dyn p.1)^[n] p.2)) from funext fun p => iterate_succ_apply' _ _ _]
      exact b
  exact continuousOn_const.mul ((co k).norm.continuousOn.log fun p hp =>
    norm_ne_zero_iff.mpr (dyn_iter (hf _ hp.1) _ hp.2 k))

theorem potential_steps {D : Set ℂ} (hc : IsCompact D) (hf : ∀ t ∈ D, BaseFree t) :
    ∃ C : ℝ, ∀ p ∈ liveCone D, ∀ k : ℕ,
      dist (potential k p) (potential (k+1) p) ≤ C * (1/5:ℝ)^k := by
  obtain ⟨M,hm⟩ := quintic_estimate hc hf
  refine ⟨M/5,fun p hp k => ?_⟩
  have b := hm p.1 hp.1 _ (dyn_iter (hf p.1 hp.1) p.2 hp.2 k)
  rw [dist_comm,dist_eq_norm]
  unfold potential
  rw [iterate_succ_apply']
  have iden (x y : ℝ) :
      (1/5:ℝ)^(k+1)*x - (1/5:ℝ)^k*y = (1/5:ℝ)^(k+1)*(x-5*y) := by
    rw [pow_succ]; ring
  rw [iden,norm_mul,Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ (1/5:ℝ)^(k+1))]
  apply (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (1/5:ℝ)^(k+1))).trans
  rw [pow_succ]
  exact le_of_eq (by ring)

/-- Uniform on all nonzero lifts, even without a bound on their norm. -/
theorem uniform_potential {D : Set ℂ} (hc : IsCompact D) (hf : ∀ t ∈ D, BaseFree t) :
    ∃ u : ℂ × V4 → ℝ, ContinuousOn u (liveCone D) ∧
      TendstoUniformlyOn potential u atTop (liveCone D) := by
  obtain ⟨C,hC⟩ := potential_steps hc hf
  have hr : (1/5:ℝ) < 1 := by norm_num
  have lim (p : ℂ × V4) (hp : p ∈ liveCone D) :
      ∃ v : ℝ, Tendsto (fun n => potential n p) atTop (𝓝 v) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hr (hC p hp))
  choose! u hu using lim
  have h : TendstoUniformlyOn potential u atTop (liveCone D) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε he
    have z : Tendsto (fun n : ℕ => C*(1/5:ℝ)^n / (1-(1/5:ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) hr).const_mul C).div_const
        (1-(1/5:ℝ))
    filter_upwards [z.eventually (gt_mem_nhds he)] with n hn p hp
    rw [dist_comm]
    exact lt_of_le_of_lt
      (dist_le_of_le_geometric_of_tendsto _ _ hr (hC p hp) (hu p hp) n) hn
  exact ⟨u,h.continuousOn (Frequently.of_forall (potential_continuous hf)),h⟩
end DMM
