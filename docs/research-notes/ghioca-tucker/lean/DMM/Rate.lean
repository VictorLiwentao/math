import DMM.Potential

/-! The sphere argument gives an ordinary complex open set of base-free
parameters. The continuous limits obey both projective transformation laws. -/
noncomputable section
namespace DMM
open Function Filter Topology

lemma dyn_smul (t c : ℂ) (x : V4) : dyn t (c • x) = c^5 • dyn t x := by
  unfold dyn
  rw [WithLp.ofLp_smul,coneScale,WithLp.toLp_smul]

/-- Compactness on the unit sphere suffices for openness. -/
lemma nozeros_open (g : ℂ → V4 → V4) (h : Continuous (fun p : ℂ × V4 => g p.1 p.2))
    (hm : ∀ (t c : ℂ) (x : V4), g t (c • x) = c^5 • g t x) :
    IsOpen {t : ℂ | ∀ x : V4, x ≠ 0 → g t x ≠ 0} := by
  apply isOpen_iff_forall_mem_open.mpr
  intro t ht
  have sub : ({t} : Set ℂ) ×ˢ Metric.sphere (0 : V4) 1 ⊆
      {p | g p.1 p.2 ≠ 0} := by
    intro p hp
    have he : p.1 = t := hp.1
    have hx := hp.2
    simp only [Metric.mem_sphere,dist_zero_right] at hx
    change g p.1 p.2 ≠ 0
    rw [he]
    exact ht _ (norm_ne_zero_iff.mp (hx.symm ▸ one_ne_zero))
  obtain ⟨U,W,hu,_,htu,hw,huw⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) (isOpen_ne_fun h continuous_const) sub
  refine ⟨U,?_,hu,htu rfl⟩
  intro s hs x hx he
  let c := (↑‖x‖ : ℂ)⁻¹
  have cs : c • x ∈ Metric.sphere (0 : V4) 1 := by
    rw [Metric.mem_sphere,dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℂ) hx
  have nz : g s (c • x) ≠ 0 := huw (show (s, c • x) ∈ U ×ˢ W from ⟨hs,hw cs⟩)
  exact nz (by rw [hm,he,smul_zero])

theorem basefree_open : IsOpen {t : ℂ | BaseFree t} := by
  have e : {t : ℂ | BaseFree t} = {t : ℂ | ∀ x : V4, x ≠ 0 → dyn t x ≠ 0} := by
    ext t
    constructor
    · exact fun h x hx => dyn_ne h x hx
    · intro h v hv he
      let x : V4 := WithLp.toLp 2 v
      have xn : x ≠ 0 := fun e => hv (congrArg WithLp.ofLp e)
      exact h x xn (congrArg (WithLp.toLp 2) he)
  rw [e]
  exact nozeros_open dyn dyn_continuous dyn_smul

lemma dyn_iter_smul (t c : ℂ) (x : V4) (n : ℕ) :
    (dyn t)^[n] (c • x) = c^(5^n) • (dyn t)^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',ih,dyn_smul,iterate_succ_apply' (dyn t) n x,pow_succ 5,pow_mul]

theorem potential_scale {t : ℂ} (h : BaseFree t) {x : V4} (hx : x ≠ 0)
    {c : ℂ} (hc : c ≠ 0) (n : ℕ) :
    potential n (t,c • x) = Real.log ‖c‖ + potential n (t,x) := by
  unfold potential
  dsimp only
  rw [dyn_iter_smul,norm_smul,norm_pow,
    Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr hc))
      (norm_ne_zero_iff.mpr (dyn_iter h x hx n)),Real.log_pow]
  push_cast
  rw [mul_add,← mul_assoc,← mul_pow]
  norm_num

theorem potential_shift (t : ℂ) (x : V4) (n : ℕ) :
    potential n (t,dyn t x) = 5 * potential (n+1) (t,x) := by
  unfold potential
  dsimp only
  rw [iterate_succ_apply,pow_succ]
  ring

/-- A continuous homogeneous escape rate on nonzero Euclidean lifts. -/
theorem escape_rate {D : Set ℂ} (hc : IsCompact D) (hf : ∀ t ∈ D, BaseFree t) :
    ∃ u : ℂ × V4 → ℝ, ContinuousOn u (liveCone D) ∧
      TendstoUniformlyOn potential u atTop (liveCone D) ∧
      ∀ t ∈ D, ∀ x : V4, x ≠ 0 →
        u (t,dyn t x) = 5 * u (t,x) ∧
        ∀ c : ℂ, c ≠ 0 → u (t,c • x) = Real.log ‖c‖ + u (t,x) := by
  obtain ⟨u,hu,hl⟩ := uniform_potential hc hf
  refine ⟨u,hu,hl,fun t ht x hx => ?_⟩
  have a := hl.tendsto_at (show (t,x) ∈ liveCone D from ⟨ht,hx⟩)
  constructor
  · apply tendsto_nhds_unique (hl.tendsto_at
      (show (t,dyn t x) ∈ liveCone D from ⟨ht,dyn_ne (hf t ht) x hx⟩))
    apply ((a.comp (tendsto_add_atTop_nat 1)).const_mul (5:ℝ)).congr'
    exact Eventually.of_forall (fun n => (potential_shift t x n).symm)
  · intro c hn
    apply tendsto_nhds_unique (hl.tendsto_at
      (show (t,c • x) ∈ liveCone D from ⟨ht,smul_ne_zero hn hx⟩))
    apply (a.const_add (Real.log ‖c‖)).congr'
    exact Eventually.of_forall (fun n => (potential_scale (hf t ht) hx hn n).symm)

end DMM
