module

public import SolvedProblems.RenyiTiltLimits

@[expose] public section
noncomputable section
namespace PowerTail
open MeasureTheory Real Set Filter
open scoped Topology


theorem nested_power {n : ℕ} (l g ε R : ℝ) {v c : ℝ} (h : v≤c) (x : Space n) :
    powerTilt l g ε c R x=if c≤coord x then powerTilt l g ε v R x else 0 := by
  by_cases hc:c≤coord x
  · by_cases nr:‖x‖≤R <;> simp [powerTilt,powerCap,Set.indicator,hc,h.trans hc,nr]
  · simp [powerTilt,powerCap,hc]

theorem power_antitone {n : ℕ} {ν : Measure (Space n)} [IsFiniteMeasure ν] {g ε t : ℝ}
    (g0 : 0≤g) (ep : 0≤ε) (e1 : ε≤1) (s0 : 0<t) (l R : ℝ) : Antitone (fun c => moment ν (powerTilt l g ε c R) t) := by
  intro c v h
  apply integral_mono ((powerTilt_stats l v R g0 ep e1).2.2 t s0.le) ((powerTilt_stats l c R g0 ep e1).2.2 t s0.le)
  intro x;change powerTilt l g ε v R x ^ t ≤ powerTilt l g ε c R x ^ t;rw [nested_power l g ε R h];split
  · exact le_rfl
  · rw [Real.zero_rpow s0.ne'];exact Real.rpow_nonneg (powerTilt_nn l g ep _ R _) t

theorem power_integrals {n : ℕ} {ν : Measure (Space n)} [IsFiniteMeasure ν]
    (hν : ∀ c : ℝ,∀ᵐ x ∂ν,coord x ≠ c) {g ε : ℝ} (g0 : 0≤g) (ep : 0≤ε) (e1 : ε≤1) (l R : ℝ) (v r : ℝ) :
    (∀ s : ℝ,0<s → ContinuousOn (fun c => moment ν (powerTilt l g ε c R) s) (Icc v r)) ∧
    ContinuousOn (fun c => logMoment ν (powerTilt l g ε c R)) (Icc v r) := by
  constructor
  · intro s hs;apply (halfspace_continuous hν ((powerTilt_stats l v R g0 ep e1).2.2 s hs.le)).continuousOn.congr
    intro c hc;unfold moment;apply integral_congr_ae;filter_upwards with x;rw [nested_power l g ε R hc.1];split <;> simp [Real.zero_rpow hs.ne']
  · apply (halfspace_continuous hν (powerTilt_stats l v R g0 ep e1).2.1).continuousOn.congr
    intro c hc;unfold logMoment;apply integral_congr_ae;filter_upwards with x;rw [nested_power l g ε R hc.1];split <;> simp

theorem power_cutoff_continuous {n : ℕ} {ν : Measure (Space n)} [IsFiniteMeasure ν]
    (hν : ∀ c : ℝ,∀ᵐ x ∂ν,coord x ≠ c) {g ε p : ℝ} (g0 : 0≤g) (ep : 0≤ε) (e1 : ε≤1) (p0 : 0<p) (l R : ℝ) (v r : ℝ)
    (zr : 0<moment ν (powerTilt l g ε r R) 1) (pr : 0<moment ν (powerTilt l g ε r R) p) :
    ContinuousOn (fun c => divergence p ν (normalized ν (powerTilt l g ε c R))) (Icc v r) := by
  have zz (c : ℝ) (h : c∈Icc v r) := zr.trans_le (power_antitone g0 ep e1 one_pos l R h.2)
  have pp (c : ℝ) (h : c∈Icc v r) := pr.trans_le (power_antitone g0 ep e1 p0 l R h.2)
  obtain ⟨cs,cl⟩ := power_integrals hν g0 ep e1 l R v r
  have Z := cs 1 one_pos
  by_cases eq : p=1
  · subst p;apply ((cl.div Z (fun c h => (zz c h).ne')).sub (Z.log (fun c h => (zz c h).ne'))).congr
    intro c h;simp only [divergence,if_pos rfl]
    exact relative_log_formula ν _ (zz c h) (powerTilt_stats l c R g0 ep e1).1 (powerTilt_stats l c R g0 ep e1).2.1
  · have den := Z.rpow_const (p:=p) (fun c h => Or.inl (zz c h).ne')
    have lp := ((cs p p0).div den (fun c h => (Real.rpow_pos_of_pos (zz c h) p).ne')).log
      (fun c h => (div_pos (pp c h) (Real.rpow_pos_of_pos (zz c h) _)).ne')
    apply (lp.div_const (p-1)).congr
    intro c h;simp only [divergence,if_neg eq,relative_power_formula ν (powerTilt l g ε c R) (powerTilt_nn l g ep c R) (zz c h),Pi.div_apply]


theorem power_divergence_limit (n : ℕ) {a b γ p : ℝ} (a0 : 0<a) (b0 : 0<b) (g0 : 0<γ) (p0 : 0<p)
    (h1 : γ<exponent n a b) (hp : p*γ<exponent n a b) (l c : ℝ) {R : ℕ→ℝ} (big : Tendsto R atTop atTop)
    (mpos : 0<(reference n a b).real {x | c≤coord x}) :
    Tendsto (fun k => divergence p (reference n a b) (normalized (reference n a b) (powerTilt l γ (slope k) c (R k))))
      atTop (𝓝 (-Real.log ((reference n a b).real {x | c≤coord x}))) := by
  let ν := reference n a b
  let m := ν.real {x | c≤coord x}
  have mp : 0<m := mpos
  letI : IsProbabilityMeasure ν := reference_probability n a0 b0 (g0.trans h1)
  have ll : Tendsto (fun k => moment ν (powerTilt l γ (slope k) c (R k)) 1) atTop (𝓝 m) :=
    small_order_limit a0 b0 g0 one_pos (by simpa using h1) l c big
  have pp : Tendsto (fun k => moment ν (powerTilt l γ (slope k) c (R k)) p) atTop (𝓝 m) := small_order_limit a0 b0 g0 p0 (by simpa [mul_comm] using hp) l c big
  have ev := ll.eventually (lt_mem_nhds mp)
  by_cases eq : p=1
  · subst p;have lo := small_entropy_limit a0 b0 g0 h1 l c big
    have lim := (lo.div ll mp.ne').sub (ll.log mp.ne')
    apply (show Tendsto _ _ (𝓝 (-Real.log m)) from by simpa using lim).congr'
    filter_upwards [ev] with k hk
    simp only [divergence,if_pos rfl]
    exact (relative_log_formula ν _ hk (powerTilt_stats (ν:=ν) l c (R k) g0.le (slope_pos k).le (slope_le k)).1 (powerTilt_stats (ν:=ν) l c (R k) g0.le (slope_pos k).le (slope_le k)).2.1).symm
  · have lim := ((pp.div (ll.rpow_const (Or.inl mp.ne')) (Real.rpow_pos_of_pos mp p).ne').log (div_pos mp (Real.rpow_pos_of_pos mp p)).ne').div_const (p-1)
    have eqm : Real.log (m/m^p)/(p-1) = -Real.log m := by
      rw [Real.log_div mp.ne' (Real.rpow_pos_of_pos mp _).ne',Real.log_rpow mp]
      field_simp [sub_ne_zero.mpr eq];ring
    rw [eqm] at lim
    apply lim.congr';filter_upwards [ev] with k hk
    change Real.log (moment ν (powerTilt l γ (slope k) c (R k)) p/(moment ν (powerTilt l γ (slope k) c (R k)) 1)^p)/(p-1)=divergence p ν _
    rw [divergence,if_neg eq,relative_power_formula ν (powerTilt l γ (slope k) c (R k)) (powerTilt_nn l γ (slope_pos k).le c (R k)) hk]

end PowerTail
