import DMM.AnalyticFiber
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-! Lower test from one analytic arc through a point over the affine conic.
No compactness or connectedness of the source curve is assumed. -/
noncomputable section
namespace DMM
open Function Set Filter Topology InnerProductSpace Metric

lemma conic_transition_W {z : ℂ} (hz : z ≠ 0) :
    conicValue .W z = 2 * Real.log ‖z‖ + conicValue .X z⁻¹ := by
  rw [conic_transition (inv_ne_zero hz), inv_inv, norm_inv, Real.log_inv]
  ring

theorem conic_large_circle_W :
    ∃ R : ℝ, 0 < R ∧ ∀ z ∈ sphere (0:ℂ) |R|,
      conicValue .W 0 + 1 ≤ conicValue .W z := by
  have hc := conic_continuous (basefree_zero ℂ) .X
  obtain ⟨m,hb⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn
    hc.continuousOn
  let a := conicValue .W 0
  let R := Real.exp (|m|+|a|+1)
  have hR : 1 < R := Real.one_lt_exp_iff.mpr (by positivity)
  have hr : 0 < R := zero_lt_one.trans hR
  refine ⟨R,hr,?_⟩
  intro z hz
  rw [mem_sphere,dist_zero_right,abs_of_pos hr] at hz
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ hr.ne')
  have he : z⁻¹ ∈ closedBall (0:ℂ) 1 := by
    rw [mem_closedBall,dist_zero_right,norm_inv,hz]
    exact inv_le_one_of_one_le₀ hR.le
  have b := hb z⁻¹ he
  rw [Real.norm_eq_abs] at b
  rw [conic_transition_W hn,hz]
  change a + 1 ≤ 2 * Real.log (Real.exp (|m|+|a|+1)) + _
  rw [Real.log_exp]
  linarith [le_abs_self a,le_abs_self m,abs_nonneg a,abs_nonneg m,
    neg_le_abs (conicValue .X z⁻¹)]

/-- On the affine conic choose a local minimum which is not locally
constant. Its existence follows from the lower bound on the boundary. -/
theorem conic_minimum :
    ∃ x, IsLocalMin (conicValue .W) x ∧
      ¬ (∀ᶠ y in 𝓝 x, conicValue .W y = conicValue .W x) := by
  obtain ⟨R,hR,hb⟩ := conic_large_circle_W
  let f := conicValue .W
  have hf : Continuous f := conic_continuous (basefree_zero ℂ) _
  have h0 : (0:ℂ) ∈ closedBall 0 R := mem_closedBall_self hR.le
  obtain ⟨a,ha,hm⟩ := (isCompact_closedBall (0:ℂ) R).exists_isMinOn ⟨0,h0⟩ hf.continuousOn
  let S := closedBall (0:ℂ) R ∩ {z | f z = f a}
  have hint : S ⊆ ball (0:ℂ) R := by
    rintro x ⟨hx,h⟩
    change f x = f a at h
    apply mem_ball.mpr
    apply lt_of_le_of_ne (mem_closedBall.mp hx)
    intro e
    have b : f 0 + 1 ≤ f x := hb x (by rw [mem_sphere,abs_of_pos hR]; exact e)
    have j : f a ≤ f 0 := hm h0
    linarith
  have cl : IsClosed S := isClosed_closedBall.inter (isClosed_eq hf continuous_const)
  have no : ¬ IsOpen S := by
    intro ho
    have eq := (show IsClopen S from ⟨cl,ho⟩).eq_univ ⟨a,ha,rfl⟩
    have h : (R:ℂ) ∈ ball (0:ℂ) R := hint (eq.symm ▸ mem_univ _)
    rw [mem_ball,dist_zero_right,Complex.norm_real, Real.norm_of_nonneg hR.le] at h
    exact lt_irrefl _ h
  by_contra! bad
  apply no
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hxn := isOpen_ball.mem_nhds (hint hx)
  have low : IsLocalMin f x := by
    filter_upwards [hxn] with z hz
    change f x ≤ f z
    exact (show f x = f a from hx.2).trans_le (hm (ball_subset_closedBall hz))
  change ∀ᶠ y in 𝓝 x, y ∈ S
  filter_upwards [hxn,bad x low] with y hy he
  exact ⟨ball_subset_closedBall hy,he.trans hx.2⟩

/-- Pulling a nonconstant minimum back along a nonconstant holomorphic
germ never gives a harmonic germ, including at a ramification point. -/
lemma min_obstruction {f : ℂ → ℝ} {g : ℂ → ℂ}
    (hm : IsLocalMin f (g 0)) (hn : ¬ (∀ᶠ y in 𝓝 (g 0), f y = f (g 0)))
    (ha : AnalyticAt ℂ g 0) (hop : ¬ (∀ᶠ z in 𝓝 (0:ℂ), g z = g 0))
    {w : ℂ → ℝ} (hw : w =ᶠ[𝓝 0] f ∘ g) (hh : HarmonicAt w 0) : False := by
  obtain ⟨F,hF⟩ := harmonic_germ hh
  let G (z : ℂ) := Complex.exp (-F z)
  have d : ∀ᶠ z in 𝓝 (0:ℂ), DifferentiableAt ℂ G z := by
    filter_upwards [hF] with z hz
    exact (Complex.differentiable_exp _).comp z hz.1.neg
  have eq : ∀ᶠ z in 𝓝 (0:ℂ), ‖G z‖ = Real.exp (-f (g z)) := by
    filter_upwards [hF,hw] with z hz h
    rw [show G z = Complex.exp (-F z) from rfl,Complex.norm_exp,Complex.neg_re,hz.2,h,comp_apply]
  have low : ∀ᶠ z in 𝓝 (0:ℂ), f (g 0) ≤ f (g z) := ha.continuousAt.eventually hm
  have ma : IsLocalMax (norm ∘ G) 0 := by
    filter_upwards [low,eq] with z hz he
    change ‖G z‖ ≤ ‖G 0‖
    rw [he,eq.self_of_nhds,Real.exp_le_exp]
    exact neg_le_neg hz
  apply hn
  apply Eventually.filter_mono (ha.eventually_constant_or_nhds_le_map_nhds.resolve_left hop)
  rw [eventually_map]
  filter_upwards [eq,Complex.norm_eventually_eq_of_isLocalMax d ma] with z he hz
  rw [he,eq.self_of_nhds] at hz
  exact neg_injective (Real.exp_injective hz)

/-- A holomorphic arc on the residual curve, not constant after projection
to the affine chart on the conic. No nonsingularity of the derivative at
the central point is required. -/
structure ResidualArc (t : ℂ) (p : Point ℂ) where
  lift : ℂ → Point ℂ
  center : lift 0 = p
  hol : ∀ᶠ z in 𝓝 (0:ℂ), DiffLift lift z
  incidence : ∀ᶠ z in 𝓝 (0:ℂ), onCurve t (lift z)
  moves : ¬ (∀ᶠ z in 𝓝 (0:ℂ), coord .W (F t (lift z)) = coord .W (F t p))

lemma residual_above (s u : ℂ) (hs : BaseFree s) :
    ∃ p : Point ℂ, vector p ≠ 0 ∧ onCurve s p ∧
      pivot .W (F s p) ≠ 0 ∧ coord .W (F s p) = u := by
  obtain ⟨v,hv,hc,he⟩ := curve_meets_tangent s u
  have diag := into_diagonal s hc
  obtain ⟨hy,hx⟩ := tangent_coordinates diag he
  have nz : (F s (point v)).w ≠ 0 := by
    intro bad
    have hz := diag.2
    rw [bad,mul_zero] at hx hy
    apply hs v hv
    unfold coneMap
    funext i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
    · exact bad
  have e : vector (point v) = v := by funext i; fin_cases i <;> rfl
  refine ⟨point v,by rw [e]; exact hv,hc,nz,?_⟩
  change (F s (point v)).y / (F s (point v)).w = u
  exact (div_eq_iff nz).mpr hy

/-- The exceptional point p is produced by the homogeneous intersection
theorem. Every holomorphic arc through p with nonconstant conic image
detects nonharmonicity there. -/
theorem residual_detecting_point {s : ℂ} (hs : BaseFree s) :
    ∃ p : Point ℂ, vector p ≠ 0 ∧ onCurve s p ∧ pivot .W (F s p) ≠ 0 ∧
      ∀ γ : ResidualArc s p,
        ¬ HarmonicAt (fun z => greenValue (s,toLift (γ.lift z))) 0 := by
  obtain ⟨u,hm,hn⟩ := conic_minimum
  obtain ⟨p,hp,hc,hj,hu⟩ := residual_above s u hs
  refine ⟨p,hp,hc,hj,?_⟩
  intro γ hw
  let b (z : ℂ) := pivot .W (F s (γ.lift z))
  let g (z : ℂ) := coord .W (F s (γ.lift z))
  have hg0 : g 0 = u := by dsimp [g]; rw [γ.center,hu]
  have hb0 : b 0 ≠ 0 := by dsimp [b]; rw [γ.center]; exact hj
  have hd : ∀ᶠ z in 𝓝 (0:ℂ), DiffLift (fun y => F s (γ.lift y)) z :=
    γ.hol.mono (fun _ h => quintic_diff (t := fun _ => s) (differentiableAt_const _) h)
  have hb : AnalyticAt ℂ b 0 :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      (hd.mono (fun _ h => pivot_diff h .W))
  have eb := hb.continuousAt.eventually_ne hb0
  have hg : AnalyticAt ℂ g 0 := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [hd,eb] with z hz he
    exact coord_diff hz he
  have gm : ¬ (∀ᶠ z in 𝓝 (0:ℂ), g z = g 0) := by
    dsimp [g]
    rw [γ.center]
    exact γ.moves
  have hp0 : vector (γ.lift 0) ≠ 0 := by rw [γ.center]; exact hp
  have ev : ∀ᶠ z in 𝓝 (0:ℂ), vector (γ.lift z) ≠ 0 :=
    (show ContinuousAt (fun z => vector (γ.lift z)) 0 from
      continuousAt_pi.mpr fun i => (vector_diff γ.hol.self_of_nhds i).continuousAt).eventually_ne hp0
  rw [← hg0] at hm hn
  apply min_obstruction hm hn hg gm _ ((hw.const_smul (c := (5:ℝ))).sub
    (hb.harmonicAt_log_norm hb0))
  filter_upwards [γ.incidence,eb,ev] with z hz he hv
  change 5 * greenValue (s,toLift (γ.lift z)) - Real.log ‖b z‖ = conicValue .W (g z)
  rw [green_factor hs hv hz (j := .W) he]
  exact add_sub_cancel_left _ _

/-- A local branch lifting hypothesis now suffices in place of compactness,
connectedness, or chart coverage of the entire projective source. -/
theorem residual_arc_nonharmonic {s : ℂ} (hs : BaseFree s)
    (branch : ∀ p : Point ℂ, vector p ≠ 0 → onCurve s p → pivot .W (F s p) ≠ 0 →
      Nonempty (ResidualArc s p)) :
    ∃ p : Point ℂ, onCurve s p ∧ ∃ γ : ResidualArc s p,
      ¬ HarmonicAt (fun z => greenValue (s,toLift (γ.lift z))) 0 := by
  obtain ⟨p,hp,hc,hj,h⟩ := residual_detecting_point hs
  obtain ⟨γ⟩ := branch p hp hc hj
  exact ⟨p,hc,γ,h γ⟩

end DMM
