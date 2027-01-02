import DMM.AnalyticLower

/-! A canonical continuous limit on the live cone. On the moving surface
its local potentials split into a log modulus and a function on one fixed
conic. The latter is independent of the family parameter. -/
noncomputable section
namespace DMM
open Function Set Filter Topology InnerProductSpace

/-- Used only at nonzero lifts above base-free parameters. -/
def greenValue (x : ℂ × V4) : ℝ := limUnder atTop (fun n => potential n x)

theorem canonical_rate {D : Set ℂ} (hc : IsCompact D) (hf : ∀ t ∈ D, BaseFree t) :
    ContinuousOn greenValue (liveCone D) ∧
    TendstoUniformlyOn potential greenValue atTop (liveCone D) := by
  obtain ⟨u,hu,hl⟩ := uniform_potential hc hf
  have eq : EqOn greenValue u (liveCone D) := fun _ h => (hl.tendsto_at h).limUnder_eq
  exact ⟨hu.congr eq,hl.congr_right eq.symm⟩

lemma green_tendsto {t : ℂ} (ht : BaseFree t) {v : V4} (hv : v ≠ 0) :
    Tendsto (fun n => potential n (t,v)) atTop (𝓝 (greenValue (t,v))) :=
  (canonical_rate (D := {t}) isCompact_singleton
    (by rintro _ rfl; exact ht)).2.tendsto_at ⟨rfl,hv⟩

theorem green_continuous {t : ℂ} (ht : BaseFree t) {v : V4} (hv : v ≠ 0) :
    ContinuousAt greenValue (t,v) := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (basefree_open.mem_nhds ht)
  have b : ∀ a ∈ Metric.closedBall t r, BaseFree a := fun _ h => hs h
  apply (canonical_rate (isCompact_closedBall t r) b).1.continuousAt
  have fst : ContinuousAt Prod.fst (t,v) := continuousAt_fst
  have snd : ContinuousAt Prod.snd (t,v) := continuousAt_snd
  have first : ∀ᶠ x in 𝓝 (t,v), x.1 ∈ Metric.closedBall t r :=
    fst.eventually (Metric.closedBall_mem_nhds t hr)
  exact first.and (snd.eventually_ne hv)

theorem green_scale {t : ℂ} (ht : BaseFree t) {v : V4} (hv : v ≠ 0)
    {c : ℂ} (hc : c ≠ 0) :
    greenValue (t,c • v) = Real.log ‖c‖ + greenValue (t,v) := by
  apply tendsto_nhds_unique (green_tendsto ht (smul_ne_zero hc hv))
  apply ((green_tendsto ht hv).const_add (Real.log ‖c‖)).congr'
  exact Eventually.of_forall fun n => (potential_scale ht hv hc n).symm

theorem green_functional {t : ℂ} (ht : BaseFree t) {v : V4} (hv : v ≠ 0) :
    greenValue (t,dyn t v) = 5 * greenValue (t,v) := by
  apply tendsto_nhds_unique (green_tendsto ht (dyn_ne ht v hv))
  apply (((green_tendsto ht hv).comp (tendsto_add_atTop_nat 1)).const_mul (5:ℝ)).congr'
  exact Eventually.of_forall fun n => (potential_shift t v n).symm

lemma dyn_toLift (t : ℂ) (p : Point ℂ) : dyn t (toLift p) = toLift (F t p) := rfl

lemma dyn_toLift_iter (t : ℂ) (p : Point ℂ) (n : ℕ) :
    (dyn t)^[n] (toLift p) = toLift ((F t)^[n] p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',ih,dyn_toLift,iterate_succ_apply']

lemma scaled_toLift (c : ℂ) (p : Point ℂ) : toLift (scaled c p) = c • toLift p := by
  apply WithLp.ofLp_injective 2
  funext i
  exact scaled_index c p i

/-- Changing the parameter does nothing to the limit on the quadric. -/
theorem green_on_quadric {p : Point ℂ} (hp : q p = 0) (s t : ℂ) :
    greenValue (s,toLift p) = greenValue (t,toLift p) := by
  have e (n : ℕ) : potential n (s,toLift p) = potential n (t,toLift p) := by
    unfold potential
    dsimp only
    rw [dyn_toLift_iter,dyn_toLift_iter,same_iterate s hp,same_iterate t hp]
  unfold greenValue
  rw [funext e]

lemma param_quadric (j : Side) (r : ℂ) : q (param j r) = 0 := by
  cases j <;> simp [q,param]

lemma param_ne (j : Side) (r : ℂ) : toLift (param j r) ≠ 0 := by
  apply lift_ne
  intro h
  cases j
  · have e := congrFun h 0
    exact one_ne_zero (α := ℂ) e
  · have e := congrFun h 3
    exact one_ne_zero (α := ℂ) e

def conicValue (j : Side) (r : ℂ) := greenValue (0,toLift (param j r))

/-- Continuity follows using *any* base-free member. -/
lemma conic_continuous {s : ℂ} (hs : BaseFree s) (j : Side) :
    Continuous (conicValue j) := by
  have eq : conicValue j = (fun r => greenValue (s,toLift (param j r))) :=
    funext (fun r => green_on_quadric (param_quadric j r) 0 s)
  rw [eq]
  apply continuous_iff_continuousAt.mpr
  intro r
  have hp : ContinuousAt (fun y => vector (param j y)) r :=
    continuousAt_pi.mpr fun i => (vector_diff (param_diff j r) i).continuousAt
  have he : ContinuousAt (fun y => toLift (param j y)) r :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℂ)).continuousAt.comp hp
  have hg : ContinuousAt (fun z => (s,toLift (param j z))) r := continuousAt_const.prodMk he
  exact (green_continuous hs (param_ne j r)).comp (f := fun z => (s,toLift (param j z))) hg

/-- The Green potential itself, rather than just the positive iterates,
factors through a one-variable potential up to a log modulus. -/
theorem green_factor {t : ℂ} {p : Point ℂ} (ht : BaseFree t)
    (hp : vector p ≠ 0) (hc : onCurve t p) {j : Side} (hj : pivot j (F t p) ≠ 0) :
    5 * greenValue (t,toLift p) =
      Real.log ‖pivot j (F t p)‖ + conicValue j (coord j (F t p)) := by
  rw [← green_functional ht (lift_ne hp),dyn_toLift]
  have e := congrArg toLift (conic_rep j (into_diagonal t hc) hj)
  rw [scaled_toLift] at e
  rw [← e,green_scale ht (param_ne j _) hj,green_on_quadric (param_quadric j _) t 0]
  rfl

/-- The first form has a local nonharmonicity witness on any compact
connected curve admitting the indicated holomorphic chart lifts. -/
theorem green_nonharmonic {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [PreconnectedSpace X] {t : ℂ} (ht : BaseFree t) (p : X → V4)
    (hp : ∀ z, p z ≠ 0) (a : ∀ z, CurveLift p z)
    {x y : X} (hne : ∀ c : ℂ, p y ≠ c • p x) :
    ∃ z : X, ¬ HarmonicAt (fun w => greenValue (t,(a z).lift w)) 0 :=
  homogeneous_not_harmonic (fun v => greenValue (t,v))
    (fun _ h _ e => green_scale ht h e) p hp a hne

end DMM
