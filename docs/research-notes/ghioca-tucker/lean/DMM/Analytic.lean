import DMM.AnalyticCone
import DMM.AnalyticMetric

/-! Computation on a holomorphic surface patch in the varying family.
The choice of target chart is fixed at the point of differentiation.
It can change from stage to stage and from point to point. -/
noncomputable section
namespace DMM
open Function Filter Topology MeasureTheory

lemma affineImage_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {p : E → Point ℂ} {x : E} (hp : DiffLift p x) {i : Fin 4} (hi : vector (p x) i ≠ 0) :
    DifferentiableAt ℂ (fun y => affineImage i (p y)) x := by
  apply differentiableAt_pi.mpr
  intro j
  simp only [affineImage,div_eq_mul_inv]
  exact (vector_diff hp (i.succAbove j)).mul ((vector_diff hp i).inv hi)

/-- Inputs describing a local holomorphic lift to the actual zero locus. -/
structure FamilyGerm (t : Patch → ℂ) (p : Patch → Point ℂ) (x : Patch) : Prop where
  base : BaseFree (t x)
  nz : vector (p x) ≠ 0
  locus : ∀ᶠ y in 𝓝 x, onCurve (t y) (p y)
  dt : DifferentiableAt ℂ t x
  dp : DiffLift p x

variable {t : Patch → ℂ} {p : Patch → Point ℂ} {x : Patch}

theorem germ_iter_ne (a : FamilyGerm t p x) (n : ℕ) :
    vector ((F (t x))^[n] (p x)) ≠ 0 := by
  induction n with
  | zero => exact a.nz
  | succ n ih =>
    rw [iterate_succ_apply']
    have h := a.base _ ih
    rw [coneMap,point_vector] at h
    exact h

lemma germ_pivot (a : FamilyGerm t p x) : ∃ j : Side,
    ∀ᶠ y in 𝓝 x, onCurve (t y) (p y) ∧ pivot j (F (t y) (p y)) ≠ 0 := by
  have hn : F (t x) (p x) ≠ ⟨0,0,0,0⟩ := by
    intro e
    have h : vector (F (t x) (p x)) ≠ 0 := germ_iter_ne a 1
    rw [e] at h
    exact h (by funext i; fin_cases i <;> rfl)
  obtain ⟨j,hj⟩ := charts_cover (into_diagonal _ a.locus.self_of_nhds) hn
  exact ⟨j,a.locus.and ((pivot_diff (quintic_diff a.dt a.dp) j).continuousAt.eventually_ne hj)⟩

def curveImage (t : Patch → ℂ) (p : Patch → Point ℂ) (n : ℕ) (x : Patch) :=
  (F (t x))^[n+1] (p x)

lemma conic_nonzero {n : ℕ} {j : Side} {i : Fin 4}
    (hc : onCurve (t x) (p x)) (hj : pivot j (F (t x) (p x)) ≠ 0)
    (hi : vector (curveImage t p n x) i ≠ 0) :
    vector ((F (0:ℂ))^[n] (param j (coord j (F (t x) (p x))))) i ≠ 0 := by
  have eq := congrArg (fun s => vector ((F (0:ℂ))^[n] s) i)
    (conic_rep j (into_diagonal _ hc) hj)
  rw [homogeneous_iterate,scaled_index] at eq
  rw [curveImage,iterate_succ_apply, same_iterate _ (into_diagonal _ hc).1,← eq] at hi
  exact (mul_ne_zero_iff.mp hi).2

/-- There is one covector for *every* stage and every valid target chart.
In particular horizontal and vertical directions are treated together. -/
theorem projective_common_covector (a : FamilyGerm t p x) :
    ∃ α : Patch →L[ℂ] ℂ, ∀ n : ℕ, ∀ i : Fin 4, vector (curveImage t p n x) i ≠ 0 →
      ∃ β : ℂ →L[ℂ] Ambient, fderiv ℂ (fun y => affineImage i (curveImage t p n y)) x =
        β.comp α := by
  obtain ⟨j,hj⟩ := germ_pivot a
  have hp := quintic_diff a.dt a.dp
  have hd := coord_diff hp hj.self_of_nhds.2
  refine ⟨_, fun n i hi => family_derivative (affineImage i) (affineImage_scale i)
    t p n x j hj hd ?_⟩
  have hne := conic_nonzero hj.self_of_nhds.1 hj.self_of_nhds.2 hi
  exact affineImage_diff (poly_iter_diff (t := fun _ : ℂ => (0:ℂ))
    (differentiableAt_const 0) (param_diff j _) n) hne

def pickIndex (v : Fin 4 → ℂ) : Fin 4 := by
  classical
  exact if h : ∃ i, v i ≠ 0 then h.choose else 0

lemma pickIndex_ne {v : Fin 4 → ℂ} (h : v ≠ 0) : v (pickIndex v) ≠ 0 := by
  have hh : ∃ i, v i ≠ 0 := by
    by_contra! hv
    exact h (funext hv)
  rw [pickIndex,dite_eq_left hh]
  exact hh.choose_spec

/-- The chosen index remains constant in the argument y of fderiv. -/
def localImage (t : Patch → ℂ) (p : Patch → Point ℂ) (n : ℕ) (x y : Patch) :=
  affineImage (pickIndex (vector (curveImage t p n x))) (curveImage t p n y)

def localD (t : Patch → ℂ) (p : Patch → Point ℂ) (n : ℕ) (x : Patch) : TangentMap :=
  fderiv ℂ (localImage t p n x) x

def localFS (t : Patch → ℂ) (p : Patch → Point ℂ) (n : ℕ) (x : Patch) : MetricCoeffs :=
  fsCoeff (localImage t p n x x)

lemma family_local_derivative (a : FamilyGerm t p x) :
    ∃ α : Patch →L[ℂ] ℂ, ∀ n, ∃ β : ℂ →L[ℂ] Ambient,
      localD t p n x = β.comp α := by
  obtain ⟨α,hα⟩ := projective_common_covector a
  exact ⟨α,fun n => hα n _ (pickIndex_ne (germ_iter_ne a (n+1)))⟩

/-- Vanishing of every mixed Fubini--Study coefficient on the moving family. -/
theorem mixed_family_zero (a : FamilyGerm t p x) (n m : ℕ) :
    mixed (localFS t p n x) (localFS t p m x) (localD t p n x) (localD t p m x) = 0 := by
  obtain ⟨α,hα⟩ := family_local_derivative a
  obtain ⟨β,hβ⟩ := hα n
  obtain ⟨γ,hγ⟩ := hα m
  rw [hβ,hγ]
  exact mixed_zero (fs_weight _) (fs_weight _) _ _ _

end DMM
