module

public import SolvedProblems.DirectionalQuantileHullNecessity
public import SolvedProblems.DirectionalQuantileHullTests
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Topology.Instances.Matrix

@[expose] public section
noncomputable section
namespace DirectionalQuantileHull
open Set Filter Topology MeasureTheory Matrix Metric
open scoped Pointwise RealInnerProductSpace

def opposite {d : ℕ} (u : Direction d) : Direction d := ⟨-u.val,by simp [u.property]⟩

private lemma cdf_strict {d : ℕ} (μ : Measure (Space d)) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (u : Direction d) : StrictMono (fun t => μ.real (cut u t)) := by
  intro s t st
  let slab := (innerSL ℝ u.val) ⁻¹' Ioo s t
  have ho : IsOpen slab := isOpen_Ioo.preimage (innerSL ℝ u.val).continuous
  have non : slab.Nonempty := by
    obtain ⟨m,hm,hm'⟩ := exists_between st
    refine ⟨m • u.val,?_⟩
    change ⟪u.val,m • u.val⟫ ∈ Ioo s t
    simpa [real_inner_smul_right,real_inner_self_eq_norm_sq,u.property] using And.intro hm hm'
  have pos : 0 < μ.real slab := ENNReal.toReal_pos (ho.measure_pos μ non).ne' (measure_ne_top _ _)
  have disj : Disjoint (cut u s) slab := disjoint_left.mpr fun _ h₁ h₂ => h₂.1.not_ge h₁
  have sub : cut u s ∪ slab ⊆ cut u t := by rintro x (hx|hx); exact hx.trans st.le; exact hx.2.le
  have h := measureReal_mono (μ:=μ) sub
  rw [measureReal_union disj ho.measurableSet] at h
  linarith

theorem quantile_opposite {d : ℕ} (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    [μ.IsOpenPosMeasure] [μ.IsNegInvariant] (q : Direction d → ℝ → ℝ)
    (quant : ∀ u p, 0 < p → p < 1 → μ.real (cut u (q u p)) = 1-p)
    {p : ℝ} (hp : 0 < p) (hp' : p < 1) (u : Direction d) :
    q (opposite u) p = q u p := by
  have equal (t : ℝ) : cut (opposite u) t = -cut u t := by
    ext x
    change ⟪-u.val,x⟫ ≤ t ↔ ⟪u.val,-x⟫ ≤ t
    rw [inner_neg_left,inner_neg_right]
  have mass := quant (opposite u) p hp hp'
  rw [equal] at mass
  have symm (t : ℝ) : μ.real (-cut u t) = μ.real (cut u t) :=
    congrArg ENNReal.toReal (μ.measure_neg _)
  exact (cdf_strict μ u).injective (by rwa [← symm,quant u p hp hp'] )

/-- Every unit-direction quantile at level 1/n is bounded below by one once n
is large. A finite sphere cover supplies caps of uniformly positive probability. -/
theorem eventually_positive_quantiles {d : ℕ} (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    [μ.IsOpenPosMeasure] (q : Direction d → ℝ → ℝ)
    (quant : ∀ u p, 0 < p → p < 1 → μ.real (cut u (q u p)) = 1-p) :
    ∀ᶠ n : ℕ in atTop, ∀ u, 1 ≤ q u (1/n) := by
  classical
  obtain ⟨F,hF,hfin,cover⟩ := (isCompact_sphere (0 : Space d) 1).finite_cover_balls
    (by norm_num : (0:ℝ)<1/4)
  let A (w : Space d) := ball ((4:ℝ) • w) 1
  have positive (w) : 0 < μ.real (A w) := ENNReal.toReal_pos
    (isOpen_ball.measure_pos μ (nonempty_ball.mpr zero_lt_one)).ne' (measure_ne_top _ _)
  have limit : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have cutoff : ∀ᶠ n : ℕ in atTop, ∀ w ∈ F, 1/(n:ℝ) < μ.real (A w) :=
    (hfin.eventually_all).mpr fun w _ => limit.eventually_lt tendsto_const_nhds (positive w)
  filter_upwards [cutoff,eventually_gt_atTop 1] with n hn hn1 u
  have nn : (1:ℝ) < n := by exact_mod_cast hn1
  have np : (0:ℝ)<n := by linarith
  have p := one_div_pos.mpr np
  have p' := (div_lt_one np).mpr nn
  have hu : u.val ∈ sphere (0:Space d) 1 := by simp [u.property]
  obtain ⟨w,hw,near⟩ : ∃ w ∈ F, dist u.val w < 1/4 := by
    simpa only [mem_iUnion,exists_prop,mem_ball] using cover hu
  have wc : (3:ℝ)/4 < ⟪u.val,w⟫ := by
    have dual := real_inner_le_norm u.val (u.val-w)
    rw [inner_sub_right,real_inner_self_eq_norm_sq,u.property,one_mul,← dist_eq_norm] at dual
    linarith
  have inside (x : Space d) (hx : x ∈ A w) : 1 < ⟪u.val,x⟫ := by
    have dual := real_inner_le_norm u.val ((4:ℝ) • w - x)
    rw [inner_sub_right,real_inner_smul_right,u.property,one_mul,← dist_eq_norm,dist_comm] at dual
    change dist x ((4:ℝ) • w) < 1 at hx
    linarith
  by_contra! fail
  have incl : A w ⊆ (cut u (q u (1/n)))ᶜ := fun x h => (fail.trans (inside x h)).not_ge
  have m := measureReal_mono (μ:=μ) incl
  have ms : MeasurableSet (cut u (q u (1/n))) := measurableSet_le
    (innerSL ℝ u.val).continuous.measurable measurable_const
  rw [measureReal_compl ms,probReal_univ,quant _ _ p p'] at m
  linarith only [hn w hw,m]

def normDirection {d : ℕ} (t : Direction d → ℝ) (u : Direction d) : Fin d → ℝ :=
  fun i => u.val i / t u

lemma normDirection_value {d : ℕ} (t : Direction d → ℝ) (u : Direction d) (x : Space d) :
    normDirection t u ⬝ᵥ x.ofLp = ⟪u.val,x⟫ / t u := by
  simp [normDirection,dotProduct,PiLp.inner_apply,Finset.sum_div,mul_div_assoc,mul_comm]

lemma normDirection_tests {d : ℕ} {t : Direction d → ℝ} (pos : ∀ u, 1 ≤ t u)
    (symm : ∀ u, t (opposite u) = t u) :
    (∀ u, normDirection t (opposite u) = -normDirection t u) ∧
    (∃ C : ℝ, ∀ u i, |normDirection t u i| ≤ C) ∧
    ∃ w, (frame (normDirection t) w).det ≠ 0 := by
  refine ⟨?_,⟨1,?_⟩,?_⟩
  · intro u
    funext i
    change ((-u.val) i / t (opposite u)) = -(u.val i / t u)
    rw [symm]
    exact neg_div _ _
  · intro u i
    have hat : |u.val i| ≤ 1 := (PiLp.norm_apply_le u.val i).trans_eq u.property
    have ht : 0 < t u := zero_lt_one.trans_le (pos u)
    rw [normDirection,abs_div,abs_of_pos ht]
    exact (div_le_one ht).mpr (hat.trans (pos u))
  · let e (i : Fin d) : Direction d := ⟨EuclideanSpace.single i 1,by simp⟩
    refine ⟨e,?_⟩
    have eq : frame (normDirection t) e = Matrix.diagonal (fun i => (t (e i))⁻¹) := by
      ext i j
      by_cases h : i=j
      · subst j; simp [frame,normDirection,e]
      · simp [frame,normDirection,e,Matrix.diagonal,h]
    rw [eq,Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (zero_lt_one.trans_le (pos (e i))).ne'

end DirectionalQuantileHull
