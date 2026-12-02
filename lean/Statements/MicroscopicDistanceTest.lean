module
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Tactic
@[expose] public section

noncomputable section

namespace MicroscopicDistanceTest
open Matrix Filter Set Finset
open scoped Topology

/-- The ordinary similarity matrix of the entire point set. -/
def similarity {X : Type*} [Dist X] (t : ℝ) : Matrix X X ℝ :=
  fun x y => Real.exp (-t * dist x y)

/-- At all sufficiently small positive scales the original weighting equations
have unique solutions, including for metrics whose distance matrix is singular. -/
theorem similarity_nonsingular {X : Type*} [Fintype X] [DecidableEq X] [MetricSpace X] :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (similarity (X := X) t).det ≠ 0 := by
  let f : ℝ → ℝ := fun t => (similarity (X := X) t).det
  have analytic : AnalyticOnNhd ℝ f univ := by
    intro x _
    simp only [f, Matrix.det_apply, similarity]
    apply Finset.analyticAt_fun_sum
    intro σ _
    simp only [Units.smul_def, zsmul_eq_mul]
    apply AnalyticAt.mul analyticAt_const
    apply Finset.analyticAt_fun_prod
    intro i _
    exact analyticAt_rexp.comp ((analyticAt_id.neg).mul analyticAt_const)
  have limit : Tendsto (similarity (X := X)) atTop (𝓝 1) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    by_cases h : i = j
    · subst j
      simp [similarity]
    · change Tendsto (fun t : ℝ => Real.exp (-t * dist i j)) atTop (𝓝 ((1 : Matrix X X ℝ) i j))
      rw [Matrix.one_apply_ne h]
      simpa only [Function.comp_def, id_eq, neg_mul] using
        Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_id.atTop_mul_const (dist_pos.mpr h))
  have detLimit : Tendsto f atTop (𝓝 1) := by
    simpa only [f, Function.comp_def, id_eq, Matrix.det_one] using continuous_id.matrix_det.continuousAt.tendsto.comp limit
  obtain localZero | nonzero := (analytic 0 (mem_univ _)).eventually_eq_zero_or_eventually_ne_zero
  · have allZero := analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero
                      isPreconnected_univ (mem_univ 0) localZero
    have e : f = fun _ => 0 := funext fun x => allZero (mem_univ x)
    rw [e] at detLimit
    norm_num at detLimit
  · exact nonzero.filter_mono (nhdsWithin_mono _ fun x (hx : 0 < x) => ne_of_gt hx)

section Quotient

variable {I : Type*} [Fintype I] [DecidableEq I] {S : I → Type*}
  [∀ i, Fintype (S i)] [MetricSpace (Σ i, S i)]

/-- A representative of each nonempty class; the column average includes self-distances. -/
def average (r : ∀ i, S i) (g : ℝ → ℝ) (i j : I) : ℝ :=
  (∑ b : S j, g (dist (⟨i, r i⟩ : Σ i, S i) ⟨j, b⟩)) / Fintype.card (S j)

def quotient (r : ∀ i, S i) (t : ℝ) : Matrix I I ℝ :=
  fun i j => average r (fun d => Real.exp (-t * d)) i j

def distances (r : ∀ i, S i) : Matrix I I ℝ := fun i j => average r id i j

omit [Fintype I] [DecidableEq I] in
private theorem quotient_zero (r : ∀ i, S i) (i j : I) : quotient r 0 i j = 1 := by
  have : Nonempty (S j) := ⟨r j⟩
  simp [quotient, average, Fintype.card_ne_zero]

omit [Fintype I] [DecidableEq I] in
private theorem quotient_deriv (r : ∀ i, S i) (i j : I) :
    HasDerivAt (fun t => quotient r t i j) (-distances r i j) 0 := by
  let d (b : S j) := dist (⟨i, r i⟩ : Σ i, S i) ⟨j, b⟩
  have he (b : S j) : HasDerivAt (fun t : ℝ => Real.exp (-t * d b)) (-d b) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).neg.mul_const (d b)).exp)
  simpa [d, quotient, average, distances, Finset.sum_neg_distrib, neg_div] using
    (HasDerivAt.fun_sum (u := Finset.univ) fun b _ => he b).div_const (Fintype.card (S j) : ℝ)

/-- In the row indexed by the base class the limiting equation is total mass one.
All other rows set the difference of two distance averages to zero. -/
def limiting (r : ∀ i, S i) (base : I) : Matrix I I ℝ :=
  fun i j => if i = base then 1 else distances r base j - distances r i j

def transformed (r : ∀ i, S i) (base : I) (t : ℝ) : Matrix I I ℝ :=
  fun i j => if i = base then quotient r t base j
             else (quotient r t i j - quotient r t base j) / t

omit [Fintype I] in
private theorem transformed_limit (r : ∀ i, S i) (base : I) :
    Tendsto (transformed r base) (𝓝[>] 0) (𝓝 (limiting r base)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  by_cases e : i = base
  · simpa only [transformed, limiting, ite_eq_left e, ← quotient_zero r base j] using
      (quotient_deriv r base j).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · have h := ((quotient_deriv r i j).sub (quotient_deriv r base j)).tendsto_slope_zero_right
    simpa [transformed, limiting, e, quotient_zero, div_eq_inv_mul, sub_eq_add_neg,
      add_comm] using h

private def rhs (base : I) : I → ℝ := fun i => if i = base then 1 else 0

private theorem solve {J : Type*} [Fintype J] [DecidableEq J] (M : Matrix J J ℝ)
    (b : J → ℝ) (h : M.det ≠ 0) : M *ᵥ (M⁻¹ *ᵥ b) = b := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), Matrix.one_mulVec]

private theorem unique_sol {J : Type*} [Fintype J] [DecidableEq J] (M : Matrix J J ℝ)
    (h : M.det ≠ 0) : Function.Injective M.mulVec :=
  Matrix.mulVec_injective_iff_isUnit.mpr (M.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr h))

private theorem transformed_sol (r : ∀ i, S i) (base : I) {t : ℝ} (ht : t ≠ 0)
    (u : I → ℝ) (hu : transformed r base t *ᵥ u = rhs base) :
    quotient r t *ᵥ u = fun _ => 1 := by
  have hb := congrFun hu base
  simp [transformed, Matrix.mulVec, dotProduct, rhs] at hb
  funext i
  by_cases e : i = base
  · subst i
    exact hb
  · have hi := congrFun hu i
    simp only [transformed, e, ite_false, Matrix.mulVec, dotProduct, rhs] at hi
    simp_rw [div_mul_eq_mul_div, sub_mul, ← Finset.sum_div, Finset.sum_sub_distrib] at hi
    exact (sub_eq_zero.mp ((div_eq_zero_iff.mp hi).resolve_right ht)).trans hb

/-- Equality of the two finite multisets of distances is expressed by a permutation
of the points in the target class, separately for each origin. -/
def orbitRows (r : ∀ i, S i) : Prop :=
  ∀ (i j : I) (a : S i), ∃ e : Equiv.Perm (S j), ∀ b : S j,
    dist (⟨i, a⟩ : Σ i, S i) ⟨j, b⟩ = dist (⟨i, r i⟩ : Σ i, S i) ⟨j, e b⟩

/-- Distribute each class total equally among the points of that class. -/
def liftWeights (u : I → ℝ) (x : Σ i, S i) : ℝ := u x.1 / Fintype.card (S x.1)

omit [DecidableEq I] in
private theorem lift_sol (r : ∀ i, S i) (hr : orbitRows r) (t : ℝ) (u : I → ℝ)
    (hu : quotient r t *ᵥ u = fun _ => 1) :
    similarity t *ᵥ liftWeights (S := S) u = fun _ => 1 := by
  funext x
  obtain ⟨i, a⟩ := x
  change (∑ y : Σ i, S i, Real.exp (-t * dist (⟨i, a⟩ : Σ i, S i) y) *
    (u y.1 / Fintype.card (S y.1))) = 1
  rw [Fintype.sum_sigma]
  rw [← congrFun hu i]
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨e, he⟩ := hr i j a
  change (∑ b : S j, Real.exp (-t * dist (⟨i, a⟩ : Σ i, S i) ⟨j, b⟩) *
    (u j / Fintype.card (S j))) = _ 
  simp only [he, quotient, average]
  rw [← Finset.sum_mul, Equiv.sum_comp e (fun b => Real.exp (-t * dist (⟨i, r i⟩ : Σ i, S i) ⟨j, b⟩))]
  ring

/-- Zero projected distance means precisely that the weighted distance is
constant across rows. The projection's kernel on zero-mass vectors is trivial. -/
def kernelCondition (r : ∀ i, S i) (base : I) : Prop :=
  ∀ u : I → ℝ, (∑ i, u i) = 0 →
    (∀ i, (distances r *ᵥ u) i = (distances r *ᵥ u) base) → u = 0

private theorem limiting_apply (r : ∀ i, S i) (base : I) (u : I → ℝ) (i : I) :
    (limiting r base *ᵥ u) i =
      if i = base then ∑ j, u j else (distances r *ᵥ u) base - (distances r *ᵥ u) i := by
  by_cases hi : i = base <;>
    simp [limiting, hi, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]

private theorem limiting_det (r : ∀ i, S i) (base : I) (h : kernelCondition r base) :
    (limiting r base).det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  apply (limiting r base).isUnit_iff_isUnit_det.mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v e
  have ez : limiting r base *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, e, sub_self]
  apply sub_eq_zero.mp
  apply h
  · simpa [limiting_apply] using congrFun ez base
  · intro i
    by_cases he : i = base
    · rw [he]
    · exact (sub_eq_zero.mp (by simpa [limiting_apply, he] using congrFun ez i)).symm

/-- For an arbitrary orbit partition satisfying the projected distance test the
microscopic weighting exists. Its class totals uniquely solve the mass and
projected-distance equations, and the unique full weighting converges pointwise
to the class totals divided by the corresponding class sizes. -/
theorem microscopic_distance_test (r : ∀ i, S i) (base : I) (hr : orbitRows r)
    (hk : kernelCondition r base) :
    ∃! u : I → ℝ, (∑ i, u i) = 1 ∧
      (∀ i, (distances r *ᵥ u) i = (distances r *ᵥ u) base) ∧
      ∃ w : ℝ → (Σ i, S i) → ℝ,
        (∀ᶠ t : ℝ in 𝓝[>] 0, similarity t *ᵥ w t = (fun _ => 1) ∧
          ∀ z, similarity t *ᵥ z = (fun _ => 1) → z = w t) ∧
        Tendsto w (𝓝[>] 0) (𝓝 (liftWeights u)) := by
  classical
  let A := limiting r base
  let M := transformed r base
  let b := rhs base
  let u := A⁻¹ *ᵥ b
  let v := fun t => (M t)⁻¹ *ᵥ b
  have hA : A.det ≠ 0 := limiting_det r base hk
  have hAu : A *ᵥ u = b := solve A b hA
  have hm : Tendsto M (𝓝[>] 0) (𝓝 A) := transformed_limit r base
  have hmDet : Tendsto (fun t => (M t).det) (𝓝[>] 0) (𝓝 A.det) :=
    continuous_id.matrix_det.continuousAt.tendsto.comp hm
  have huInv : ContinuousAt (Ring.inverse : ℝ → ℝ) A.det := by
    have e : (Ring.inverse : ℝ → ℝ) = Inv.inv := funext Ring.inverse_eq_inv
    rw [e]
    exact continuousAt_inv₀ hA
  have hvInv := (continuousAt_matrix_inv A huInv).tendsto.comp hm
  have hv : Tendsto v (𝓝[>] 0) (𝓝 u) :=
    (continuous_id.matrix_mulVec (continuous_const (y := b))).continuousAt.tendsto.comp hvInv
  refine ⟨u, ⟨?_, ?_, (fun t => liftWeights (v t)), ?_, ?_⟩, ?_⟩
  · simpa [A, b, rhs, limiting_apply] using congrFun hAu base
  · intro i
    by_cases he : i = base
    · rw [he]
    · exact (sub_eq_zero.mp (by simpa [A, b, rhs, limiting_apply, he] using congrFun hAu i)).symm
  · filter_upwards [self_mem_nhdsWithin, hmDet.eventually_ne hA,
      similarity_nonsingular (X := Σ i, S i)] with t (ht : 0 < t) hM hFull
    have eqn := lift_sol r hr t (v t) (transformed_sol r base ht.ne' (v t) (solve (M t) b hM))
    exact ⟨eqn, fun z hz => unique_sol _ hFull (hz.trans eqn.symm)⟩
  · apply tendsto_pi_nhds.mpr
    intro x
    exact ((tendsto_pi_nhds.mp hv) x.1).div_const _
  · intro z hz
    apply unique_sol A hA
    rw [hAu]
    funext i
    by_cases he : i = base <;> simp [A, b, rhs, limiting_apply, he, hz.1, hz.2.1 i]

/-- The distance matrix alone determines the class totals. -/
theorem unique_totals (r : ∀ i, S i) (base : I) (hk : kernelCondition r base) :
    ∃! u : I → ℝ, (∑ i, u i) = 1 ∧
      ∀ i, (distances r *ᵥ u) i = (distances r *ᵥ u) base := by
  let A := limiting r base
  have hA : A.det ≠ 0 := limiting_det r base hk
  have eqn := solve A (rhs base) hA
  refine ⟨A⁻¹ *ᵥ rhs base, ⟨?_, ?_⟩, ?_⟩
  · simpa [A, rhs, limiting_apply] using congrFun eqn base
  · intro i
    by_cases he : i = base
    · rw [he]
    · exact (sub_eq_zero.mp (by simpa [A, rhs, limiting_apply, he] using congrFun eqn i)).symm
  · intro z hz
    apply unique_sol A hA
    rw [eqn]
    funext i
    by_cases he : i = base <;> simp [A, rhs, limiting_apply, he, hz.1, hz.2 i]

end Quotient

/-- With two classes and cross-distance one, these are the two class totals. -/
theorem two_class_totals {A B x y : ℝ} (hn : 2 - A - B ≠ 0) (hm : x + y = 1)
    (he : A*x + y = x + B*y) :
    x = (1-B)/(2-A-B) ∧ y = (1-A)/(2-A-B) := by
  constructor <;> apply (eq_div_iff hn).mpr <;> nlinarith [congrArg (A * ·) hm, congrArg (B * ·) hm]

/-- The per-point weights in the singular five- and seven-point examples. -/
theorem singular_curve_weights {a b x y : ℝ} (hm : x+y=1) :
    (a*b=3 → a ≠ 3/2 → (2*a/3)*x+y=x+(b/2)*y →
      x/3=1/(3-2*a) ∧ y/2= -a/(3-2*a)) ∧
    (2*a*b=3 → a ≠ 1 → a*x+y=x+(2*b/3)*y →
      x/4=1/(4*(1-a)) ∧ y/3= -a/(3*(1-a))) := by
  constructor
  · intro hab ha he
    have nz : 3-2*a ≠ 0 := by intro h; apply ha; linarith
    have factored : (3-2*a)*(2*a*x+3*y)=0 := by
      linear_combination -6*a*he - 3*y*hab
    have relation := (mul_eq_zero.mp factored).resolve_left nz
    have h1 : (3-2*a)*x=3 := by linarith
    constructor <;> apply (eq_div_iff nz).mpr <;> nlinarith [congrArg ((3-2*a)*·) hm]
  · intro hab ha he
    have nz : 1-a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
    have factored : (1-a)*(a*x+y)=0 := by
      linear_combination -a*he - (y/3)*hab
    have relation := (mul_eq_zero.mp factored).resolve_left nz
    have h1 : (1-a)*x=1 := by linarith
    constructor <;> apply (eq_div_iff (mul_ne_zero (by norm_num) nz)).mpr <;>
      nlinarith [congrArg ((1-a)*·) hm]

end MicroscopicDistanceTest
