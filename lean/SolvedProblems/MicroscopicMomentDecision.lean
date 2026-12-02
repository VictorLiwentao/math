module
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Tactic
@[expose] public section

noncomputable section

namespace MicroscopicMomentDecision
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

section Moments
variable {J : Type*} [Fintype J]
def moment (w c : J → ℝ) (k : ℕ) := ∑ j, w j * c j ^ k
def exponentialSum (w c : J → ℝ) (t : ℝ) := ∑ j, w j * Real.exp ((-c j) * t)

private theorem sum_analytic (w c : J → ℝ) : AnalyticAt ℝ (exponentialSum w c) 0 := by
  unfold exponentialSum
  fun_prop

private theorem sum_derivative (w c : J → ℝ) (k : ℕ) :
    iteratedDeriv k (exponentialSum w c) 0 = (-1)^k * moment w c k := by
  unfold exponentialSum moment
  rw [iteratedDeriv_fun_sum (by intros; fun_prop), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [iteratedDeriv_const_mul _ (by fun_prop)]
  rw [iteratedDeriv_exp_const_mul]
  simp only [mul_zero, Real.exp_zero, mul_one]
  rw [show -c j = (-1) * c j by ring, mul_pow]
  ring

private theorem vanishing_product (w c : J → ℝ) {n : ℕ}
    (h : ∀ k < n, moment w c k = 0) (s : Finset J) (k : ℕ) (hk : s.card + k < n) :
    (∑ j, w j * c j ^ k * ∏ i ∈ s, (c j - c i)) = 0 := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simpa [moment] using h k (by simpa using hk)
  | @insert a s ha ih =>
    simp only [Finset.card_insert_of_notMem ha] at hk
    have hs := ih (k+1) (by omega)
    have ht := ih k (by omega)
    simp only [Finset.prod_insert ha]
    calc
      _ = (∑ j, w j * c j ^ (k+1) * ∏ i ∈ s, (c j-c i)) -
          (∑ j, w j * c j ^ k * ∏ i ∈ s, (c j-c i)) * c a := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro j _
            rw [pow_succ]
            ring
      _ = 0 := by rw [hs, ht]; ring

/-- A nonzero weight at a cost unique in the list makes one of the first
cardinality-many moments nonzero, even when all other costs have ties. -/
theorem first_nonzero_moment [DecidableEq J] (w c : J → ℝ) (j₀ : J) (hw : w j₀ ≠ 0)
    (hc : ∀ j ≠ j₀, c j ≠ c j₀) :
    ∃ r < Fintype.card J, moment w c r ≠ 0 ∧ ∀ k < r, moment w c k = 0 := by
  classical
  have hn : ∃ k < Fintype.card J, moment w c k ≠ 0 := by
    by_contra! hall
    let s := Finset.univ.erase j₀
    have hn : 0 < Fintype.card J := Fintype.card_pos_iff.mpr ⟨j₀⟩
    have hz := vanishing_product w c hall s 0 (by simp [s, Finset.card_erase_of_mem]; omega)
    have zeros (j : J) (hj : j ≠ j₀) : (∏ i ∈ s, (c j - c i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩) (sub_self _)
    rw [Finset.sum_eq_single j₀ (by intro j _ hj; simp [zeros j hj]) (by simp)] at hz
    have hp : (∏ i ∈ s, (c j₀ - c i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi =>
      sub_ne_zero.mpr (Ne.symm (hc i (Finset.mem_erase.mp hi).1))
    exact (mul_ne_zero hw hp) (by simpa using hz)
  let r := Nat.find hn
  have hr := Nat.find_spec hn
  exact ⟨r, hr.1, hr.2, fun k hk => by
    by_contra h
    exact (not_le.mpr hk) (Nat.find_min' hn ⟨lt_trans hk hr.1, h⟩)⟩

/-- The scaled Taylor series converges to the first permitted coefficient. -/
private theorem scaled_limit (w c : J → ℝ) (k : ℕ) (hz : ∀ i < k, moment w c i = 0) :
    Tendsto (fun t => exponentialSum w c t / t^k) (𝓝[>] 0)
      (𝓝 (((-1 : ℝ)^k * moment w c k) / k.factorial)) := by
  obtain ⟨F, hF, expansion⟩ := (sum_analytic w c).exists_eq_sum_add_pow_mul (k+1)
  have lim : Tendsto (fun t : ℝ => ((-1 : ℝ)^k * moment w c k) / k.factorial + t * F t)
      (𝓝[>] 0) (𝓝 (((-1 : ℝ)^k * moment w c k) / k.factorial)) := by
    simpa using (tendsto_const_nhds (x := ((-1 : ℝ)^k * moment w c k) / k.factorial)).add
      ((tendsto_id.mono_left nhdsWithin_le_nhds).mul (hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [expansion, Finset.sum_range_succ]
  have zero : (∑ i ∈ Finset.range k, (t^i / i.factorial) • iteratedDeriv i (exponentialSum w c) 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [sum_derivative, hz i (Finset.mem_range.mp hi)]
  rw [zero, zero_add, sum_derivative, pow_succ]
  simp only [smul_eq_mul]
  field_simp

/-- The finite limit criterion for a quotient of two signed cost lists.
The right hand side also determines the exact limit, including a zero weight. -/
theorem moment_ratio {J' : Type*} [Fintype J'] (w c : J → ℝ) (v d : J' → ℝ)
    (r : ℕ) (hr : moment w c r ≠ 0) (h0 : ∀ k < r, moment w c k = 0) (x : ℝ) :
    Tendsto (fun t => exponentialSum v d t / exponentialSum w c t) (𝓝[>] 0) (𝓝 x) ↔
      (∀ k < r, moment v d k = 0) ∧ x = moment v d r / moment w c r := by
  let L := (-1 : ℝ)^r
  have hl : L ≠ 0 := pow_ne_zero _ (by norm_num)
  have hf : (r.factorial : ℝ) ≠ 0 := by positivity
  have hn : L * moment w c r / r.factorial ≠ 0 := div_ne_zero (mul_ne_zero hl hr) hf
  have den := scaled_limit w c r h0
  have denNz : ∀ᶠ t : ℝ in 𝓝[>] 0, exponentialSum w c t ≠ 0 := by
    filter_upwards [den.eventually_ne hn] with t ht
    exact fun e => ht (by rw [e, zero_div])
  have direct (h : ∀ k < r, moment v d k = 0) :
      Tendsto (fun t => exponentialSum v d t / exponentialSum w c t) (𝓝[>] 0)
        (𝓝 (moment v d r / moment w c r)) := by
    have ratio := (scaled_limit v d r h).div den hn
    have eq : ((-1 : ℝ)^r * moment v d r / r.factorial) /
        ((-1 : ℝ)^r * moment w c r / r.factorial) = moment v d r / moment w c r := by
      change (L * _ / _) / (L * _ / _) = _
      field_simp
    rw [eq] at ratio
    refine ratio.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    dsimp
    field_simp
  constructor
  · intro lim
    have num : ∀ k < r, moment v d k = 0 := by
      by_contra! hex
      let k := Nat.find hex
      have hp := Nat.find_spec hex
      have before : ∀ j < k, moment v d j = 0 := by
        intro j hj
        by_contra h
        exact (not_le.mpr hj) (Nat.find_min' hex ⟨lt_trans hj hp.1, h⟩)
      have denSmall := scaled_limit w c k (fun j hj => h0 j (lt_trans hj hp.1))
      rw [h0 k hp.1, mul_zero, zero_div] at denSmall
      have together := lim.mul denSmall
      rw [mul_zero] at together
      have zero : Tendsto (fun t => exponentialSum v d t / t^k) (𝓝[>] 0) (𝓝 0) := by
        refine together.congr' ?_
        filter_upwards [denNz] with t nz
        field_simp
      have bad := tendsto_nhds_unique (scaled_limit v d k before) zero
      exact (div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hp.2)
        (by positivity)) bad
    exact ⟨num, tendsto_nhds_unique lim (direct num)⟩
  · rintro ⟨h, rfl⟩
    exact direct h

end Moments

section Decision
variable {X : Type*} [Fintype X] [DecidableEq X] [MetricSpace X]

/-- The denominator includes every distance. The numerator for coordinate j
replaces column j with ones, so that its term in the exponent is zero. -/
def permutationCost (skipColumn : Option X) (σ : Equiv.Perm X) : ℝ :=
  ∑ i, if some i = skipColumn then 0 else dist (σ i) i

def permutationSign (σ : Equiv.Perm X) : ℝ := ((Equiv.Perm.sign σ : ℤ) : ℝ)

private def costMatrix (skipColumn : Option X) (t : ℝ) : Matrix X X ℝ :=
  fun i j => Real.exp ((-(if some j = skipColumn then 0 else dist i j)) * t)

private theorem costMatrix_det (skipColumn : Option X) (t : ℝ) :
    (costMatrix skipColumn t).det = exponentialSum permutationSign (permutationCost skipColumn) t := by
  rw [Matrix.det_apply]
  unfold exponentialSum
  apply Finset.sum_congr rfl
  intro σ _
  simp only [permutationSign, Units.smul_def, zsmul_eq_mul, costMatrix, permutationCost]
  rw [← Real.exp_sum, ← Finset.sum_mul, Finset.sum_neg_distrib]

omit [Fintype X] in
private theorem costMatrix_none (t : ℝ) :
    costMatrix (X := X) none t = similarity t := by
  ext i j
  simp [costMatrix, similarity, mul_comm]

omit [Fintype X] in
private theorem costMatrix_some (t : ℝ) (j : X) :
    costMatrix (some j) t = (similarity t).updateCol j (fun _ => 1) := by
  ext x y
  by_cases e : y=j <;> simp [costMatrix, similarity, e, mul_comm]

private theorem permutationCost_unique (σ : Equiv.Perm X) (hσ : σ ≠ 1) :
    permutationCost none σ ≠ permutationCost (X := X) none 1 := by
  obtain ⟨j, hj⟩ : ∃ j, σ j ≠ j := by
    by_contra! h
    exact hσ (Equiv.ext h)
  simp only [permutationCost, reduceCtorEq, ite_false, Equiv.Perm.one_apply,
    dist_self, Finset.sum_const_zero]
  exact (lt_of_lt_of_le (dist_pos.mpr hj) (Finset.single_le_sum
    (fun i _ => dist_nonneg (x := σ i) (y := i)) (Finset.mem_univ j))).ne'

/-- The no-symmetry finite test. One denominator moment is nonzero before N!.
A proposed vector is the limit of the actual unique similarity weightings
exactly when all lower numerator moments vanish and its entries are the indicated ratios. -/
theorem finite_moment_decision :
    ∃ r < (Fintype.card X).factorial,
      moment permutationSign (permutationCost (X := X) none) r ≠ 0 ∧
      (∀ k < r, moment permutationSign (permutationCost (X := X) none) k = 0) ∧
      ∀ u : X → ℝ,
        Tendsto (fun t => (similarity (X := X) t)⁻¹ *ᵥ (fun _ => (1 : ℝ))) (𝓝[>] 0) (𝓝 u) ↔
        ∀ j, (∀ k < r, moment permutationSign (permutationCost (some j)) k = 0) ∧
          u j = moment permutationSign (permutationCost (some j)) r /
            moment permutationSign (permutationCost (X := X) none) r := by
  have h1 : permutationSign (1 : Equiv.Perm X) ≠ 0 := by simp [permutationSign]
  obtain ⟨r, hn, hr, h0⟩ := first_nonzero_moment permutationSign (permutationCost (X := X) none)
    1 h1 permutationCost_unique
  refine ⟨r, by simpa [Fintype.card_perm] using hn, hr, h0, ?_⟩
  intro u
  rw [tendsto_pi_nhds]
  apply forall_congr'
  intro j
  rw [← moment_ratio permutationSign (permutationCost (X := X) none) permutationSign
    (permutationCost (some j)) r hr h0 (u j)]
  apply tendsto_congr'
  filter_upwards [similarity_nonsingular (X := X)] with t ht
  rw [← costMatrix_det, ← costMatrix_det, costMatrix_some, costMatrix_none, ← Matrix.cramer_apply]
  apply (eq_div_iff ht).mpr
  have e := congrFun ((similarity t).det_smul_inv_mulVec_eq_cramer (fun _ => (1:ℝ))
    (isUnit_iff_ne_zero.mpr ht)) j
  simpa [smul_eq_mul, mul_comm] using e

end Decision
end MicroscopicMomentDecision
