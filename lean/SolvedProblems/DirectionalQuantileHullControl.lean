module

public import SolvedProblems.DirectionalQuantileHullGeometry

@[expose] public section
noncomputable section
namespace DirectionalQuantileHull
open MeasureTheory Set Filter Topology Matrix
open scoped Pointwise RealInnerProductSpace

def allBelow {d n : ℕ} (u : Direction d) (s : ℝ) : Set (Fin n → Space d) :=
  univ.pi fun _ => cut u s

lemma allBelow_iff {d n : ℕ} {x : Fin n → Space d} {u : Direction d} {s : ℝ} :
    x ∈ allBelow u s ↔ ∀ j, ⟪u.val,x j⟫ ≤ s := by simp [allBelow,Set.mem_pi,cut]

private lemma allBelow_meas {d n : ℕ} (u : Direction d) (s : ℝ) : MeasurableSet (allBelow (n:=n) u s) :=
  MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_le
    (innerSL ℝ u.val).continuous.measurable measurable_const

private lemma allBelow_prob {d n : ℕ} (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (u : Direction d) (s : ℝ) : (iid μ n).real (allBelow u s) = (μ.real (cut u s))^n := by
  simp [iid,allBelow,Measure.real,Measure.pi_pi]

/-- Failure of the two tests in a finite direction family is bounded by the sum
of the explicit iid order-statistic tails. -/
theorem finite_test_prob {d n : ℕ} (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (G : Set (Fin n → Space d)) (T : Finset (Direction d)) (hi lo : Direction d → ℝ)
    (α β : ℝ) (upper : ∀ u, μ.real (cut u (hi u)) = α)
    (lower : ∀ u, μ.real (cut u (lo u)) = β)
    (good : ∀ x, (∀ u ∈ T, x ∈ allBelow u (hi u) ∧ x ∉ allBelow u (lo u)) → x ∈ G) :
    1-T.card*((1-α^n)+β^n) ≤ (iid μ n).real G := by
  classical
  let bad (u : Direction d) := (allBelow (n:=n) u (hi u))ᶜ ∪ allBelow u (lo u)
  let B := ⋃ u ∈ T, bad u
  have mb : MeasurableSet B := T.measurableSet_biUnion fun u _ =>
    (allBelow_meas _ _).compl.union (allBelow_meas _ _)
  have sub : Bᶜ ⊆ G := by
    intro x hx
    apply good x
    intro u hu
    have nb : x ∉ bad u := fun h => hx (mem_iUnion.mpr ⟨u,mem_iUnion.mpr ⟨hu,h⟩⟩)
    simpa [bad] using nb
  have m := measureReal_mono (μ:=iid μ n) sub
  rw [measureReal_compl mb,probReal_univ] at m
  have bound (u) : (iid μ n).real (bad u) ≤ (1-α^n)+β^n := by
    have hu := measureReal_union_le (μ:=iid μ n) (allBelow u (hi u))ᶜ (allBelow u (lo u))
    rwa [measureReal_compl (allBelow_meas _ _),probReal_univ,allBelow_prob,allBelow_prob,upper,lower] at hu
  have union : (iid μ n).real B ≤ T.card*((1-α^n)+β^n) := calc
    _ ≤ ∑ u ∈ T, (iid μ n).real (bad u) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _u ∈ T, ((1-α^n)+β^n) := Finset.sum_le_sum fun u _ => bound u
    _ = _ := by simp [mul_add]
  linarith

/-- Extending upper and lower support tests to all directions gives the two
actual set inclusions. Separation supplies a witness direction if the inner
dilate is missed by the sampled hull. -/
private lemma success_of_support {d n : ℕ} (hn : 0 < n) (q : Direction d → ℝ → ℝ)
    (δ : ℝ) (hd : 0 < δ) (hd' : δ < 1) (x : Fin n → Space d)
    (hi : ∀ u j, ⟪u.val,x j⟫ ≤ (1+δ)*q u (1/n))
    (lo : ∀ u, ∃ j, (1-δ)*q u (1/n) ≤ ⟪u.val,x j⟫) :
    x ∈ success (quantileBody q n) δ n := by
  constructor
  · rintro _ ⟨z,hz,rfl⟩
    by_contra no
    obtain ⟨f,b,small,big⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ (range x))
      ((finite_range x).isClosed_convexHull ℝ) no
    let v := (InnerProductSpace.toDual ℝ (Space d)).symm f
    have eval (s : Space d) : ⟪v,s⟫ = f s := InnerProductSpace.toDual_symm_apply
    have vne : v ≠ 0 := by
      intro e
      let i : Fin n := ⟨0,hn⟩
      have l := eval (x i)
      have r := eval ((1-δ) • z)
      rw [e,inner_zero_left] at l r
      linarith only [l,r,small (x i) (subset_convexHull _ _ (mem_range_self i)),big]
    have vp := norm_pos_iff.mpr vne
    let u : Direction d := ⟨‖v‖⁻¹ • v,by simp [norm_smul,vp.ne']⟩
    have scaled (s : Space d) : ⟪u.val,s⟫ = ‖v‖⁻¹ * f s := by
      change ⟪‖v‖⁻¹ • v,s⟫ = _
      rw [real_inner_smul_left,eval]
    have yz : ⟪u.val,z⟫ ≤ q u (1/n) := mem_iInter.mp hz u
    obtain ⟨i,hit⟩ := lo u
    have order : ⟪u.val,(1-δ) • z⟫ ≤ ⟪u.val,x i⟫ := by
      rw [real_inner_smul_right]
      exact (mul_le_mul_of_nonneg_left yz (by linarith)).trans hit
    rw [scaled,scaled,mul_le_mul_iff_right₀ (inv_pos.mpr vp)] at order
    exact (not_lt_of_ge order) ((small _ (subset_convexHull _ _ (mem_range_self i))).trans big)
  · intro y hy
    have rate : 0 < 1+δ := by linarith
    refine ⟨(1+δ)⁻¹ • y,mem_iInter.mpr fun u => ?_,by simp only [smul_smul,mul_inv_cancel₀ rate.ne',one_smul]⟩
    have hcut : hull x ⊆ cut u ((1+δ)*q u (1/n)) :=
      convexHull_min (forall_mem_range.mpr (hi u)) ((convex_Iic _).linear_preimage (innerSL ℝ u.val).toLinearMap)
    change ⟪u.val,(1+δ)⁻¹ • y⟫ ≤ _
    rw [real_inner_smul_right,← div_eq_inv_mul,div_le_iff₀ rate,mul_comm]
    exact hcut hy

theorem uniform_test_bound (d : ℕ) (δ : ℝ) (hd : 0 < δ) (hd' : δ < 1) :
    ∃ M : ℕ, ∀ (q : Direction d → ℝ → ℝ) (n : ℕ), 0 < n →
      (∀ u, 1 ≤ q u (1/n)) → (∀ u, q (opposite u) (1/n) = q u (1/n)) →
      ∃ T : Finset (Direction d), T.card ≤ M ∧
        ∀ x : Fin n → Space d,
          (∀ u ∈ T, (∀ j, ⟪u.val,x j⟫ ≤ (1+δ/2)*q u (1/n)) ∧
            ∃ j, (1-δ/2)*q u (1/n) ≤ ⟪u.val,x j⟫) →
          x ∈ success (quantileBody q n) δ n := by
  obtain ⟨M,hM⟩ := finite_direction_tests d (Direction d) (δ/2) (by positivity)
  refine ⟨M,?_⟩
  intro q n hn pos symm
  let t (u : Direction d) := q u (1/n)
  obtain ⟨hopp,bound,spans⟩ := normDirection_tests (t:=t) pos symm
  obtain ⟨T,hT,test⟩ := hM (normDirection t) opposite hopp bound spans
  refine ⟨T,hT,?_⟩
  intro x good
  have tp (u) : 0<t u := zero_lt_one.trans_le (pos u)
  have allhi (u) (hu : u ∈ T) (j) : normDirection t u ⬝ᵥ (x j).ofLp ≤ 1+δ/2 :=
    (normDirection_value t u (x j)).trans_le ((div_le_iff₀ (tp u)).mpr ((good _ hu).1 j))
  have allbound (j) (u) (hu : u ∈ T) : normDirection t u ⬝ᵥ (x j).ofLp ≤ 2 :=
    (allhi _ hu j).trans (by linarith)
  apply success_of_support hn q δ hd hd' x
  · intro u j
    obtain ⟨v,hv,near⟩ := test u
    have hi := allhi v hv j
    have hc := (abs_le.mp (near _ (allbound j))).2
    have h : normDirection t u ⬝ᵥ (x j).ofLp ≤ 1+δ := by linarith
    rw [normDirection_value] at h
    exact (div_le_iff₀ (tp u)).mp h
  · intro u
    obtain ⟨v,hv,near⟩ := test u
    obtain ⟨j,hj⟩ := (good _ hv).2
    have lo : 1-δ/2 ≤ normDirection t v ⬝ᵥ (x j).ofLp := by
      rw [normDirection_value,le_div_iff₀ (tp _)]
      exact hj
    have hc := (abs_le.mp (near _ (allbound j))).1
    have h : 1-δ ≤ normDirection t u ⬝ᵥ (x j).ofLp := by linarith
    rw [normDirection_value] at h
    exact ⟨j,(le_div_iff₀ (tp u)).mp h⟩

end DirectionalQuantileHull
