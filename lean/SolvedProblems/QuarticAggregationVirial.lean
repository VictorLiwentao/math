module
public import SolvedProblems.QuarticAggregationPair
public import SolvedProblems.QuarticAggregationBall
@[expose] public section
noncomputable section
namespace QuarticAggregation
open Set Real MeasureTheory Filter
open scoped Topology ENNReal

theorem scale_derivative (b A B : ℝ) :
    HasDerivAt (scaleValue b A B) (A-(if b=0 then 1 else b*B)) 1 := by
  have q := (((hasDerivAt_pow 4 (1:ℝ)).mul_const A).div_const 4)
  by_cases bz : b=0
  · subst b
    have eq : scaleValue 0 A B = ((fun t : ℝ => t^4*A/4)-(fun t => log t+B))-(fun _ => raw 0 1) :=
      funext (fun x => by simp [scaleValue])
    rw [eq]
    simpa [Pi.sub_def] using (q.sub ((Real.hasDerivAt_log (by norm_num : (1:ℝ)≠0)).add_const B)).sub_const (raw 0 1)
  · have eq : scaleValue b A B = ((fun t : ℝ => t^4*A/4)-(fun t => t^b*B))-(fun _ => raw b 1) :=
      funext (fun x => by simp [scaleValue,bz])
    rw [eq]
    simpa [bz,Pi.sub_def] using (q.sub ((Real.hasDerivAt_rpow_const (x:=1) (p:=b) (Or.inl one_ne_zero)).mul_const B)).sub_const (raw b 1)

/-- Every minimizing probability for the actual pair-interaction energy
satisfies the dilation (virial) identity, including the logarithmic case. -/
theorem minimizer_pair_moment_identity (k : ℕ) {b : ℝ} (bl : -(k+2:ℝ)<b) (bu : b<4)
    {μ : Measure (Space k)} (hm : minimizes b μ) :
    (∫z,(separation z)^4 ∂μ.prod μ)=∫z,(separation z)^b ∂μ.prod μ := by
  letI := hm.1
  have en := minimizer_finite_energy k bl hm
  let τ := μ.prod μ
  let A := ∫z,separation z^4 ∂τ
  let B := ∫z,repulsion b (separation z) ∂τ
  have atOne := scale_energy_formula bu en (t:=1) zero_lt_one
  have id : dilation μ 1=μ := by simp [dilation]
  rw [id] at atOne
  have loc : IsLocalMin (scaleValue b A B) 1 := by
    apply Filter.Eventually.mono (Ioi_mem_nhds zero_lt_one)
    intro t tp
    have hyp := hm.2 _ (dilation_probability μ t)
    have test := scale_energy_formula bu en tp
    rw [atOne.1,test.1] at hyp
    exact (ENNReal.ofReal_le_ofReal_iff test.2).mp hyp
  have eq := loc.deriv_eq_zero
  rw [(scale_derivative b A B).deriv] at eq
  by_cases bz : b=0
  · simp [bz,A,τ] at eq ⊢
    linarith
  · rw [if_neg bz,sub_eq_zero] at eq
    change A=_
    rw [eq]
    change b*(∫z,repulsion b (separation z) ∂τ)=_
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact .of_forall (fun z => by simp [repulsion,bz];field_simp)

/-- The singular-repulsion part of the intermediate phase has no point atoms
anywhere, and every minimizer obeys the quartic/repulsive moment identity. -/
theorem transition_minimizer_necessary (k : ℕ) {b : ℝ} (bl : lowerThreshold (k+2)<b) (bu : b<upperThreshold (k+2))
    {μ : Measure (Space k)} (hm : minimizes b μ) :
    energy b μ<⊤ ∧ (∫z,(separation z)^4 ∂μ.prod μ)=∫z,(separation z)^b ∂μ.prod μ ∧
    (b≤0 → ∀x,μ {x}=0) := by
  have d := dimension_parameters (d:=(k+2:ℝ)) (by linarith [Nat.cast_nonneg (α:=ℝ) k]) bl bu
  have lo : -(k+2:ℝ)<b := by linarith only [d.2.1]
  exact ⟨minimizer_finite_energy k lo hm,minimizer_pair_moment_identity k lo d.2.2.2 hm,
    fun h x => singular_minimizer_atomless k lo h hm x⟩
end QuarticAggregation
