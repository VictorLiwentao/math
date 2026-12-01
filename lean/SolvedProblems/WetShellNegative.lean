module
public import SolvedProblems.WetShellBounds
public import SolvedProblems.WetShellMoments
@[expose] public section
noncomputable section
namespace WetHull
open Set Finset Real Filter MeasureTheory
open scoped Topology ContDiff
open scoped Classical in
def goodFraction (S : Set ℕ) (N : ℕ) : ℝ := ((Finset.range N).filter (fun i => i+1∈S)).card/(N:ℝ)
def lowerNaturalDensity (S : Set ℕ) := Filter.liminf (goodFraction S) atTop
def goodSizes (μ : Measure (Space 2)) (C c : ℝ) := {n : ℕ | missingMass μ n ≤ C*wetMass μ (c/n)}
namespace Shell
def denominator (k : ℕ) := (k+2).factorial
theorem a_den (k : ℕ) : a (k+1)=1/((denominator k : ℝ)*Z) := by unfold a weight denominator;ring
theorem a_rat (k : ℕ) : a k=(k+2:ℝ)*a (k+1) := by unfold a;rw [←mul_div_assoc,weight_ratio]
theorem bad_block {b C c : ℝ} (bp : 0<b) (cp : 0<c) (Cp : 0<C)
    (wet : ∀ (k : ℕ) (t : ℝ),t<b*a (k+1)→wetMass law t≤6*a (k+1)) {L T k n : ℕ}
    (start : c*Z/b<L) (floor : 12≤(denominator k:ℝ)*Z)
    (size : 6*C<(k+2:ℝ)*Real.exp (-12*T/Z))
    (lo : L*denominator k<n) (hi : n≤T*denominator k) : n∉goodSizes law C c := by
  have pd : (0:ℝ)<denominator k := by unfold denominator;positivity
  have pn : 0<n := (Nat.zero_le _).trans_lt lo
  haveI : NeZero n := ⟨pn.ne'⟩
  have rn : (0:ℝ)<n := by exact_mod_cast pn
  have gl : (L:ℝ)*denominator k<n := by exact_mod_cast lo
  have gh : (n:ℝ)≤T*denominator k := by exact_mod_cast hi
  have ls : c*Z<L*b := (div_lt_iff₀ bp).mp start
  have low : c/n<b*a (k+1) := by
    rw [a_den,mul_one_div,div_lt_div_iff₀ rn (mul_pos pd Zpos)]
    nlinarith [mul_lt_mul_of_pos_right ls pd,mul_lt_mul_of_pos_right gl bp]
  have sm : 6*a (k+1)≤1/2 := by
    rw [a_den,mul_one_div,div_le_div_iff₀ (mul_pos pd Zpos) (by norm_num : (0:ℝ)<2)];linarith
  have expbound : Real.exp (-12*T/Z) ≤ Real.exp (-2*(6*a (k+1))*n) := by
    apply Real.exp_le_exp.mpr
    rw [a_den]
    calc
      _ = (-12*((T:ℝ)*denominator k))/((denominator k:ℝ)*Z) := by field_simp [Zpos.ne',pd.ne']
      _ ≤ (-12*n)/((denominator k:ℝ)*Z) := div_le_div_of_nonneg_right (by linarith) (mul_pos pd Zpos).le
      _ = _ := by ring
  have miss := (mul_le_mul_of_nonneg_left expbound (a_pos k).le).trans (shell_miss k n sm)
  have l := mul_lt_mul_of_pos_right size (a_pos (k+1))
  intro good
  change missingMass law n≤C*wetMass law (c/n) at good
  rw [a_rat] at miss
  nlinarith [mul_le_mul_of_nonneg_left (wet k _ low) Cp.le]

theorem arbitrarily_sparse {C c ε : ℝ} (Cp : 0<C) (cp : 0<c) (ep : 0<ε) (N₀ : ℕ) :
    ∃ N≥N₀,goodFraction (goodSizes law C c) N≤ε := by
  classical
  obtain ⟨b,bp,wet⟩ := wet_bound
  obtain ⟨L,start⟩ := exists_nat_gt (c*Z/b)
  obtain ⟨T,ht⟩ := exists_nat_gt ((L:ℝ)/ε+1)
  have tp : 0<T := by exact_mod_cast (show (0:ℝ)<T by linarith [div_nonneg (Nat.cast_nonneg L : (0:ℝ)≤L) ep.le])
  let E := Real.exp (-12*T/Z)
  have epos : 0<E := exp_pos _
  obtain ⟨k,hk⟩ := exists_nat_gt ((N₀:ℝ)+12/Z+(6*C)/E+2)
  have dpos : 0<denominator k := (k+2).factorial_pos
  have dge : k+2≤denominator k := Nat.self_le_factorial _
  have kfar : N₀≤k := by exact_mod_cast (show (N₀:ℝ)≤k by linarith [div_pos (by norm_num : (0:ℝ)<12) Zpos, div_pos (by linarith : 0<6*C) epos])
  have floor : 12≤(denominator k:ℝ)*Z := (div_le_iff₀ Zpos).mp (by
    have d' : (k:ℝ)+2≤denominator k := by exact_mod_cast dge
    linarith [(Nat.cast_nonneg N₀ : (0:ℝ)≤N₀),div_pos (by linarith : 0<6*C) epos])
  have size : 6*C<(k+2:ℝ)*E := (div_lt_iff₀ epos).mp (by linarith [(Nat.cast_nonneg N₀ : (0:ℝ)≤N₀),div_pos (by norm_num : (0:ℝ)<12) Zpos])
  let D := denominator k
  have card : ((Finset.range (T*D)).filter (fun i => i+1∈goodSizes law C c)).card≤L*D := by
    apply (Finset.card_le_card (t:=Finset.range (L*D)) ?_).trans_eq (Finset.card_range _)
    intro i hi
    obtain ⟨hin,hgood⟩ := mem_filter.mp hi
    rw [Finset.mem_range] at hin ⊢
    by_contra! low
    exact bad_block bp cp Cp wet start floor size (Nat.lt_succ_of_le low) hin hgood
  refine ⟨T*D,kfar.trans ((by omega : k≤D).trans (Nat.le_mul_of_pos_left D tp)),?_⟩
  change (_:ℝ)/((T*D:ℕ):ℝ)≤ε
  apply (div_le_iff₀ (by exact_mod_cast Nat.mul_pos tp dpos)).mpr
  push_cast
  have le : (L:ℝ)≤ε*T := (div_le_iff₀ ep).mp (by linarith) |>.trans_eq (mul_comm ..)
  exact (by exact_mod_cast card : (_:ℝ)≤(L:ℝ)*D).trans (by nlinarith [mul_le_mul_of_nonneg_right le (Nat.cast_nonneg D : (0:ℝ)≤D)])

theorem lower_density_zero {C c : ℝ} (Cp : 0<C) (cp : 0<c) : lowerNaturalDensity (goodSizes law C c)=0 := by
  let S := goodSizes law C c
  have nn (N : ℕ) : 0≤goodFraction S N := by unfold goodFraction;positivity
  have ub (N : ℕ) : goodFraction S N≤1 := by
    cases N with
    | zero => simp [goodFraction]
    | succ N =>
      classical
      apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos N))).mpr
      simpa using (show (((range (N+1)).filter (fun i => i+1∈S)).card:ℝ)≤N+1 by exact_mod_cast (card_filter_le _ _).trans_eq (card_range (N+1)))
  apply le_antisymm
  · apply le_of_forall_gt
    intro ε ep
    exact (liminf_le_of_frequently_le (frequently_atTop.mpr (arbitrarily_sparse Cp cp (half_pos ep))) (isBoundedUnder_of ⟨0,nn⟩)).trans_lt (half_lt_self ep)
  · exact le_liminf_of_le (isBoundedUnder_of ⟨1,ub⟩).isCoboundedUnder_ge (Eventually.of_forall nn)
end Shell

/-- A rotationally invariant everywhere-positive smooth probability density in the
plane, with all norm moments finite, disproves every positive natural-density
constant-factor wet-part bound. -/
theorem smooth_shell_counterexample :
    ∃ (μ : Measure (Space 2)) (f : Space 2 → ℝ), IsProbabilityMeasure μ ∧
    μ=volume.withDensity (fun x => ENNReal.ofReal (f x)) ∧ ContDiff ℝ ∞ f ∧ (∀ x,0<f x) ∧
    (∀ U : Space 2 ≃ₗᵢ[ℝ] Space 2,μ.map U=μ) ∧ (∀ m : ℕ,Integrable (fun x : Space 2 => ‖x‖^m) μ) ∧
    ∀ C>0,∀ c>0,lowerNaturalDensity (goodSizes μ C c)=0 :=
  ⟨Shell.law,Shell.density,inferInstance,Shell.law_density,Shell.density_smooth,Shell.density_pos,
    Shell.rotation,Shell.all_moments,fun _ C _ c => Shell.lower_density_zero C c⟩

/-- One and the same law and its positive factorial weights meet the two shell
estimates. The inequalities use the actual halfspace depths and iid hulls. -/
theorem smooth_shell_estimates :
    ∃ (μ : Measure (Space 2)) (α : ℕ → ℝ) (b : ℝ),IsProbabilityMeasure μ ∧ 0<b ∧
      (∀ k,0<α k ∧ α k=(k+2:ℝ)*α (k+1)) ∧
      (∀ (k : ℕ) (t : ℝ),t<b*α (k+1) → wetMass μ t≤6*α (k+1)) ∧
      (∀ (k n : ℕ),0<n → 6*α (k+1)≤1/2 →
        α k * Real.exp (-2*(6*α (k+1))*n) ≤ ∫ P,μ.real (hull P)ᶜ ∂iid μ n) := by
  obtain ⟨b,bp,hw⟩ := Shell.wet_bound
  refine ⟨Shell.law,Shell.a,b,inferInstance,bp,fun k => ⟨Shell.a_pos k,Shell.a_rat k⟩,hw,fun k n hn small => ?_⟩
  have : NeZero n := ⟨hn.ne'⟩
  rw [←missing_expectation Shell.law]
  exact Shell.shell_miss k n small

/-- The same counterexample stated with the expected probability mass outside the
convex hull of the independent sample, as in the manuscript. -/
theorem smooth_shell_expected :
    ∃ (μ : Measure (Space 2)) (f : Space 2 → ℝ), IsProbabilityMeasure μ ∧
    μ=volume.withDensity (fun x => ENNReal.ofReal (f x)) ∧ ContDiff ℝ ∞ f ∧ (∀ x,0<f x) ∧
    (∀ U : Space 2 ≃ₗᵢ[ℝ] Space 2,μ.map U=μ) ∧ (∀ m : ℕ,Integrable (fun x : Space 2 => ‖x‖^m) μ) ∧
    ∀ C>0,∀ c>0,lowerNaturalDensity {n : ℕ | (∫ P,μ.real (hull P)ᶜ ∂iid μ n) ≤ C*wetMass μ (c/n)}=0 := by
  obtain ⟨μ,f,prob,eq,sm,pos,rot,mom,th⟩ := smooth_shell_counterexample
  letI := prob
  refine ⟨μ,f,prob,eq,sm,pos,rot,mom,fun C Cp c cp => ?_⟩
  let S := {n : ℕ | (∫ P,μ.real (hull P)ᶜ ∂iid μ n) ≤ C*wetMass μ (c/n)}
  have fractions (N : ℕ) : goodFraction S N=goodFraction (goodSizes μ C c) N := by
    classical
    unfold goodFraction
    congr 2
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro i _
    change ((∫ P,μ.real (hull P)ᶜ ∂iid μ (i+1)) ≤ C*wetMass μ (c/(i+1:ℕ))) ↔ _
    rw [←missing_expectation (n:=i+1) μ]
    rfl
  exact (congrArg (fun g => Filter.liminf g atTop) (funext fractions)).trans (th C Cp c cp)
end WetHull
