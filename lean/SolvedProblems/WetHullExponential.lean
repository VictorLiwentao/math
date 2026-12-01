module

public import SolvedProblems.WetHullBlock
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section
namespace WetHull
open Set MeasureTheory
variable {d : ℕ} (μ : Measure (Space d)) [IsProbabilityMeasure μ]

theorem missing_meas_all (n : ℕ) (x : Space d) : MeasurableSet {P : Fin n → Space d | x∉hull P} := by
  cases n with
  | zero => simp [hull,Set.range_eq_empty]
  | succ n => exact missing_meas x

theorem miss_submul (a b : ℕ) (x : Space d) :
    missChance μ (a+b) x ≤ missChance μ a x * missChance μ b x := by
  let e : Fin a ⊕ Fin b ≃ Fin (a+b) := finSumFinEquiv
  let I := MeasurableEquiv.piCongrLeft (fun _ : Fin (a+b) => Space d) e
  let J := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => Space d)
  let F := fun P : (Fin a → Space d) × (Fin b → Space d) => I (J.symm P)
  have hp : MeasurePreserving F ((iid μ a).prod (iid μ b)) (iid μ (a+b)) :=
    (measurePreserving_piCongrLeft (fun _ => μ) e).comp (measurePreserving_sumPiEquivProdPi_symm (fun _ => μ))
  let A (m : ℕ) := {P : Fin m → Space d | x∉hull P}
  have sub : F ⁻¹' (A (a+b)) ⊆ A a ×ˢ A b := by
    intro P h
    have hleft : hull P.1 ⊆ hull (F P) := by
      apply convexHull_mono
      rintro _ ⟨i,rfl⟩
      refine ⟨e (Sum.inl i),?_⟩
      exact MeasurableEquiv.piCongrLeft_apply_apply e _ _
    have hright : hull P.2 ⊆ hull (F P) := by
      apply convexHull_mono
      rintro _ ⟨i,rfl⟩
      refine ⟨e (Sum.inr i),?_⟩
      exact MeasurableEquiv.piCongrLeft_apply_apply e _ _
    exact ⟨fun hx => h (hleft hx),fun hx => h (hright hx)⟩
  have h := measureReal_mono (μ:=((iid μ a).prod (iid μ b))) sub
  rw [measureReal_prod_prod] at h
  exact (congrArg ENNReal.toReal (hp.measure_preimage (missing_meas_all (a+b) x).nullMeasurableSet)).ge.trans h

theorem miss_bound_by_blocks (n k : ℕ) (x : Space d) :
    missChance μ n x ≤ (missChance μ k x)^(n/k) := by
  have aux (j : ℕ) : missChance μ (k*j) x ≤ missChance μ k x ^ j := by
    induction j with
    | zero => simp only [Nat.mul_zero,pow_zero]; exact measureReal_le_one
    | succ j ih =>
      rw [Nat.mul_succ,pow_succ]
      exact (miss_submul μ _ _ x).trans (mul_le_mul_of_nonneg_right ih measureReal_nonneg)
  calc
    missChance μ n x = missChance μ ((k*(n/k))+(n%k)) x := by rw [Nat.div_add_mod]
    _ ≤ missChance μ (k*(n/k)) x * missChance μ (n%k) x := miss_submul μ _ _ x
    _ ≤ missChance μ (k*(n/k)) x * 1 := mul_le_mul_of_nonneg_left measureReal_le_one measureReal_nonneg
    _ ≤ _ := by rw [mul_one]; exact aux (n/k)

theorem depth_bounds (x : Space d) : 0 ≤ depth μ x ∧ depth μ x ≤ 1 := by
  constructor
  · exact le_ciInf fun _ => measureReal_nonneg
  · exact (ciInf_le ⟨0,Set.forall_mem_range.mpr fun _ => measureReal_nonneg⟩ (0:Space d)).trans measureReal_le_one

theorem depth_exponential (n : ℕ) (x : Space d) :
    missChance μ n x ≤ 2 * Real.exp (-(Real.log 2/(2*(d+1:ℝ)+1)) * n * depth μ x) := by
  let δ := depth μ x
  have hδ := depth_bounds μ x
  by_cases hpos : 0 < δ
  · let k := ⌈2*((d:ℝ)+1)/δ⌉₊
    have hk : 0 < k := Nat.ceil_pos.mpr (div_pos (by positivity) hpos)
    haveI : NeZero k := ⟨hk.ne'⟩
    have kmin : 2*((d:ℝ)+1) ≤ k*δ := (div_le_iff₀ hpos).mp (Nat.le_ceil _)
    have kmax : (k:ℝ)*δ ≤ 2*((d:ℝ)+1)+1 := by
      have H := Nat.ceil_lt_add_one (show 0 ≤ 2*((d:ℝ)+1)/δ from by positivity)
      have := (mul_lt_mul_of_pos_right H hpos).le
      rw [add_mul,div_mul_cancel₀ _ hpos.ne',one_mul] at this
      linarith [show δ ≤ 1 from hδ.2]
    have non : 0 ≤ missChance μ k x := measureReal_nonneg
    have half : missChance μ k x ≤ 1/2 := by
      have h := deletion_bound μ (n:=k) x
      change ((k:ℝ)+1)*(δ*missChance μ k x) ≤ (d:ℝ)+1 at h
      by_contra! bad
      have := mul_lt_mul_of_pos_left bad (show 0 < ((k:ℝ)+1)*δ by positivity)
      nlinarith
    have he := (miss_bound_by_blocks μ n k x).trans (pow_le_pow_left₀ non half _)
    let D : ℝ := 2*((d:ℝ)+1)+1
    have hD : 0 < D := by dsimp [D]; positivity
    have divbound : (n:ℝ)*δ ≤ ((n/k:ℕ)+1:ℝ)*D := by
      have nat := Nat.mod_lt n hk
      have eq := Nat.div_add_mod n k
      have lt : n < ((n/k)+1)*k := by rw [Nat.add_mul,one_mul,Nat.mul_comm (n/k)]; omega
      have lt' : (n:ℝ) ≤ ((n/k:ℕ)+1:ℝ)*k := by exact_mod_cast lt.le
      have h1 := mul_le_mul_of_nonneg_right lt' hpos.le
      have h2 := mul_le_mul_of_nonneg_left kmax (show (0:ℝ) ≤ ((n/k:ℕ)+1:ℝ) by positivity)
      dsimp [D]; nlinarith
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have equiv : (1/2:ℝ)^(n/k) = Real.exp (-((n/k:ℕ):ℝ)*Real.log 2) := by
      rw [neg_mul,Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num : 0 < (2:ℝ))]
      simp
    rw [equiv] at he
    apply he.trans
    conv_rhs => lhs; rw [←Real.exp_log (by norm_num : 0 < (2:ℝ))]
    rw [← Real.exp_add,Real.exp_le_exp]
    have hquot : (n:ℝ)*δ/D ≤ (n/k:ℕ)+1 := (div_le_iff₀ hD).mpr divbound
    have h := mul_le_mul_of_nonneg_right hquot hlog.le
    dsimp [D,δ] at h
    simp only [div_eq_mul_inv] at h ⊢
    linarith only [h]
  · have zero : depth μ x=0 := le_antisymm (not_lt.mp hpos) hδ.1
    rw [zero,mul_zero,Real.exp_zero,mul_one]
    exact (show missChance μ n x ≤ 1 from measureReal_le_one).trans (by norm_num)

end WetHull
