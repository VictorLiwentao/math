module

public import SolvedProblems.SharpExpLayer

/-! Identity covariance for the normalized exponential density. -/

@[expose] public section
noncomputable section
namespace IsotropicRadius.Cubical
open MeasureTheory Real Set Finset
open scoped RealInnerProductSpace

variable {d : ℕ}

def direction (u : Space d) (x : Fin d → ℝ) := ∑ i, x i * u i

theorem direction_eq (u x : Space d) : direction u x.ofLp = ⟪u,x⟫ := by
  simp [direction,PiLp.inner_apply]

theorem cube_direction (u : Space d) :
    (∫ x, (direction u x)^2 * density d x) = ‖u‖^2 := by
  let P (i j : Fin d) (x : Fin d → ℝ) := u i * u j * (x i*x j*density d x)
  have hP (i j : Fin d) : Integrable (P i j) := by
    let k := fun l : Fin d => (if i=l then 1 else 0)+(if j=l then 1 else 0)
    have eq (x : Fin d→ℝ) : (∏ l,(x l)^(k l))=x i*x j := by
      simp only [k,pow_add,Finset.prod_mul_distrib]
      simp
    have h := integrable_moments k
    simp_rw [eq] at h
    exact h.const_mul _
  have hQ (i : Fin d) : Integrable (fun x => ∑ j,P i j x) :=
    integrable_finsetSum _ fun j _ => hP i j
  have eq (x : Fin d→ℝ) : (direction u x)^2 * density d x = ∑ i,∑ j,P i j x := by
    rw [direction,sq,Finset.sum_mul]
    simp only [Finset.mul_sum,Finset.sum_mul]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    unfold P
    ring
  simp_rw [eq]
  rw [integral_finsetSum _ (fun i _ => hQ i)]
  have E (i : Fin d) : (∫ x,∑ j,P i j x) = u i*u i := by
    rw [integral_finsetSum _ (fun j _ => hP i j)]
    unfold P
    simp_rw [integral_const_mul,cube_covariance]
    simp
  simp_rw [E]
  exact (direction_eq u u).trans (real_inner_self_eq_norm_sq _)

theorem cube_weight (g : (Fin d → ℝ) → ℝ) :
    (∫ x in cube d,g x)*((2*radius)⁻¹)^d = ∫ x, g x*density d x := by
  have eq (x : Fin d → ℝ) : g x*density d x =
      (cube d).indicator (fun x => g x*((2*radius)⁻¹)^d) x := by
    by_cases h : x∈cube d <;> simp [density,h]
  simp_rw [eq]
  rw [integral_indicator (cube_closed d).measurableSet,integral_mul_const]

def factor (d : ℕ) := ((2*radius)⁻¹)^d * (level d)^d / d.factorial
theorem factor_pos (d : ℕ) : 0 < factor d := by
  have R := radius_pos
  have L := (gamma_level d).1
  unfold factor
  positivity

def profile (x : Fin d → ℝ) := factor d * weight x

theorem profile_moment (g : (Fin d → ℝ) → ℝ) (k : ℕ)
    (cg : Continuous g) (ng : ∀ x, 0≤g x)
    (hk : ∀ (r : ℝ), 0<r → ∀ x, g (r • x)=r^k*g x)
    (fac : ((d+k).factorial:ℝ)=(level d)^k*d.factorial) :
    Integrable (fun x => g x * profile x) ∧
    (∫ x, g x * profile x) = (∫ x, g x * density d x) := by
  obtain ⟨hi,he⟩ := weight_moment g k cg ng hk
  have h (x) : g x * profile x = factor d * (g x * weight x) := by unfold profile; ring
  simp_rw [h]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,he,fac,pow_add,← cube_weight]
  have L := (gamma_level d).1
  unfold factor
  field_simp

theorem profile_mass (d : ℕ) :
    Integrable (profile (d:=d)) ∧ (∫ x : Fin d→ℝ,profile x)=1 := by
  simpa [cube_mass] using profile_moment (d:=d) (fun _ => 1) 0 continuous_const
    (fun _ => one_pos.le) (by simp) (by simp)

theorem profile_second (u : Space d) :
    Integrable (fun x => (direction u x)^2 * profile x) ∧
    (∫ x,(direction u x)^2 * profile x)=‖u‖^2 := by
  have fac : ((d+2).factorial:ℝ)=(level d)^2*d.factorial := by
    rw [(gamma_level d).2.2]
    simp [Nat.factorial_succ]
    ring
  have h (r : ℝ) (_ : 0<r) (x : Fin d → ℝ) : (direction u (r • x))^2=r^2*(direction u x)^2 := by
    simp only [direction,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,mul_pow]
  rw [← cube_direction u]
  exact profile_moment (fun x => (direction u x)^2) 2 (by unfold direction; fun_prop)
    (fun _ => sq_nonneg _) h fac

end IsotropicRadius.Cubical
