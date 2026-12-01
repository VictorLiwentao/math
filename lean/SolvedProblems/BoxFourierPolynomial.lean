module
public import SolvedProblems.BoxFourierKernel
public import SolvedProblems.BoxSobolevEnergy
@[expose] public section
noncomputable section
namespace BoxFourier
open MeasureTheory Real Complex Finset
def multiplier {d j : ℕ} (i : Fin j→Fin d) (ξ : V d) : ℂ :=
  ∏ k, ((2*Real.pi*ξ (i k):ℝ):ℂ)*Complex.I
theorem sum_multiplier {d j : ℕ} (ξ : V d) :
    ∑ i : Fin j→Fin d, ‖multiplier i ξ‖^2 = (4*Real.pi^2*‖ξ‖^2)^j := by
  have h (i : Fin j→Fin d) : ‖multiplier i ξ‖^2=∏ k, (2*Real.pi*ξ (i k))^2 := by
    simp [multiplier,norm_prod,norm_mul,←Finset.prod_pow,Complex.norm_real,Real.norm_eq_abs,mul_pow]
  simp_rw [h]
  rw [←Fintype.sum_pow (fun k : Fin d => (2*Real.pi*ξ k)^2),PiLp.norm_sq_eq_of_L2]
  congr 1
  rw [Finset.mul_sum];apply Finset.sum_congr rfl
  intro k hk
  rw [Real.norm_eq_abs,sq_abs];ring
theorem sum_weighted_multiplier {d : ℕ} (ξ : V d) (z : ℂ) :
    ∑ j∈range 4, ((3:ℕ).choose j:ℝ)*∑ i : Fin j→Fin d, ‖multiplier i ξ*z‖^2 =
    (base ξ)^3*‖z‖^2 := by
  simp_rw [norm_mul,mul_pow,←sum_mul,sum_multiplier]
  simp [sum_range_succ,Nat.choose,base];ring

def fieldEnergy (D : (j:ℕ)→(Fin j→Fin 5)→V 5→ℝ) : ℝ :=
  ∑ j∈range 4, ((3:ℕ).choose j:ℝ)*∑ i : Fin j→Fin 5, ∫ x, ‖D j i x‖^2

theorem weighted_energy {d : ℕ} (f : V d→ℂ)
    (h : ∀ j≤3, ∀ i : Fin j→Fin d, Integrable (fun ξ => ‖multiplier i ξ*f ξ‖^2)) :
    Integrable (fun ξ => (base ξ)^3*‖f ξ‖^2) ∧
    (∫ ξ, (base ξ)^3*‖f ξ‖^2) =
      ∑ j∈range 4, ((3:ℕ).choose j:ℝ)*∑ i : Fin j→Fin d, ∫ ξ, ‖multiplier i ξ*f ξ‖^2 := by
  have inner (j : ℕ) (hj : j∈range 4) := integrable_finset_sum univ (fun (i:Fin j→Fin d) _ => h j (by simp at hj;omega) i)
  have hij (j : ℕ) (hj : j∈range 4) := (inner j hj).const_mul ((3:ℕ).choose j:ℝ)
  simp_rw [←sum_weighted_multiplier]
  refine ⟨integrable_finset_sum _ (fun j hj => hij j hj),?_⟩
  rw [integral_finset_sum _ (fun j hj => hij j hj)]
  apply sum_congr rfl;intro j hj
  rw [integral_const_mul,integral_finset_sum _ (fun i _ => h j (by simp at hj;omega) i)]
end BoxFourier
