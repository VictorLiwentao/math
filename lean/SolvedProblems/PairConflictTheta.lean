module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace PairConflictDiversity
open Set Finset
open scoped InnerProductSpace
abbrev E (k : ℕ) := EuclideanSpace ℝ (Fin k)

structure Witness {I : Type*} (R : I → I → Prop) where
  dim : ℕ
  handle : E dim
  vec : I → E dim
  norm_handle : ‖handle‖=1
  touch : ∀ i, ⟪handle,vec i⟫_ℝ = ‖vec i‖^2
  ortho : ∀ i j, R i j → ⟪vec i,vec j⟫_ℝ=0
variable {I J : Type*} [Fintype I] [Fintype J]
def score {R : I → I → Prop} (W : Witness R) (w : I → ℝ) := ∑ i,w i*‖W.vec i‖^2
def values (R : I → I → Prop) (w : I → ℝ) : Set ℝ := {a | ∃ W : Witness R, score W w=a}
def theta (R : I → I → Prop) (w : I → ℝ) := sSup (values R w)

def noVertices (R : I → I → Prop) : Witness R where
  dim := 1
  handle := EuclideanSpace.single (0 : Fin 1) 1
  vec := fun _ => 0
  norm_handle := by simp [EuclideanSpace.single]
  touch := by simp
  ortho := by simp

theorem score_zero (R : I → I → Prop) (w : I → ℝ) : (0:ℝ) ∈ values R w :=
  ⟨noVertices R,by unfold score; change ∑ i,w i*‖(0:E 1)‖^2=0; simp⟩

theorem vec_bound {R : I → I → Prop} (W : Witness R) (i : I) : ‖W.vec i‖^2≤1 := by
  have b := real_inner_le_norm W.handle (W.vec i)
  rw [W.touch,W.norm_handle,one_mul] at b
  nlinarith [sq_nonneg (1-‖W.vec i‖)]

theorem score_bound {R : I → I → Prop} (W : Witness R) (w : I → ℝ) : score W w ≤ ∑ i,|w i| := by
  apply sum_le_sum
  intro i _
  have b := mul_le_mul (le_abs_self (w i)) (vec_bound W i) (sq_nonneg _) (abs_nonneg _)
  simpa using b

theorem values_bounded (R : I → I → Prop) (w : I → ℝ) : BddAbove (values R w) :=
  ⟨_, fun _ ⟨W,eq⟩ => eq ▸ score_bound W w⟩

theorem le_theta {R : I → I → Prop} (W : Witness R) (w : I → ℝ) : score W w ≤ theta R w :=
  le_csSup (values_bounded R w) ⟨W,rfl⟩
theorem theta_le {R : I → I → Prop} {w : I → ℝ} {a : ℝ} (h : ∀ W : Witness R, score W w≤a) :
    theta R w≤a := csSup_le ⟨0,score_zero R w⟩ (fun _ ⟨W,eq⟩ => eq ▸ h W)
theorem theta_nonneg (R : I → I → Prop) (w : I → ℝ) : 0≤theta R w :=
  le_csSup (values_bounded R w) (score_zero R w)
theorem theta_bound (R : I → I → Prop) (w : I → ℝ) : theta R w ≤ ∑ i,|w i| := theta_le (fun W => score_bound W w)

theorem theta_mono {R S : I → I → Prop} {w v : I → ℝ} (del : ∀ i j, S i j → R i j) (inc : ∀ i,w i≤v i) :
    theta R w≤theta S v := by
  apply theta_le
  intro W
  let V : Witness S := {W with ortho := fun i j h => W.ortho i j (del i j h)}
  exact (show score W w≤score V v from sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (inc i) (sq_nonneg _)).trans (le_theta V v)

theorem theta_lipschitz (R : I → I → Prop) (w v : I → ℝ) :
    |theta R w-theta R v| ≤ ∑ i,|w i-v i| := by
  have one (a b : I → ℝ) : theta R a ≤ theta R b + ∑ i,|a i-b i| := by
    apply theta_le
    intro W
    have h (i : I) : a i * ‖W.vec i‖^2 ≤ b i * ‖W.vec i‖^2+|a i-b i| := by
      have l := mul_le_mul (le_abs_self (a i-b i)) (vec_bound W i) (sq_nonneg _) (abs_nonneg _)
      nlinarith
    calc score W a ≤ ∑ i,(b i*‖W.vec i‖^2+|a i-b i|) := sum_le_sum (fun i _ => h i)
         _ = score W b + ∑ i,|a i-b i| := sum_add_distrib
         _ ≤ _ := add_le_add (le_theta W b) le_rfl
  exact abs_le.mpr ⟨by simpa only [abs_sub_comm (v _) (w _)] using (show -(∑ i,|v i-w i|) ≤ theta R w-theta R v by linarith [one v w]),
    by linarith [one w v]⟩

theorem empty_theta {R : I → I → Prop} (h : ∀ i j, ¬R i j) {w : I → ℝ} (nw : ∀ i,0≤w i) :
    theta R w=∑ i,w i := by
  let u : E 1 := EuclideanSpace.single 0 1
  have hu : ‖u‖=1 := by simp [u,EuclideanSpace.single]
  let V : Witness R := ⟨1,u,fun _ => u,hu,fun _ => real_inner_self_eq_norm_sq _,fun i j hi => (h i j hi).elim⟩
  apply le_antisymm
  · simpa only [abs_of_nonneg (nw _)] using theta_bound R w
  · simpa [score,V,hu] using le_theta V w

end PairConflictDiversity
