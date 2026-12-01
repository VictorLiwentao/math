module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace GraphBallShattering
open Set Finset Filter Metric
open scoped Topology ContDiff
abbrev Base := EuclideanSpace ℝ (Fin 4)
abbrev Out (n : ℕ) := EuclideanSpace ℝ (Fin n)

def SmallCK {n} (f : Base → Out n) (k : ℕ) (η : ℝ) :=
  ∃ b : Fin (k+1) → ℝ, (∀ (j : Fin (k+1)) x, ‖iteratedFDeriv ℝ (j:ℕ) f x‖ ≤ b j) ∧ ∑ j,b j < η

theorem derivative_bound {n : ℕ} {f : Base → Out n} (sm : ContDiff ℝ ∞ f)
    (co : HasCompactSupport f) (k : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ j : Fin (k+1), ∀ x, ‖iteratedFDeriv ℝ (j:ℕ) f x‖ ≤ C := by
  have one (j : Fin (k+1)) : ∃ c : ℝ, ∀ x, ‖iteratedFDeriv ℝ (j:ℕ) f x‖ ≤ c := by
    apply Continuous.bounded_above_of_compact_support
    · exact sm.continuous_iteratedFDeriv (by simp)
    · exact co.iteratedFDeriv _
  choose c h using one
  refine ⟨1 + ∑ j, |c j|,by positivity,fun j x => ?_⟩
  have hi := single_le_sum (s:=univ) (fun i _ => abs_nonneg (c i)) (mem_univ j)
  linarith [h j x,le_abs_self (c j)]

theorem small_combination {n k : ℕ} {g f : Base → Out n} (gs : ContDiff ℝ ∞ g) (fs : ContDiff ℝ ∞ f)
    {A B s e η : ℝ} (sg : 0≤s) (se : 0≤e)
    (gb : ∀ j : Fin (k+1), ∀ x, ‖iteratedFDeriv ℝ (j:ℕ) g x‖ ≤ A)
    (fb : ∀ j : Fin (k+1), ∀ x, ‖iteratedFDeriv ℝ (j:ℕ) f x‖ ≤ B)
    (bound : ((k:ℝ)+1)*(s*A+e*B)<η) : SmallCK (fun x => s • g x + e • f x) k η := by
  refine ⟨fun _ => s*A+e*B,fun j x => ?_,by simpa [mul_add] using bound⟩
  have cg : ContDiff ℝ (j:ℕ) g := gs.of_le (by simp)
  have cf : ContDiff ℝ (j:ℕ) f := fs.of_le (by simp)
  have sgc : ContDiffAt ℝ (j:ℕ) (fun y => s • g y) x := (cg.const_smul s).contDiffAt
  have sec : ContDiffAt ℝ (j:ℕ) (fun y => e • f y) x := (cf.const_smul e).contDiffAt
  rw [fun_iteratedFDeriv_add_apply sgc sec,
    iteratedFDeriv_const_smul_apply' cg.contDiffAt,iteratedFDeriv_const_smul_apply' cf.contDiffAt]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg sg,abs_of_nonneg se]
  exact add_le_add (mul_le_mul_of_nonneg_left (gb j x) sg) (mul_le_mul_of_nonneg_left (fb j x) se)

theorem finite_gap {I : Type*} [Fintype I] (c : I → Base) (inj : Function.Injective c) :
    ∃ δ : ℝ, 0<δ ∧ ∀ i j, i≠j → 4*δ<dist (c i) (c j) := by
  classical
  let a (u : I×I) : ℝ := if u.1=u.2 then 1 else dist (c u.1) (c u.2)
  let values : Finset ℝ := insert 1 (Finset.univ.image a)
  have ne : values.Nonempty := ⟨1,mem_insert_self ..⟩
  let D := values.min' ne
  have dp : 0<D := by
    have mem : D∈values := min'_mem _ _
    rcases mem_insert.mp mem with h|h
    · rw [h]; norm_num
    · obtain ⟨u,_,hu⟩ := mem_image.mp h
      rw [←hu]; unfold a; split
      · norm_num
      · exact dist_pos.mpr (inj.ne ‹_›)
  refine ⟨D/5,by positivity,fun i j h => ?_⟩
  have hi : D≤a (i,j) := min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ _)))
  simp [a,h] at hi
  linarith

/-- One smooth compactly supported map has arbitrary specified constant
values on neighborhoods of a finite collection of distinct points. -/
theorem plateaus {I : Type*} [Fintype I] {n : ℕ} (c : I → Base) (inj : Function.Injective c) (v : I → Out n) :
    ∃ F : Base → Out n, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ ∀ i, F =ᶠ[𝓝 (c i)] fun _ => v i := by
  classical
  obtain ⟨δ,pos,sep⟩ := finite_gap c inj
  let b (i : I) : ContDiffBump (c i) := ⟨δ,2*δ,pos,by linarith⟩
  let term (i : I) (x : Base) := b i x • v i
  refine ⟨fun x => ∑ i,term i x,ContDiff.sum (fun i _ => (b i).contDiff.smul contDiff_const),?_,?_⟩
  · have co (s : Finset I) : HasCompactSupport (fun x => ∑ i ∈ s,term i x) := by
      induction s using Finset.induction_on with
      | empty => simp [HasCompactSupport]
      | @insert i s hi ih =>
        simp only [sum_insert hi]
        exact ((b i).hasCompactSupport.smul_right (f':=fun _ => v i)).add ih
    exact co Finset.univ
  · intro i
    filter_upwards [Metric.ball_mem_nhds (c i) pos] with x hx
    have others (j : I) (_ : j∈(Finset.univ : Finset I)) (ne : j≠i) : term j x=0 := by
      have far := sep i j ne.symm
      have tri := dist_triangle (c i) x (c j)
      have close := Metric.mem_ball.mp hx
      rw [dist_comm (c i) x] at tri
      have hz := (b j).zero_of_le_dist (x:=x) (by change 2*δ ≤ dist x (c j); linarith)
      simp [term,hz]
    rw [sum_eq_single i others (by simp)]
    simp [term,(b i).one_of_mem_closedBall (Metric.ball_subset_closedBall hx)]

end GraphBallShattering
