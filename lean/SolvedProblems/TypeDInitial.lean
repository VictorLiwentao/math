module

public import SolvedProblems.TypeDStep
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace TypeDEulerian
open Polynomial
noncomputable section

theorem rank_two_eval (q t : ℝ) : (rows q 0).sum.eval t=(1+t)*(1+q*t) := by
  simp [rows]; ring

theorem rank_three_eval (q t : ℝ) : (rows q 1).sum.eval t =
    1+(q^2+6*q+4)*t+(4*q^2+6*q+1)*t^2+q^2*t^3 := by
  norm_num [rows,next,List.ofFn_succ,List.ofFn_zero,weight,cut,splice]; ring

theorem rank_two_three {q : ℝ} (hq : 0<q) (hn : q≠1) :
    ∃ r : SimpleRoots (rows q 0).sum 2, ∃ s : SimpleRoots (rows q 1).sum 3, strictlyAlternates r s := by
  let u : Fin 2→ℝ := if q<1 then ![-1,-1/q] else ![-1/q,-1]
  have facts : StrictAnti u ∧ (∀ i,u i<0) ∧ (∀ i,(rows q 0).sum.eval (u i)=0) ∧
      ∀ i, 0<(-1:ℝ)^(i.val+1)*(rows q 1).sum.eval (u i) := by
    have p : 0<q^2 := by positivity
    have rank3a : (rows q 1).sum.eval (-1)=2*(q-1)*(q+1) := by rw [rank_three_eval]; ring
    have rank3b : (rows q 1).sum.eval (-1/q)=-(q-1)*(q+1)^2/q^2 := by
      rw [rank_three_eval]; field_simp; ring
    have rank2a : (rows q 0).sum.eval (-1)=0 := by rw [rank_two_eval]; ring
    have rank2b : (rows q 0).sum.eval (-1/q)=0 := by rw [rank_two_eval]; field_simp; ring
    have nz : -1/q<0 := div_neg_of_neg_of_pos (by norm_num) hq
    by_cases lt : q<1
    · have ab : -1/q < -1 := (div_lt_iff₀ hq).mpr (by linarith)
      have ga : (rows q 1).sum.eval (-1)<0 := by rw [rank3a]; exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
      have gb : 0<(rows q 1).sum.eval (-1/q) := by rw [rank3b]; exact div_pos (mul_pos (by linarith) (by positivity)) p
      refine ⟨Fin.strictAnti_iff_succ_lt.mpr ?_,?_,?_,?_⟩
      · intro i; fin_cases i; simpa [u,lt] using ab
      · intro i; fin_cases i <;> simp [u,lt,nz]
      · intro i; fin_cases i <;> simp [u,lt,rank2a,rank2b]
      · intro i; fin_cases i <;> first | simpa [u,lt] using ga | simpa [u,lt] using gb
    · have gt : 1<q := lt_of_le_of_ne (not_lt.mp lt) hn.symm
      have ab : -1 < -1/q := (lt_div_iff₀ hq).mpr (by linarith)
      have ga : 0<(rows q 1).sum.eval (-1) := by rw [rank3a]; exact mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
      have gb : (rows q 1).sum.eval (-1/q)<0 := by rw [rank3b]; exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by positivity)) p
      refine ⟨Fin.strictAnti_iff_succ_lt.mpr ?_,?_,?_,?_⟩
      · intro i; fin_cases i; simpa [u,lt] using ab
      · intro i; fin_cases i <;> simp [u,lt,nz]
      · intro i; fin_cases i <;> simp [u,lt,rank2a,rank2b]
      · intro i; fin_cases i <;> first | simpa [u,lt] using ga | simpa [u,lt] using gb
  obtain ⟨r,hr⟩ := simple_of_roots (total_degree hq 0) (eval_total_lead hq 0) u facts.1 facts.2.1 facts.2.2.1
  refine ⟨r,between r (total_degree hq 1) (eval_total_lead hq 1) (eval_total_zero hq 1) ?_⟩
  simpa only [hr] using facts.2.2.2

/-- At q=1 the repeated rank-two zero is the middle rank-three zero. -/
theorem exceptional : (rows 1 0).sum=(X+1)^2 ∧ ∃ s : SimpleRoots (rows 1 1).sum 3,
    s.root 1=(-1) := by
  constructor
  · simp [rows]; ring
  · let z : Fin 3→ℝ := ![-5+Real.sqrt 24,-1,-5-Real.sqrt 24]
    have e := Real.sq_sqrt (by norm_num : (0:ℝ)≤24)
    have h := Real.sqrt_nonneg (24:ℝ)
    have b : 4<Real.sqrt 24 := by nlinarith
    have c : Real.sqrt 24<5 := by nlinarith
    have hz : StrictAnti z := by
      apply Fin.strictAnti_iff_succ_lt.mpr
      intro i; fin_cases i <;> norm_num [z] <;> linarith
    have ng (i : Fin 3) : z i<0 := by fin_cases i <;> norm_num [z] <;> linarith
    have zeros (i : Fin 3) : (rows 1 1).sum.eval (z i)=0 := by
      rw [rank_three_eval]
      fin_cases i <;> norm_num [z] <;> ring_nf <;> nlinarith [congrArg (fun v : ℝ => v*Real.sqrt 24) e]
    have qpos : (0:ℝ)<1 := zero_lt_one
    obtain ⟨s,hs⟩ := simple_of_roots (total_degree qpos 1) (eval_total_lead qpos 1) z hz ng zeros
    exact ⟨s,by simp [hs,z]⟩

end
end TypeDEulerian
