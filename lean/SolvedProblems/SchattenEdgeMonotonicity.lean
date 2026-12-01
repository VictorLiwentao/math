module

public import SolvedProblems.SchattenEdgeWeights

@[expose] public section
noncomputable section
namespace SchattenEdge
open Real Filter Topology

/-- The logarithmic partition value is decreasing in inverse temperature,
also for an infinite edge configuration with a finite exponential trace. -/
theorem value_antitone {ι : Type*} [Nonempty ι] (A : ι→ℝ) {s t : ℝ} (hs : 0<s) (st : s≤t)
    (finite : Summable (fun i=>Real.exp (s*A i/2))) : value A t≤value A s := by
  let Z:=∑' i,Real.exp (s*A i/2)
  let v:=value A s
  have ht:=hs.trans_le st
  have leZ (i:ι) : Real.exp (s*A i/2)≤Z:=finite.le_tsum i (fun j _=>(Real.exp_pos _).le)
  have zp : 0<Z:=(Real.exp_pos _).trans_le (leZ (Classical.choice (inferInstance : Nonempty ι)))
  have ident : s*v/2=Real.log Z:=by dsimp [v,value,Z];field_simp
  have cap (i:ι) : A i≤v:=by
    have z:=Real.log_le_log (Real.exp_pos _) (leZ i)
    rw [Real.log_exp,←ident] at z
    by_contra h; have m:=mul_pos hs (sub_pos.mpr (lt_of_not_ge h)); nlinarith
  let C:=Real.exp ((t-s)*v/2)
  have cp : 0<C:=Real.exp_pos _
  have upper (i:ι) : Real.exp (t*A i/2)≤C*Real.exp (s*A i/2):=by
    dsimp [C];rw [←Real.exp_add];apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr st) (sub_nonneg.mpr (cap i))]
  have major:=finite.mul_left C
  have small:=Summable.of_nonneg_of_le (fun i=>(Real.exp_pos (t*A i/2)).le) upper major
  have bound:=small.tsum_le_tsum upper major
  rw [tsum_mul_left] at bound
  have pos : 0<∑' i,Real.exp (t*A i/2):=(Real.exp_pos _).trans_le
    (small.le_tsum (Classical.choice (inferInstance : Nonempty ι)) (fun j _=>(Real.exp_pos _).le))
  have lb:=Real.log_le_log pos bound
  change Real.log (∑' i,Real.exp (t*A i/2))≤Real.log (C*Z) at lb
  rw [Real.log_mul cp.ne' zp.ne',show Real.log C=(t-s)*v/2 by exact Real.log_exp _,←ident] at lb
  change (2/t)*Real.log (∑' i,Real.exp (t*A i/2))≤v
  rw [div_mul_eq_mul_div,div_le_iff₀ ht]
  linarith

end SchattenEdge
