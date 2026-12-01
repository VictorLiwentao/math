module
public import SolvedProblems.BallProbabilityNormalization
public import SolvedProblems.BallExponentialRays
@[expose] public section
noncomputable section
namespace SharpBallBody
open Real MeasureTheory Set Filter Metric
/-- Pointwise Borell density criterion on the full-dimensional positive set, together
with the associated Lebesgue probability law and the actual Ball ray integrals. -/
def densityWitness {k : ℕ} (β p : ℝ) (f : Coordinates k→ℝ) : Prop :=
  Measurable f ∧ (∀ x,0≤f x) ∧ IsProbabilityMeasure (lawOf f) ∧ (lawOf f).map Neg.neg=lawOf f ∧
  (∀ x,f (-x)=f x) ∧ closedBall 0 1⊆Function.support f ∧
  ConvexOn ℝ (Function.support f) (fun x => (f x)^(-(1/β))) ∧ finitePositiveRays f ∧
  ∃ x y,gauge p f x+gauge p f y<gauge p f (x+y)

theorem compact_density_witness (k : ℕ) {β p : ℝ} (b : 2≤β) (hp : β-1<p) :
    ∃ L : ℝ,1≤L ∧ densityWitness β p (normalized (@boxDensity k β L)) := by
  obtain ⟨R,r,bad⟩ := compact_violation k b hp
  let L := 2*R
  have l : 1≤L := by dsimp [L];linarith
  let f := @boxDensity k β L
  have mass := box_mass k β l
  have nn := box_nonnegative (k:=k) β L
  have meas : Measurable (normalized f) := measurable_const.mul (box_measure k β L)
  have ev (x) : normalized f (-x)=normalized f x := by simp [f,normalized,box_even]
  have sup : Function.support (normalized f)=box k L := (normalized_support mass.2).trans (box_support ..)
  refine ⟨L,l,meas,(fun x => mul_nonneg (inv_nonneg.mpr mass.2.le) (nn x)),normalized_probability mass.1 mass.2 nn,
    law_even _ meas ev,ev,sup ▸ box_inside l,sup ▸ normalized_power mass.2 nn (box_power k (by linarith : 0<β) L),
    normalized_rays (box_all_rays k β (zero_lt_one.trans_le l)) mass.2,axis k,lateral k R,?_⟩
  exact normalized_violation mass.2 (by linarith) nn bad

theorem positive_density_witness (k : ℕ) {β p : ℝ} (b : 2≤β) (hp : β-1<p) :
    ∃ (L : ℝ) (m : ℕ),1≤L ∧ densityWitness β p (normalized (@softDensity k β L m)) ∧
      Continuous (normalized (@softDensity k β L m)) ∧ ∀ x,0<normalized (@softDensity k β L m) x := by
  obtain ⟨R,r,m,bad⟩ := soft_violation k b hp
  let L := 2*R
  have l : 1≤L := by dsimp [L];linarith
  have bp : 0<β := by linarith
  let f := @softDensity k β L m
  have mass := soft_mass k bp l m
  have nn (x : Coordinates k) := (soft_density_pos β L m x).le
  have cont : Continuous (normalized f) := continuous_const.mul (soft_density_cont β L m)
  have ev (x) : normalized f (-x)=normalized f x := by simp [f,normalized,soft_even]
  have pos (x) : 0<normalized f x := mul_pos (inv_pos.mpr mass.2) (soft_density_pos ..)
  have sup : Function.support (normalized f)=univ := Set.eq_univ_of_forall (fun x => (pos x).ne')
  refine ⟨L,m,l,⟨cont.measurable,(fun x => (pos x).le),normalized_probability mass.1 mass.2 nn,
    law_even _ cont.measurable ev,ev,sup ▸ subset_univ _,sup ▸ normalized_power mass.2 nn (soft_power k bp L m),
    normalized_rays (soft_all_rays k bp l m) mass.2,axis k,lateral k R,?_⟩,cont,pos⟩
  exact normalized_violation mass.2 (by linarith) nn bad
end SharpBallBody
