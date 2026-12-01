module
public import SolvedProblems.BallBorellSets
public import SolvedProblems.BallGaugeBody
@[expose] public section
noncomputable section
namespace SharpBallBody
open Real MeasureTheory Set Metric

/-- A probability counterexample coupled to the actual setwise κ-concavity inequality.
The parameter b=−1/κ is zero in the limiting convex-measure class. -/
def ballBodyWitness {k : ℕ} (b β p : ℝ) (f : Coordinates k→ℝ) : Prop :=
  densityWitness β p f ∧ borelConcave b (lawOf f) ∧ ¬Convex ℝ {z | gauge p f z≤1}

/-- The bounded rectangular construction in dimension k+2. At β=k+2 its
probability law satisfies the minimum form of the convex-measure inequality. -/
theorem compact_ball_body_counterexample (k : ℕ) {β p : ℝ} (hb : (k+2:ℝ)≤β) (hp : β-1<p) :
    ∃ L : ℝ,1≤L ∧ ballBodyWitness (β-(k+2)) β p (normalized (@boxDensity k β L)) ∧
      IsCompact (Function.support (normalized (@boxDensity k β L))) := by
  have b : 2≤β := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  have bp : 0<β := by linarith
  obtain ⟨L,l,density⟩ := compact_density_witness k b hp
  let f := @boxDensity k β L
  have mass := box_mass k β l
  let c := (∫ y,f y)⁻¹
  have cp : 0<c := inv_pos.mpr mass.2
  let w (x : Coordinates k) := c*(rawPotential x)^(-β)
  have wp (x) : 0<w x := mul_pos cp (rpow_pos_of_pos (raw_pos x) _)
  have cw : Continuous w := continuous_const.mul ((raw_cont k).rpow_const (fun x => Or.inl (raw_pos x).ne'))
  have hw : ConvexOn ℝ univ (fun x => (w x)^(-(1/β))) := by
    apply (ConvexOn.smul (rpow_nonneg cp.le (-(1/β))) (raw_convex k)).congr
    intro x _
    simp only [w,Pi.smul_apply,smul_eq_mul,mul_rpow cp.le (rpow_nonneg (raw_pos x).le _),
      ←rpow_mul (raw_pos x).le,show (-β)*(-(1/β))=1 by field_simp,rpow_one]
  have eq : normalized f=(box k L).indicator w := by
    funext x
    by_cases hx : x∈box k L <;> simp [w,c,f,normalized,boxDensity,rawPotential,hx]
  have setwise := convex_power_law hb cw wp hw (box_closed k L) (box_convex k L)
  rw [←eq] at setwise
  have prob : IsProbabilityMeasure (lawOf (normalized f)) := density.2.2.1
  letI := prob
  have sup := (normalized_support mass.2).trans (box_support k β L)
  exact ⟨L,l,⟨density,borel_of_compact (sub_nonneg.mpr hb) setwise,ball_body_nonconvex (by linarith) density⟩,sup ▸ box_compact k l⟩

/-- The continuous exponential-barrier construction in dimension k+2.
Its probability density is everywhere positive and all positive ray moments are finite. -/
theorem positive_ball_body_counterexample (k : ℕ) {β p : ℝ} (hb : (k+2:ℝ)≤β) (hp : β-1<p) :
    ∃ (L : ℝ) (m : ℕ),1≤L ∧ ballBodyWitness (β-(k+2)) β p (normalized (@softDensity k β L m)) ∧
      Continuous (normalized (@softDensity k β L m)) ∧ ∀ x,0<normalized (@softDensity k β L m) x := by
  have b : 2≤β := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  have bp : 0<β := by linarith
  obtain ⟨L,m,l,density,cw,wp⟩ := positive_density_witness k b hp
  let f := @softDensity k β L m
  have hw := normalized_power (soft_mass k bp l m).2 (fun x : Coordinates k => (soft_density_pos β L m x).le) (soft_power k bp L m)
  have setwise := convex_power_law hb cw wp hw isClosed_univ convex_univ
  simp only [indicator_univ] at setwise
  have prob : IsProbabilityMeasure (lawOf (normalized f)) := density.2.2.1
  letI := prob
  exact ⟨L,m,l,⟨density,borel_of_compact (sub_nonneg.mpr hb) setwise,ball_body_nonconvex (by linarith) density⟩,cw,wp⟩

/-- Bobkov's volume exponent p=n fails in every dimension n≥2 for each κ<−1. -/
theorem volume_exponent_counterexample (k : ℕ) {κ : ℝ} (hk : κ < -1) :
    ∃ f : Coordinates k→ℝ,ballBodyWitness (-(1/κ)) ((k+2:ℝ)-1/κ) (k+2) f ∧
      Continuous f ∧ ∀ x,0<f x := by
  have hn : κ<0 := by linarith
  have small : -(1/κ)<1 := by
    have h := (div_lt_one (by linarith : 0 < -κ)).mpr (by linarith : 1 < -κ)
    simpa using h
  have hnon := (one_div_neg.mpr hn).le
  obtain ⟨L,m,_,w,c,p⟩ := positive_ball_body_counterexample k
    (β:=(k+2:ℝ)-1/κ) (p:=(k+2:ℝ)) (by linarith) (by linarith)
  exact ⟨_,by convert w using 1 <;> ring,c,p⟩

end SharpBallBody
