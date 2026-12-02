module
public import SolvedProblems.RieszAnnulusShell
public import SolvedProblems.RieszAnnulusConvex
@[expose] public section
noncomputable section
namespace RieszAnnulus
open Set Real MeasureTheory

theorem strictConvexOn_sum_exp {I : Set ℝ} (cv : Convex ℝ I)
    (c k : ℕ→ℝ) (f : ℝ→ℝ) (cp:∀ j,0<c j) (kn:∃ j,k j≠0)
    (series:∀ u∈I,HasSum (fun j=>c j*exp (k j*u)) (f u)) :
    StrictConvexOn ℝ I f := by
  refine ⟨cv,?_⟩
  intro x hx y hy hxy a b ha hb hab
  let m := a • x+b • y
  have hm : m∈I := cv hx hy ha.le hb.le hab
  let term := fun j u=>c j*exp (k j*u)
  have hs : HasSum (fun j=>a*term j x+b*term j y) (a*f x+b*f y) :=
    ((series x hx).mul_left a).add ((series y hy).mul_left b)
  have leq (j) : term j m≤a*term j x+b*term j y := by
    have h := (convexOn_exp_slope cv (k j)).2 hx hy ha.le hb.le hab
    dsimp only [term,m]
    calc
      _ ≤ c j * (a * exp (k j*x)+b*exp (k j*y)) := mul_le_mul_of_nonneg_left h (cp j).le
      _ = _ := by ring
  obtain ⟨j,hj⟩:=kn
  have ltq : term j m<a*term j x+b*term j y := by
    have h := (strictConvexOn_exp_slope cv hj).2 hx hy hxy ha hb hab
    dsimp only [term,m]
    calc
      _ < c j * (a * exp (k j*x)+b*exp (k j*y)) := mul_lt_mul_of_pos_left h (cp j)
      _ = _ := by ring
  have lt := (series m hm).summable.tsum_lt_tsum leq ltq hs.summable
  rwa [(series m hm).tsum_eq,hs.tsum_eq] at lt

/-- The normalized reciprocal-square pressure at logarithmic radius u. Here h is
the log radius of the source shell and c is the external radial scaling exponent. -/
def logShell (c h u : ℝ) := exp (c*u)*shellAverage (exp u) (exp h)

theorem interior_series (c h u : ℝ) (hu:h<u) :
    HasSum (fun j : ℕ=> (exp ((2*j)*h)/(2*(j:ℝ)+1))*exp ((c-2-2*j)*u)) (logShell c h u) := by
  have hs := (hasSum_shellAverage (exp_pos h) (exp_lt_exp.mpr hu)).mul_left (exp (c*u))
  refine hs.congr_fun (fun j=>?_ )
  rw [← exp_sub,← exp_nat_mul,← exp_nat_mul]
  push_cast
  field_simp
  repeat rw [←exp_add]
  congr 1
  ring

theorem exterior_series (c h u : ℝ) (hu:u<h) :
    HasSum (fun j : ℕ=> (exp ((-2-2*j)*h)/(2*(j:ℝ)+1))*exp ((c+2*j)*u)) (logShell c h u) := by
  have hs := (hasSum_shellAverage (exp_pos u) (exp_lt_exp.mpr hu)).mul_left (exp (c*u))
  unfold logShell
  rw [shellAverage_symm (exp u)]
  refine hs.congr_fun (fun j=>?_ )
  rw [← exp_sub,← exp_nat_mul,← exp_nat_mul]
  push_cast
  field_simp
  repeat rw [←exp_add]
  congr 1
  ring

theorem strictConvexOn_logShell {a b : ℝ} (c h : ℝ) (gap:h≤a ∨ b≤h) :
    StrictConvexOn ℝ (Ioo a b) (logShell c h) := by
  rcases gap with ha|hb
  · apply strictConvexOn_sum_exp (convex_Ioo a b) (fun j=>(exp ((2*j)*h)/(2*(j:ℝ)+1)))
      (fun j=>c-2-2*j) _ (fun j=>by positivity) _ (fun u hu=>interior_series c h u (ha.trans_lt hu.1))
    by_cases k:c-2=0
    · exact ⟨1,by norm_num;linarith⟩
    · exact ⟨0,by simpa using k⟩
  · apply strictConvexOn_sum_exp (convex_Ioo a b) (fun j=>exp ((-2-2*j)*h)/(2*(j:ℝ)+1))
      (fun j=>c+2*j) _ (fun j=>by positivity) _ (fun u hu=>exterior_series c h u (hu.2.trans_le hb))
    by_cases k:c=0
    · exact ⟨1,by simp [k]⟩
    · exact ⟨0,by simpa using k⟩

end RieszAnnulus
