module
public import SolvedProblems.OjaSixArmKernel

@[expose] public section
noncomputable section
namespace OjaSixArm

/-- The radii at the first hub may have three different pendant offsets. -/
theorem three_distinct_at_hub (A B C : ℝ) :
    mixed A B C (A+B) (A+C) (B+C)=0 := by
  unfold mixed polar
  rw [show 5*(A*B*C)^2-(((A^2+B^2-(A+B)^2)/2)*C)^2-(((A^2+C^2-(A+C)^2)/2)*B)^2-
      (((B^2+C^2-(B+C)^2)/2)*A)^2+
      2*((A^2+B^2-(A+B)^2)/2)*((A^2+C^2-(A+C)^2)/2)*((B^2+C^2-(B+C)^2)/2)=0 by ring]
  simp

private theorem hub_sign {A B C : ℝ} (a : 0≤A) (b : 0≤B) (c : 0≤C)
    {d e f : ℝ} (h : ∃ i j : ℝ, i^2=1 ∧ j^2=1 ∧ polar A B d=i*A*B ∧
        polar A C e=j*A*C ∧ polar B C f=i*j*B*C) :
    mixed A B C d e f=2*A*B*C := by
  obtain ⟨i,j,hi,hj,hp,hq,hr⟩ := h
  unfold mixed
  rw [hp,hq,hr]
  rw [show 5*(A*B*C)^2-(i*A*B*C)^2-(j*A*C*B)^2-(i*j*B*C*A)^2+
      2*(i*A*B)*(j*A*C)*(i*j*B*C) = (2*A*B*C)^2 by
        calc
          _ = (2*A*B*C)^2+(A*B*C)^2*(i^2-1)*(j^2-1) := by ring
          _ = _ := by rw [hi,hj]; ring]
  exact Real.sqrt_sq (by positivity)

theorem same_arm_at_hub {A B C : ℝ} (a : 0≤A) (b : 0≤B) (c : 0≤C) :
    mixed A B C |A-B| |A-C| |B-C|=2*A*B*C := by
  apply hub_sign a b c
  refine ⟨1,1,by norm_num,by norm_num,?_,?_,?_⟩ <;> simp [polar,sq_abs] <;> ring

theorem two_arms_at_hub {A B C : ℝ} (a : 0≤A) (b : 0≤B) (c : 0≤C) :
    mixed A B C |A-B| (A+C) (B+C)=2*A*B*C := by
  apply hub_sign a b c
  refine ⟨1,-1,by norm_num,by norm_num,?_,?_,?_⟩ <;> simp [polar,sq_abs] <;> ring

/-- Three pairwise different arms outside the moving branch make at least a
square-root contribution, uniformly in all three observation locations. -/
theorem distinct_arm_growth {A B C s : ℝ} (a : 1≤A) (b : 1≤B) (c : 1≤C) (hs : 0≤s) :
    Real.sqrt (48*s)≤mixed (A+s) (B+s) (C+s) (A+B) (A+C) (B+C) := by
  apply Real.sqrt_le_sqrt
  unfold polar
  let E := 4*s^6+8*(A+B+C)*s^5+4*(A^2+4*A*B+4*A*C+B^2+4*B*C+C^2)*s^4+
      8*(A^2*B+A^2*C+A*B^2+4*A*B*C+A*C^2+B^2*C+B*C^2)*s^3+24*A*B*C*(A+B+C)*s^2
  have A₀ : 0≤A := by linarith
  have B₀ : 0≤B := by linarith
  have C₀ : 0≤C := by linarith
  have h : 0≤E := by dsimp [E]; positivity
  have scale : 48≤16*A*B*C*(A*B+A*C+B*C) := by
    calc (48:ℝ) = 16*1*1*1*(1*1+1*1+1*1) := by norm_num
         _ ≤ _ := by gcongr
  calc
    _ ≤ 16*A*B*C*(A*B+A*C+B*C)*s + E := by linarith [mul_le_mul_of_nonneg_right scale hs]
    _ = _ := by dsimp [E]; ring

def angle (r t d : ℝ) : ℝ := polar r t d/(r*t)

theorem same_angle {A B : ℝ} (a : 0<A) (b : 0<B) : angle A B |A-B|=1 := by
  unfold angle polar
  rw [sq_abs,div_eq_iff (by positivity)]
  ring

theorem opposite_angle {A B : ℝ} (a : 0<A) (b : 0<B) : angle A B (A+B)= -1 := by
  unfold angle polar
  rw [div_eq_iff (by positivity)]
  ring

/-- From any query beyond the first hub, two different unaffected arms give
a comparison cosine strictly inside the interval, including with diffuse offsets. -/
theorem different_away {ρ x y : ℝ} (hρ : 1<ρ) (hx : 0≤x) (hy : 0≤y) :
    -1<angle (ρ+x) (ρ+y) (2+x+y) ∧ angle (ρ+x) (ρ+y) (2+x+y)<1 := by
  have hρ₀ : 0<ρ := by linarith
  have hR : 0<(ρ+x)*(ρ+y) := by positivity
  have lower : 0<(ρ-1)*(ρ+1+x+y) := by
    apply mul_pos <;> linarith
  have upper : 0<(1+x)*(1+y) := by positivity
  unfold angle polar
  constructor
  · rw [lt_div_iff₀ hR]
    nlinarith
  · rw [div_lt_iff₀ hR]
    nlinarith

theorem split_pendant_mass {l t : ℝ} (hl : 0≤l) (ht : 0≤t) (h : l+t=1/6) :
    1/6≤1/6-2*l*t+2*l*(1-1/6) := by nlinarith [mul_nonneg hl (show 0≤5/6-t by linarith)]

end OjaSixArm

