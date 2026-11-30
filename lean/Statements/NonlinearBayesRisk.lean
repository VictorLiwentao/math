module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace NonlinearBayes

/-- The first three probabilities of an interior four-outcome law. -/
structure Law where
  x : ℝ
  y : ℝ
  z : ℝ
  x_pos : 0<x
  y_pos : 0<y
  z_pos : 0<z
  total_lt : x+y+z<1

abbrev Report := ℝ × ℝ

def Expected (p : Law) (f : Fin 4 → ℝ) :=
  p.x*f 0 + p.y*f 1 + p.z*f 2 + (1-p.x-p.y-p.z)*f 3

def radius (p : Law) := Real.sqrt (p.x^2+p.y^2)
def normFactor (b : ℝ) := Real.sqrt (1+b^2)
def truth (p : Law) : Report := (p.y/p.x,p.z+radius p)

def admissible (a : Report) := 0<a.1 ∧ 0<a.2

def feature (b : ℝ) : Fin 4 → ℝ := ![1 / normFactor b,b / normFactor b,1,0]
def loss (a : Report) (w : Fin 4) := a.2^2-2*a.2*feature a.1 w
def ident₁ (a : Report) : Fin 4 → ℝ := ![-a.1,1,0,0]
def ident₂ (a : Report) (w : Fin 4) := feature a.1 w - a.2
def risk (a : Report) := -a.2^2

theorem radius_pos (p : Law) : 0<radius p := by
  unfold radius; apply Real.sqrt_pos.mpr; nlinarith [sq_pos_of_pos p.x_pos,sq_nonneg p.y]
theorem factor_pos (b : ℝ) : 0<normFactor b := by
  unfold normFactor; apply Real.sqrt_pos.mpr; positivity

theorem admissible_truth (p : Law) : admissible (truth p) :=
  ⟨div_pos p.y_pos p.x_pos,add_pos p.z_pos (radius_pos p)⟩

def projected (p : Law) (b : ℝ) := (p.x+b*p.y) / normFactor b

theorem expected_feature (p : Law) (b : ℝ) :
    Expected p (feature b) = p.z + projected p b := by
  simp [Expected,feature,projected]; ring

theorem tangent_identity (p : Law) (b : ℝ) :
    (radius p * normFactor b)^2 - (p.x+b*p.y)^2 = (p.y-b*p.x)^2 := by
  rw [mul_pow]
  unfold radius normFactor
  rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  ring

theorem projected_le (p : Law) (b : ℝ) : projected p b ≤ radius p := by
  apply (div_le_iff₀ (factor_pos b)).mpr
  nlinarith only [tangent_identity p b,sq_nonneg (p.y-b*p.x),mul_pos (radius_pos p) (factor_pos b)]

theorem projected_eq (p : Law) (b : ℝ) : projected p b = radius p ↔ b = p.y/p.x := by
  rw [projected, div_eq_iff (factor_pos b).ne',eq_div_iff p.x_pos.ne']
  have eq := tangent_identity p b
  constructor
  · intro h; rw [h] at eq; nlinarith
  · intro h
    rw [show p.y - b*p.x=0 by linarith,zero_pow (by decide : 2≠0)] at eq
    have y := p.y_pos
    have x := p.x_pos
    have bp : 0<b := (pos_of_mul_pos_left (h.symm ▸ y) x.le)
    have right := mul_pos (radius_pos p) (factor_pos b)
    exact (sq_eq_sq₀ (add_pos x (mul_pos bp y)).le right.le).mp (sub_eq_zero.mp eq).symm

theorem expected_loss (p : Law) (a : Report) :
    Expected p (loss a) = a.2^2 - 2*a.2*(p.z+projected p a.1) := by
  rw [←expected_feature]
  unfold Expected loss; ring

theorem strict_elicitation (p : Law) (a : Report) (ok : admissible a) :
    risk (truth p) ≤ Expected p (loss a) ∧
    (Expected p (loss a) = risk (truth p) ↔ a=truth p) := by
  rw [expected_loss]
  let u := p.z + radius p
  have gap : a.2^2-2*a.2*(p.z+projected p a.1) - risk (truth p) =
      (a.2-u)^2 + 2*a.2*(radius p-projected p a.1) := by unfold u risk truth; ring
  have plus := mul_nonneg (show 0≤2*a.2 by linarith [ok.2]) (sub_nonneg.mpr (projected_le p a.1))
  refine ⟨by linarith [sq_nonneg (a.2-u)],?_⟩
  constructor
  · intro h
    have z : a.2=u := by nlinarith [sq_nonneg (a.2-u)]
    have z₂ : radius p-projected p a.1=0 := by
      by_contra! bad
      have pos := mul_pos (show 0<2*a.2 by linarith [ok.2]) ((sub_nonneg.mpr (projected_le p a.1)).lt_of_ne (Ne.symm bad))
      nlinarith [sq_nonneg (a.2-u)]
    exact Prod.ext ((projected_eq p _).mp (by linarith)) z
  · rintro rfl
    have b := (projected_eq p (p.y/p.x)).mpr rfl
    simp only [truth,risk] at *; rw [b]; ring

theorem identification (p : Law) (a : Report) :
    (Expected p (ident₁ a)=0 ∧ Expected p (ident₂ a)=0) ↔ a=truth p := by
  have s : Expected p (ident₁ a) = p.y-a.1*p.x := by simp [Expected,ident₁]; ring
  have v : Expected p (ident₂ a) = p.z + projected p a.1 - a.2 := by
    rw [←expected_feature]; unfold Expected ident₂; ring
  rw [s,v]
  constructor
  · rintro ⟨x,y⟩
    have b : a.1=p.y/p.x := (eq_div_iff p.x_pos.ne').mpr (by linarith)
    rw [(projected_eq p _).mpr b] at y
    exact Prod.ext b (by dsimp [truth]; linarith)
  · rintro rfl; simp only [truth]
    rw [(projected_eq p _).mpr rfl]; constructor
    · field_simp [p.x_pos.ne']; ring
    · ring

def first : Law := ⟨3/100,4/100,10/100,by norm_num,by norm_num,by norm_num,by norm_num⟩
def second : Law := ⟨6/100,8/100,5/100,by norm_num,by norm_num,by norm_num,by norm_num⟩
def third : Law := ⟨4/100,3/100,10/100,by norm_num,by norm_num,by norm_num,by norm_num⟩
def fourth : Law := ⟨7/100,7/100,5/100,by norm_num,by norm_num,by norm_num,by norm_num⟩

theorem parallel_shift (f : Fin 4→ℝ) :
    Expected second f - Expected first f = Expected fourth f - Expected third f := by
  unfold Expected first second third fourth; ring

theorem first_fiber : truth first = truth second := by
  apply Prod.ext
  · norm_num [truth,first,second]
  · have r₁ : radius first = 5/100 := by apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr; norm_num [first]
    have r₂ : radius second = 10/100 := by apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr; norm_num [second]
    change first.z + radius first = second.z + radius second
    rw [r₁,r₂]; norm_num [first,second]

theorem distinct_fiber : truth third ≠ truth fourth := by
  intro eq; have h := congrArg Prod.fst eq
  norm_num [truth,third,fourth] at h

/-- Invertible relabelling of any vector of single-observation expectations preserves
its equivalence relation on laws, which here is impossible even for an arbitrary index type. -/
theorem no_linear_relabelling (ι : Type*) (f : ι → Fin 4 → ℝ) :
    ¬ ∀ p q : Law, (∀ i, Expected p (f i) = Expected q (f i)) ↔ truth p=truth q := by
  intro h
  have e := (h first second).mpr first_fiber
  apply distinct_fiber ((h third fourth).mp _)
  intro i; linarith [parallel_shift (f i),e i]

/-- On the fixed-y slice through an interior law, the two report coordinates determine
both remaining probabilities. -/
theorem slice_injective {p q : Law} (y : p.y=q.y) (h : truth p=truth q) :
    p.x=q.x ∧ p.z=q.z := by
  have e := congrArg Prod.fst h
  change p.y/p.x=q.y/q.x at e
  rw [←y,div_eq_div_iff p.x_pos.ne' q.x_pos.ne'] at e
  have x := mul_left_cancel₀ p.y_pos.ne' e
  have g := congrArg Prod.snd h
  change p.z+Real.sqrt (p.x^2+p.y^2)=q.z+Real.sqrt (q.x^2+q.y^2) at g
  rw [x,y] at g
  exact ⟨x.symm,add_right_cancel g⟩

def middle : Law := ⟨1/8,1/8,1/8,by norm_num,by norm_num,by norm_num,by norm_num⟩

theorem slice_perturb (u v : ℝ) :
    ∃ (e : ℝ) (q : Law), 0<e ∧ q.x=middle.x+e*u ∧ q.y=middle.y ∧ q.z=middle.z+e*v := by
  let d := |u|+|v|+1
  have dpos : 0<d := by dsimp [d]; positivity
  let e := 1/(16*d)
  have epos : 0<e := by dsimp [e]; positivity
  have scale : e*d=1/16 := by dsimp [e]; field_simp
  have bound (a : ℝ) (h : |a|≤d) : -(1/16) ≤ e*a ∧ e*a ≤ 1/16 := by
    have big := mul_le_mul_of_nonneg_left h epos.le
    rw [scale] at big
    constructor
    · have hh := mul_le_mul_of_nonneg_left (neg_abs_le a) epos.le
      linarith
    · exact (mul_le_mul_of_nonneg_left (le_abs_self a) epos.le).trans big
  have bu := bound u (by dsimp [d]; linarith [abs_nonneg v])
  have bv := bound v (by dsimp [d]; linarith [abs_nonneg u])
  refine ⟨e,⟨1/8+e*u,1/8,1/8+e*v,by linarith [bu.1],by norm_num,by linarith [bv.1],
    by linarith [bu.2,bv.2]⟩,epos,rfl,rfl,rfl⟩

theorem slice_kernel (f : Fin 4→ℝ) :
    ∃ q : Law, Expected q f=Expected middle f ∧ truth q≠truth middle := by
  let a := f 0-f 3
  let b := f 2-f 3
  obtain ⟨u,v,nz,ker⟩ : ∃ u v : ℝ, (u≠0 ∨ v≠0) ∧ a*u+b*v=0 := by
    by_cases h : b=0
    · exact ⟨0,1,Or.inr one_ne_zero,by rw [h]; ring⟩
    · exact ⟨b,-a,Or.inl h,by ring⟩
  obtain ⟨e,q,ep,hx,hy,hz⟩ := slice_perturb u v
  refine ⟨q,?_,?_⟩
  · unfold Expected
    rw [hx,hy,hz]
    dsimp [a,b] at ker
    linear_combination e*ker
  · intro h
    obtain ⟨x,z⟩ := slice_injective hy h
    have eu : e*u=0 := by linarith
    have ev : e*v=0 := by linarith
    rcases nz with hu|hv
    · exact (mul_ne_zero ep.ne' hu) eu
    · exact (mul_ne_zero ep.ne' hv) ev

/-- This excludes any single identification equation at each intermediate report,
even with an arbitrary report type and arbitrary link. -/
theorem no_scalar_intermediate (R : Type*) (report : Law → R) (link : R → Report)
    (eqn : R → Fin 4 → ℝ)
    (identifies : ∀ p r, Expected p (eqn r)=0 ↔ report p=r) :
    ¬ ∀ p, link (report p)=truth p := by
  intro h
  obtain ⟨q,same,diff⟩ := slice_kernel (eqn (report middle))
  have hq := (identifies q (report middle)).mp (same.trans ((identifies middle _).mpr rfl))
  exact diff ((h q).symm.trans ((congrArg link hq).trans (h middle)))

theorem risk_nonconstant : ∃ p q : Law, risk (truth p)≠risk (truth q) := by
  let q : Law := ⟨middle.x,middle.y,1/4,middle.x_pos,middle.y_pos,by norm_num,by norm_num [middle]⟩
  refine ⟨middle,q,?_⟩
  have r : radius q = radius middle := rfl
  have pos := radius_pos middle
  change -(middle.z+radius middle)^2 ≠ -(1/4+radius q)^2
  rw [r]
  change -((1/8:ℝ)+radius middle)^2 ≠ _
  intro h; nlinarith

end NonlinearBayes
