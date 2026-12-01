module

public import SolvedProblems.MadimanLpEnergy
public import SolvedProblems.MadimanEuclidean

@[expose] public section
noncomputable section
namespace RectangleMagnitude
open FirstMagnitude Matrix Finset Real

def pEnergyBound (p : ℝ) (S : Set ℂ) (C : ℝ) := ∀ (n : ℕ) (x : Fin n→ℂ) (a : Fin n→ℝ), (∀ i,x i∈S) →
    energy (fun i j=>lpNorm p (x i-x j)) a≤C*(∑ i,a i)^2

def pRatios (positive : Bool) (p : ℝ) (S : Set ℂ) (t : ℝ) : Set ℝ := {r | r=0 ∨
  ∃ (n : ℕ) (x : Fin n→ℂ) (a : Fin n→ℝ), (∀ i,x i∈S) ∧ (positive=true→∀ i,0≤a i) ∧ ∑ i,a i=1 ∧
  0<energy (fun i j => exp (-(t*lpNorm p (x i-x j)))) a ∧ r=(energy (fun i j=>exp (-(t*lpNorm p (x i-x j)))) a)⁻¹}

def pQuantity (positive : Bool) (p : ℝ) (S : Set ℂ) (t : ℝ) := sSup (pRatios positive p S t)
def lpMagnitude := pQuantity false
def lpMaximumDiversity := pQuantity true

theorem lp_neg (p : ℝ) (z : ℂ) : lpNorm p (-z)=lpNorm p z := by simp [lpNorm]

theorem p_exp_bound {S : Set ℂ} {p C t : ℝ} (hC : pEnergyBound p S C) (ht : 0≤t)
    {n : ℕ} (x : Fin n→ℂ) (a : Fin n→ℝ) (hS : ∀ i,x i∈S) :
    (∑ i,a i)^2≤exp (t*C)*energy (fun i j=>exp (-(t*lpNorm p (x i-x j)))) a := by
  let D:=fun i j => lpNorm p (x i-x j)
  have sym (i j) : D i j=D j i := by dsimp [D];rw [←lp_neg p (x i-x j),neg_sub]
  let H : Matrix (Fin n) (Fin n) ℝ:=Matrix.of fun i j=>C-D i j
  have hH : H.PosSemidef := by
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    constructor
    · ext i j
      simp [H,Matrix.conjTranspose_apply,sym j i]
    · intro w
      rw [star_trivial,←energy_quad]
      have e:=energy_scale_sub (fun _ _ : Fin n => (1:ℝ)) D C w
      simp only [energy_constant,one_mul,mul_one] at e
      change 0≤energy (fun i j=>C-D i j) w
      rw [e]
      exact sub_nonneg.mpr (hC n x w hS)
  have h:=(schur_exponential _ (hH.smul ht)).dotProduct_mulVec_nonneg a
  rw [star_trivial,←energy_quad] at h
  change 0≤energy (fun i j=>exp (t*(C-D i j))-1) a at h
  simp_rw [mul_sub,sub_eq_add_neg,exp_add] at h
  have e:=energy_scale_sub (fun i j=>exp (-(t*D i j))) (fun _ _=>1) (exp (t*C)) a
  simp only [energy_constant,one_mul] at e
  simp only [←sub_eq_add_neg] at h
  change _≤exp (t*C)*energy (fun i j=>exp (-(t*D i j))) a
  linarith only [e,h]

theorem p_upper {S : Set ℂ} {p C t : ℝ} (pos : Bool) (hC : pEnergyBound p S C) (ht : 0≤t) :
    exp (t*C)∈upperBounds (pRatios pos p S t) := by
  rintro r (rfl|⟨n,x,a,hx,_,ha,he,rfl⟩)
  · exact (exp_pos _).le
  · have h:=p_exp_bound hC ht x a hx
    rw [ha,one_pow] at h
    rwa [inv_eq_one_div,div_le_iff₀ he]

theorem lp_homogeneous {p k : ℝ} (hp : 0<p) (hk : 0≤k) (z : ℂ) :
    lpNorm p (k • z)=k*lpNorm p z := by
  simp only [lpNorm,Complex.smul_re,Complex.smul_im,smul_eq_mul,abs_mul,abs_of_nonneg hk,Real.mul_rpow hk (abs_nonneg _),←mul_add]
  rw [Real.mul_rpow (Real.rpow_nonneg hk _) (by positivity),←Real.rpow_mul hk]
  simp [hp.ne']

theorem p_expanded {p a b : ℝ} (hp : 1<p) (hp' : p≤2) (ha : a≤2) (hb : b≤2) :
    pEnergyBound p (rect a b) (2*(2-coefficient p/48)) := by
  intro n x w hx
  let y:=fun i=>(1/2:ℝ) • x i
  have hy (i) : y i∈rect 1 1 := by
    obtain ⟨hr,hi⟩:=hx i
    constructor <;> simp [y,Complex.real_smul,abs_mul] <;> linarith
  have h:=lp_gap hp hp' y w hy
  have d (i j) : lpNorm p (y i-y j)=(1/2:ℝ)*lpNorm p (x i-x j) := by
    dsimp only [y];rw [←smul_sub,lp_homogeneous (by linarith) (by norm_num)]
  simp_rw [d] at h
  have e:=energy_linear w (fun i j=>lpNorm p (x i-x j)) (fun _ _ => 0) (1/2) 0
  simp only [zero_mul,add_zero] at e
  rw [e] at h;linarith

theorem axis_norm {p : ℝ} (hp : 0<p) (r : ℝ) :
    lpNorm p ⟨r,0⟩=|r| ∧ lpNorm p ⟨0,r⟩=|r| := by
  simp [lpNorm,Real.zero_rpow hp.ne',←Real.rpow_mul (abs_nonneg r),hp.ne']

theorem two_point {p t d : ℝ} (ht : 0≤t) (hd : 0≤d) (pos : Bool) {S : Set ℂ}
    {C : ℝ} (bound : pEnergyBound p S C) (a b : ℂ) (ha : a∈S) (hb : b∈S)
    (hab : lpNorm p (a-b)=d) (hp : 0<p) :
    (2/(1+exp (-(t*d))))≤pQuantity pos p S t := by
  let x : Fin 2→ℂ := ![a,b]
  let w := fun _ : Fin 2 => (1/2:ℝ)
  have hx (i) : x i∈S := by fin_cases i <;> simp [x,ha,hb]
  have hba : lpNorm p (b-a)=d := by rw [←neg_sub a b,lp_neg,hab]
  have hzero : lpNorm p 0=0 := by simp [lpNorm,Real.zero_rpow hp.ne',Real.zero_rpow (inv_ne_zero hp.ne')]
  have eq : energy (fun i j=>exp (-(t*lpNorm p (x i-x j)))) w=(1+exp (-(t*d)))/2 := by
    simp [energy,Fin.sum_univ_two,w,x,hzero,hab,hba];ring
  have he : 0<(1+exp (-(t*d)))/2 := by positivity
  have mem : ((1+exp (-(t*d)))/2)⁻¹∈pRatios pos p S t := by
    refine Or.inr ⟨2,x,w,hx,fun _ i => by norm_num [w],by norm_num [w],?_,?_⟩ <;> rw [eq] <;> assumption
  have v:=le_csSup (s:=pRatios pos p S t) ⟨_,p_upper pos bound ht⟩ mem
  simpa [inv_div,pQuantity] using v

end RectangleMagnitude
