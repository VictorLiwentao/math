module

public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Tactic.FunProp
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Data.Finset.Image
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section

section
namespace SquaredDelannoy
open Polynomial Finset

abbrev Poly := Polynomial ℝ

/-- The last-step recurrence with steps east, north and northeast. -/
def row : ℕ → Poly
  | 0 => 1
  | 1 => X + 1
  | n+2 => (X+1)*row (n+1) + X*row n

/-- Linear operator whose columns are the coefficient lists of row polynomials. -/
def transform : Poly →ₗ[ℝ] Poly :=
  Polynomial.lsum (fun n => LinearMap.toSpanSingleton ℝ _ (row n))

theorem on_monomial (n : ℕ) (a : ℝ) : transform (monomial n a) = a • row n := by
  change (monomial n a).sum _=_
  rw [sum_monomial_index]
  · rfl
  · simp

theorem row_data (n : ℕ) : (row n).Monic ∧ (row n).natDegree=n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [row]
  | one => simpa [row] using And.intro (monic_X_add_C (1:ℝ)) (natDegree_X_add_C (1:ℝ))
  | more n hp hq =>
    have H : ((X+1)*row (n+1)).Monic := (by simpa using monic_X_add_C (1:ℝ) : (X+1 : Poly).Monic).mul hq.1
    have d : ((X+1)*row (n+1)).natDegree=n+2 := by
      rw [natDegree_mul (by simpa using (monic_X_add_C (1:ℝ)).ne_zero) hq.1.ne_zero,hq.2]
      simp; omega
    have d' : (X*row n).natDegree=n+1 := by rw [natDegree_mul X_ne_zero hp.1.ne_zero,hp.2,natDegree_X]; omega
    have lt : (X*row n).natDegree < ((X+1)*row (n+1)).natDegree := by omega
    exact ⟨H.add_of_left (degree_lt_degree lt),(natDegree_add_eq_left_of_natDegree_lt lt).trans d⟩

theorem coeff_transform (p : Poly) (j : ℕ) : (transform p).coeff j =
    ∑ n ∈ p.support, p.coeff n * (row n).coeff j := by
  simp [transform,lsum_apply,Polynomial.sum_def,LinearMap.toSpanSingleton_apply,finset_sum_coeff,coeff_smul]

theorem transform_data (p : Poly) : (transform p).natDegree=p.natDegree ∧
    (transform p).leadingCoeff=p.leadingCoeff := by
  by_cases p0 : p=0
  · simp [p0]
  have top : (transform p).coeff p.natDegree=p.leadingCoeff := by
    rw [coeff_transform,Finset.sum_eq_single p.natDegree]
    · have lead (i : ℕ) : (row i).coeff i=1 :=
        (congrArg (row i).coeff (row_data i).2.symm).trans (row_data i).1.leadingCoeff
      simp [lead]
    · intro b hb hne
      have h := le_natDegree_of_mem_supp b hb
      rw [coeff_eq_zero_of_natDegree_lt (show (row b).natDegree < p.natDegree by rw [(row_data b).2]; exact lt_of_le_of_ne h hne), mul_zero]
    · intro h
      exact (h (natDegree_mem_support_of_nonzero p0)).elim
  have up : (transform p).natDegree ≤ p.natDegree := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro m hm
    rw [coeff_transform]
    apply Finset.sum_eq_zero
    intro i hi
    rw [coeff_eq_zero_of_natDegree_lt (show (row i).natDegree < m by rw [(row_data i).2]; exact (le_natDegree_of_mem_supp i hi).trans_lt hm), mul_zero]
  have d := up.antisymm (le_natDegree_of_ne_zero (top ▸ (leadingCoeff_ne_zero.mpr p0)))
  exact ⟨d,by rw [←coeff_natDegree,d,top]⟩

abbrev valC (p : Poly) (x : ℂ) := p.eval₂ Complex.ofRealHom x

theorem row_diff {x z w : ℂ} (sum : z+w=1+x) (prod : z*w= -x) (n : ℕ) :
    (z-w)*valC (row n) x = z^(n+1)-w^(n+1) := by
  have hz : z^2=(x+1)*z+x := by linear_combination z*sum - prod
  have hw : w^2=(x+1)*w+x := by linear_combination w*sum - prod
  induction n using Nat.twoStepInduction with
  | zero => simp [row,valC]
  | one => simp [row,valC]; linear_combination -(z-w)*sum
  | more n hp hq =>
    simp only [row, valC,eval₂_add, eval₂_mul, eval₂_X, eval₂_one] at hq hp ⊢
    linear_combination (x+1)*hq+x*hp - z^(n+1)*hz + w^(n+1)*hw

/-- Divided differences give every transformed polynomial, including the matrix square. -/
theorem divided_difference (p : Poly) {x z w : ℂ} (sum : z+w=1+x) (prod : z*w= -x) :
    (z-w)*valC (transform p) x = z*valC p z-w*valC p w := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add,valC,eval₂_add] at hp hq ⊢
    linear_combination hp+hq
  | monomial n a =>
    rw [on_monomial, smul_eq_C_mul]
    simp [valC,eval₂_monomial]
    linear_combination (a:ℂ)*row_diff sum prod n

end SquaredDelannoy
end

section
namespace SquaredDelannoy
open Polynomial Set Complex
open scoped BigOperators ComplexConjugate

def radius : ℝ := Real.sqrt 2
def left : ℝ := -1-radius
def right : ℝ := -1+radius
def arc (u : ℝ) : ℂ := ⟨u,Real.sqrt (2-(u+1)^2)⟩

theorem radius_sq : radius^2=2 := Real.sq_sqrt (by norm_num)
theorem radius_pos : 0<radius := Real.sqrt_pos.mpr (by norm_num)
theorem left_lt_right : left<right := by dsimp [left,right]; linarith [radius_pos]

theorem right_pos : 0<right := by dsimp [right]; nlinarith [radius_pos,radius_sq]
theorem right_bound : 2*right-1 < 0 := by dsimp [right]; nlinarith [radius_pos,radius_sq]

theorem radicand {u : ℝ} (h : u∈Icc left right) : 0≤2-(u+1)^2 := by
  rcases h with ⟨h₁,h₂⟩
  dsimp [left,right] at h₁ h₂
  nlinarith [radius_sq,mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]

theorem arc_im_pos {u : ℝ} (h : u∈Ioo left right) : 0 < (arc u).im := by
  apply Real.sqrt_pos.mpr
  rcases h with ⟨h₁,h₂⟩
  dsimp [left,right] at h₁ h₂
  nlinarith [radius_sq,mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)]

theorem arc_left : arc left=(left:ℝ) := by
  apply Complex.ext
  · rfl
  · change Real.sqrt (2-(left+1)^2)=0
    rw [show 2-(left+1)^2=0 by dsimp [left]; nlinarith [radius_sq],Real.sqrt_zero]

theorem arc_right : arc right=(right:ℝ) := by
  apply Complex.ext
  · rfl
  · change Real.sqrt (2-(right+1)^2)=0
    rw [show 2-(right+1)^2=0 by dsimp [right]; nlinarith [radius_sq],Real.sqrt_zero]

theorem arc_quadratic {u : ℝ} (hu : u∈Icc left right) :
    arc u + conj (arc u) = 1 + ((2*u-1:ℝ):ℂ) ∧
    arc u * conj (arc u) = -((2*u-1:ℝ):ℂ) := by
  constructor <;> apply Complex.ext <;> simp [arc,Complex.mul_re,Complex.mul_im] <;>
    nlinarith [Real.sq_sqrt (radicand hu)]

theorem arc_cont : Continuous arc := by
  have e : arc = fun u : ℝ => (u:ℂ) + (Real.sqrt (2-(u+1)^2):ℂ)*I := by
    funext u; apply Complex.ext <;> simp [arc]
  rw [e]; fun_prop

def angle (c u : ℝ) : ℝ := Real.arccos ((u+c)/‖arc u+c‖)

theorem angle_cont (c : ℝ) (hl : left+c<0) (hr : 0<right+c) :
    ContinuousOn (angle c) (Icc left right) := by
  apply Real.continuous_arccos.comp_continuousOn
  apply ContinuousOn.div (by fun_prop) (arc_cont.add continuous_const).norm.continuousOn
  intro u hu
  apply norm_ne_zero_iff.mpr
  intro zero
  change arc u + (c:ℂ)=0 at zero
  rcases eq_or_lt_of_le hu.1 with e|l
  · subst u; rw [arc_left] at zero
    exact hl.ne (by exact_mod_cast zero)
  rcases eq_or_lt_of_le hu.2 with e|r
  · subst u; rw [arc_right] at zero
    exact hr.ne' (by exact_mod_cast zero)
  have eq := congrArg Complex.im zero
  simp at eq
  exact (arc_im_pos ⟨l,r⟩).ne' eq

theorem angle_left (c : ℝ) (h : left+c<0) : angle c left=Real.pi := by
  rw [angle,arc_left,←Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,abs_of_neg h]
  rw [div_neg,div_self h.ne,Real.arccos_neg_one]

theorem angle_right (c : ℝ) (h : 0<right+c) : angle c right=0 := by
  rw [angle,arc_right,←Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h]
  simp [h.ne']

theorem angle_polar (c : ℝ) {u : ℝ} (h : u∈Ioo left right) :
    (‖arc u+c‖ : ℂ)*Complex.exp ((angle c u:ℂ)*I) = arc u+c := by
  have hi : 0 < (arc u+(c:ℂ)).im := by simpa using arc_im_pos h
  rw [show angle c u=(arc u+(c:ℂ)).arg from (Complex.arg_of_im_pos hi).symm]
  exact Complex.norm_mul_exp_arg_mul_I _

def factors {n : ℕ} (c : Fin n→ℝ) : Poly := ∏ i, (X+C (c i))

def phase {n : ℕ} (c : Fin n→ℝ) (u : ℝ) := angle 0 u + ∑ i, angle (c i) u

theorem factored_polar {n : ℕ} (c : Fin n→ℝ) {u : ℝ} (hu : u∈Ioo left right) :
    ((‖arc u‖ * ∏ i, ‖arc u+(c i:ℂ)‖:ℝ):ℂ) * Complex.exp ((phase c u:ℂ)*I) =
      arc u*valC (factors c) (arc u) := by
  let z := arc u
  let p := factors c
  let amp : ℝ := ‖z‖ * ∏ i, ‖z+(c i:ℂ)‖
  change (amp:ℂ) * Complex.exp ((phase c u:ℂ)*I) = z*valC p z
  dsimp [phase,amp,p,factors,valC]
  rw [Complex.ofReal_mul,Complex.ofReal_prod,Complex.ofReal_add,add_mul,Complex.exp_add,
    Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
  rw [mul_mul_mul_comm,←Finset.prod_mul_distrib]
  simp only [eval₂_finset_prod,eval₂_add,eval₂_X,eval₂_C,Complex.ofRealHom_eq_coe]
  congr 1
  · simpa [z] using angle_polar 0 hu
  · exact Finset.prod_congr rfl (fun i _ => angle_polar (c i) hu)

end SquaredDelannoy
end

section
namespace SquaredDelannoy

open Polynomial Finset Set

theorem factors_data {n : ℕ} (c : Fin n→ℝ) : (factors c).Monic ∧ (factors c).natDegree=n := by
  refine ⟨monic_prod_of_monic _ _ (fun i _ => monic_X_add_C (c i)),?_⟩
  simp [factors,natDegree_prod_of_monic _ _ (fun i _ => monic_X_add_C (c i))]

theorem exact_factorization {n : ℕ} (p : Poly) (hm : p.Monic) (hd : p.natDegree=n)
    (r : Fin n→ℝ) (hr : Function.Injective r) (hz : ∀ i,p.eval (r i)=0) :
    p=∏ i, (X-C (r i)) := by
  classical
  let S := Finset.univ.map ⟨r,hr⟩
  have size : S.card=n := by simp [S]
  have eq : p.roots=S.val := by
    apply roots_eq_of_natDegree_le_card_of_ne_zero
    · intro z h
      obtain ⟨i,_,rfl⟩ := mem_map.mp h
      exact hz i
    · omega
    · exact hm.ne_zero
  have E := p.C_leadingCoeff_mul_prod_multiset_X_sub_C (by rw [eq,←Finset.card_def,size,hd])
  simpa [hm.leadingCoeff,eq,S,Finset.prod,Multiset.map_map,Function.comp_def] using E.symm

end SquaredDelannoy
end

section
namespace SquaredDelannoy
open Real Polynomial Set
open scoped ComplexConjugate

/-- Positive solution of q²+2q cos θ=1. -/
def radial (t : ℝ) := Real.sqrt (1+(Real.cos t)^2)-Real.cos t
def position (t : ℝ) := radial t ^ 2

theorem radial_pos (t : ℝ) : 0<radial t := by
  have e := Real.sq_sqrt (show 0≤1+(Real.cos t)^2 by positivity)
  have n := Real.sqrt_nonneg (1+(Real.cos t)^2)
  unfold radial
  nlinarith [sq_nonneg (Real.cos t),sq_nonneg (Real.sqrt (1+(Real.cos t)^2)+Real.cos t)]

theorem radial_eq (t : ℝ) : radial t ^ 2+2*radial t*Real.cos t=1 := by
  unfold radial
  nlinarith [Real.sq_sqrt (show 0≤1+(Real.cos t)^2 by positivity)]

theorem position_cont : Continuous position := by unfold position radial; fun_prop

theorem position_half : position (Real.pi/2)=1 := by simp [position,radial]

theorem radial_strict : StrictMonoOn radial (Icc 0 Real.pi) := by
  intro a ha b hb ab
  have coslt := Real.strictAntiOn_cos ha hb ab
  have pa := radial_pos a
  have pb := radial_pos b
  have aid : 2*Real.cos a=1/radial a-radial a := by
    field_simp; nlinarith [radial_eq a]
  have bid : 2*Real.cos b=1/radial b-radial b := by
    field_simp; nlinarith [radial_eq b]
  by_contra! h
  have inv := one_div_le_one_div_of_le pb h
  linarith

theorem position_strict : StrictMonoOn position (Icc 0 Real.pi) := by
  intro a ha b hb e
  exact pow_lt_pow_left₀ (radial_strict ha hb e) (radial_pos _).le (by decide)

def polar (q t : ℝ) : ℂ := (q:ℂ)*Complex.exp ((t:ℂ)*Complex.I)

theorem polar_re (q t : ℝ) : (polar q t).re=q*Real.cos t := by
  simp [polar,Complex.exp_ofReal_mul_I,Complex.cos_ofReal_re,Complex.sin_ofReal_re]
theorem polar_im (q t : ℝ) : (polar q t).im=q*Real.sin t := by
  simp [polar,Complex.exp_ofReal_mul_I,Complex.cos_ofReal_re,Complex.sin_ofReal_re]
theorem polar_pow (q t : ℝ) (n : ℕ) : polar q t ^ n=polar (q^n) (n*t) := by
  simp only [polar,mul_pow,Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_natCast]
  rw [←Complex.exp_nat_mul]; ring_nf

/-- Sine representation for every row, derived from the path recurrence. -/
theorem row_angle (n : ℕ) {t : ℝ} (ht : t∈Ioo 0 Real.pi) :
    (row n).eval (-position t) = radial t^n*Real.sin ((n+1:ℕ)*t)/Real.sin t := by
  let q := radial t
  let z := polar q t
  have re : z.re=q*Real.cos t := polar_re _ _
  have im : z.im=q*Real.sin t := polar_im _ _
  have dd := row_diff (x:=((-position t:ℝ):ℂ)) (z:=z) (w:=conj z)
  have sum : z+conj z=1+((-position t:ℝ):ℂ) := by
    apply Complex.ext <;> simp only [Complex.add_re,Complex.conj_re,Complex.one_re,Complex.ofReal_re,
      Complex.add_im,Complex.conj_im,Complex.one_im,Complex.ofReal_im,re,position,q] <;> linarith [radial_eq t]
  have prod : z*conj z= -((-position t:ℝ):ℂ) := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
    simp [z,polar,position,q,Real.norm_eq_abs,abs_of_pos (radial_pos _)]
  have eq := congrArg Complex.im (dd sum prod n)
  have powerim : (z^(n+1)).im=q^(n+1)*Real.sin ((n+1:ℕ)*t) := by rw [show z=polar q t from rfl,polar_pow,polar_im]
  change _ = _ at eq
  have val : valC (row n) ((-position t:ℝ):ℂ) = (((row n).eval (-position t):ℝ):ℂ) :=
    eval₂_at_apply ..
  simp only [val,←map_pow,Complex.sub_im,Complex.conj_im,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,im,powerim,sub_neg_eq_add] at eq
  apply (eq_div_iff (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne').mpr
  rw [pow_succ] at eq
  have qp : 0<q := radial_pos _
  nlinarith only [eq,qp,show 0<q by exact qp]

def rootAngle (n j : ℕ) : ℝ := j*Real.pi/(n+1)
def middleAngle (n j : ℕ) : ℝ := (j+1/2:ℝ)*Real.pi/(n+1)

theorem rootAngle_mem {j n : ℕ} (lo : 0<j) (hi : j≤n) : rootAngle n j ∈ Ioo 0 Real.pi := by
  unfold rootAngle
  constructor
  · positivity
  · rw [div_lt_iff₀ (by positivity)]
    have h : (j:ℝ) < (n:ℝ)+1 := by exact_mod_cast (Nat.lt_succ_of_le hi)
    linarith [mul_lt_mul_of_pos_right h Real.pi_pos]

theorem rootAngle_strict (n : ℕ) : StrictMono (rootAngle n) := by
  intro i j h
  unfold rootAngle
  gcongr

theorem row_factors (n : ℕ) : row n=factors (fun i : Fin n => position (rootAngle n (i.val+1))) := by
  let r (i : Fin n) := -position (rootAngle n (i.val+1))
  have hz (i : Fin n) : (row n).eval (r i)=0 := by
    have ht := rootAngle_mem (Nat.succ_pos _) (Nat.succ_le_of_lt i.isLt)
    rw [show r i = -position (rootAngle n (i.val+1)) from rfl,row_angle n ht]
    have e : ((n+1:ℕ):ℝ)*rootAngle n (i.val+1)=(i.val+1:ℕ)*Real.pi := by
      unfold rootAngle; push_cast; field_simp
    rw [e,Real.sin_nat_mul_pi]; simp
  have inj : Function.Injective r := by
    intro i j hij
    have e : position (rootAngle n (i.val+1))=position (rootAngle n (j.val+1)) := neg_inj.mp hij
    have eq := position_strict.injOn (Ioo_subset_Icc_self (rootAngle_mem (Nat.succ_pos _) (Nat.succ_le_of_lt i.isLt)))
      (Ioo_subset_Icc_self (rootAngle_mem (Nat.succ_pos _) (Nat.succ_le_of_lt j.isLt))) e
    exact Fin.ext (Nat.succ.inj ((rootAngle_strict n).injective eq))
  simpa [factors,r] using exact_factorization _ (row_data n).1 (row_data n).2 r inj hz

end SquaredDelannoy
end

section
namespace SquaredDelannoy
open Polynomial Real Set

def partnerSize (s : ℝ) := (s+1)/(s-1)
def exterior (s : ℝ) := -s*partnerSize s

theorem partner_bounds {s : ℝ} (big : -left<s) :
    1<partnerSize s ∧ partnerSize s < -left ∧ s*partnerSize s=s+partnerSize s+1 := by
  have one : 1<s := by dsimp [left] at big; linarith [radius_pos]
  have h := radius_sq
  constructor
  · rw [partnerSize,lt_div_iff₀ (by linarith)]; linarith
  constructor
  · rw [partnerSize,div_lt_iff₀ (by linarith)]
    dsimp [left] at *
    nlinarith [mul_pos radius_pos (show 0<s-1-radius by linarith)]
  · unfold partnerSize
    field_simp; ring

theorem exterior_before {s : ℝ} (h : -left<s) : exterior s<2*left-1 := by
  have pos : 0<s-1 := by dsimp [left] at h; linarith [radius_pos]
  unfold exterior partnerSize
  rw [←mul_div_assoc,div_lt_iff₀ pos]
  exact lt_of_sub_pos (by dsimp [left] at *; nlinarith [sq_pos_of_pos (show 0<s-1-radius by linarith),radius_sq])

theorem exterior_anti : StrictAntiOn exterior (Ioi (-left)) := by
  intro s hs t ht st
  have p : 0<s-1 := by change -left<s at hs; dsimp [left] at hs; linarith [radius_pos]
  have q : 0<t-1 := by linarith
  have b1 : radius<s-1 := by change -left<s at hs; dsimp [left] at hs; linarith
  have b2 : radius<t-1 := by linarith
  have h : 0<(s-1)*(t-1)-2 := by nlinarith [mul_lt_mul_of_pos_right b1 q,mul_lt_mul_of_pos_left b2 radius_pos,radius_sq]
  unfold exterior partnerSize
  rw [←mul_div_assoc,←mul_div_assoc,div_lt_div_iff₀ q p]
  nlinarith [mul_pos (sub_pos.mpr st) h]

theorem middle_mem (j n : ℕ) (hj : j≤n) : middleAngle n j∈Ioo 0 Real.pi := by
  unfold middleAngle
  constructor
  · positivity
  · rw [div_lt_iff₀ (by positivity)]
    have h : (j:ℝ)≤n := by exact_mod_cast hj
    nlinarith [mul_lt_mul_of_pos_right (show (j:ℝ)+1/2 < n+1 by linarith) Real.pi_pos]

theorem middle_strict (n : ℕ) : StrictMono (middleAngle n) := by
  intro i j ij; unfold middleAngle; gcongr

theorem row_middle (n j : ℕ) (hj : j≤n) :
    (-1:ℝ)^j * (row n).eval (-position (middleAngle n j)) =
      radial (middleAngle n j)^n/Real.sin (middleAngle n j) := by
  rw [row_angle n (middle_mem _ _ hj)]
  have e : ((n+1:ℕ):ℝ)*middleAngle n j=(j:ℝ)*Real.pi+Real.pi/2 := by
    unfold middleAngle; push_cast; field_simp
  rw [e,Real.sin_add_pi_div_two,Real.cos_nat_mul_pi]
  have sq : ((-1:ℝ)^j)^2=1 := by rw [←pow_mul,Nat.mul_comm j 2,pow_mul]; simp
  linear_combination (radial (middleAngle n j)^n/Real.sin (middleAngle n j))*sq

theorem divided_real (p : Poly) {x z w : ℝ} (sum : z+w=1+x) (prod : z*w= -x) :
    (z-w)*(transform p).eval x=z*p.eval z-w*p.eval w := by
  have hz (q : Poly) (r : ℝ) : valC q (r:ℂ)=(q.eval r:ℝ) := eval₂_at_apply ..
  have h := divided_difference p (x:=(x:ℂ)) (z:=(z:ℂ)) (w:=(w:ℂ))
    (by exact_mod_cast sum) (by exact_mod_cast prod)
  rw [hz,hz,hz] at h
  exact_mod_cast h

theorem outer_sign (n j : ℕ) (hj : j≤n) (large : -left<position (middleAngle n j)) :
    0<(-1:ℝ)^j*(transform (row n)).eval (exterior (position (middleAngle n j))) := by
  let t := middleAngle n j
  let s := position t
  let r := partnerSize s
  have ht : t∈Ioo 0 Real.pi := middle_mem _ _ hj
  have ⟨r1,rb,prod⟩ := partner_bounds large
  have rs : r<s := rb.trans large
  have halfIn : Real.pi/2∈Icc 0 Real.pi := ⟨Real.pi_div_two_pos.le,by linarith [Real.pi_pos]⟩
  have th : Real.pi/2<t := by
    by_contra! le
    have cmp := position_strict.monotoneOn (Ioo_subset_Icc_self ht) halfIn le
    rw [position_half] at cmp
    linarith
  have room : r∈Ioo (position (Real.pi/2)) (position t) := by rw [position_half]; exact ⟨r1,rs⟩
  obtain ⟨u,hu,R⟩ := intermediate_value_Ioo th.le position_cont.continuousOn room
  have uu : u∈Ioo 0 Real.pi := ⟨Real.pi_div_two_pos.trans hu.1,hu.2.trans ht.2⟩
  have sinCmp : Real.sin t ≤ Real.sin u := by
    rw [←Real.sin_pi_sub t,←Real.sin_pi_sub u]
    apply Real.sin_le_sin_of_le_of_le_pi_div_two <;> linarith [Real.pi_pos,ht.2,hu.1,hu.2]
  have P := radial_strict (Ioo_subset_Icc_self uu) (Ioo_subset_Icc_self ht) hu.2
  have sinU := Real.sin_pos_of_pos_of_lt_pi uu.1 uu.2
  have sinT := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have ratio : radial u^n/Real.sin u ≤ radial t^n/Real.sin t :=
    div_le_div₀ (pow_nonneg (radial_pos t).le _) (pow_le_pow_left₀ (radial_pos u).le P.le _) sinT sinCmp
  have mag : |(row n).eval (-r)| ≤ radial u^n/Real.sin u := by
    rw [←R,row_angle n uu,abs_div,abs_mul,abs_of_nonneg (pow_nonneg (radial_pos u).le _),abs_of_pos sinU]
    gcongr
    exact le_trans (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (pow_nonneg (radial_pos u).le _)) (by simp)
  have strict : |r*(row n).eval (-r)| < s*(radial t^n/Real.sin t) := by
    rw [abs_mul,abs_of_pos (show 0<r by linarith)]
    exact (mul_le_mul_of_nonneg_left (mag.trans ratio) (by linarith)).trans_lt
      (mul_lt_mul_of_pos_right rs (div_pos (pow_pos (radial_pos _) _) sinT))
  have dd := divided_real (row n) (x:=exterior s) (z:= -s) (w:= -r)
    (by change -s + -r = 1 + -s*r; linarith) (by change (-s)*(-r) = -(-s*r); ring)
  have m := row_middle n j hj
  have bound : (-1:ℝ)^j*(r*(row n).eval (-r)) < s*(radial t^n/Real.sin t) :=
    (le_abs_self _).trans_lt (by simpa [abs_mul] using strict)
  have e : (s-r)*((-1:ℝ)^j*(transform (row n)).eval (exterior s))=
      s*(radial t^n/Real.sin t)-(-1:ℝ)^j*(r*(row n).eval (-r)) := by
    change (-1:ℝ)^j*(row n).eval (-s)=radial t^n/Real.sin t at m
    linear_combination -(-1:ℝ)^j*dd+s*m
  apply pos_of_mul_pos_right (a:=s-r) _ (by linarith)
  rw [e]
  linarith

end SquaredDelannoy
end

section
namespace SquaredDelannoy
open Polynomial Complex Set
open scoped ComplexConjugate

theorem central_sign {n : ℕ} (c : Fin n→ℝ) {u : ℝ} (hu : u∈Ioo left right)
    {j : ℕ} (eq : phase c u=(j+1/2:ℝ)*Real.pi) :
    0<(-1:ℝ)^j*(transform (factors c)).eval (2*u-1) := by
  let z := arc u
  let p := factors c
  let v := (transform p).eval (2*u-1)
  let A := ‖z‖*∏ i, ‖z+(c i:ℂ)‖
  have hi := arc_im_pos hu
  have posN (b : ℝ) : 0<‖z+(b:ℂ)‖ := by
    rw [norm_pos_iff]
    intro h
    have := congrArg Complex.im h
    simp [z] at this
    linarith
  have AP : 0<A := mul_pos (by simpa using posN 0) (Finset.prod_pos fun i _ => posN (c i))
  have pol := factored_polar c hu
  change (A:ℂ)*Complex.exp ((phase c u:ℂ)*I) = z*valC p z at pol
  have val : valC (transform p) ((2*u-1:ℝ):ℂ) = (v:ℂ) := eval₂_at_apply ..
  have C : conj (z*valC p z)=conj z*valC p (conj z) := by simp [p,factors,valC,eval₂_finsetProd]
  obtain ⟨qs,qp⟩ := arc_quadratic (Ioo_subset_Icc_self hu)
  have dd := divided_difference p qs qp
  change (z-conj z)*valC (transform p) ((2*u-1:ℝ):ℂ)=z*valC p z-conj z*valC p (conj z) at dd
  rw [←C,←pol,val] at dd
  have im := congrArg Complex.im dd
  simp only [Complex.mul_im,Complex.sub_im,Complex.conj_im,Complex.ofReal_im,Complex.ofReal_re,
    zero_mul,mul_zero,zero_add,add_zero,sub_neg_eq_add] at im
  have sinval : (Complex.exp ((phase c u:ℂ)*I)).im=(-1:ℝ)^j := by
    rw [eq,Complex.exp_ofReal_mul_I]
    simp only [Complex.add_im,Complex.mul_I_im,Complex.cos_ofReal_im,Complex.sin_ofReal_re,zero_add]
    rw [add_mul,show (1/2:ℝ)*Real.pi=Real.pi/2 by ring,Real.sin_add_pi_div_two,Real.cos_nat_mul_pi]
    simp only [Complex.ofReal_im,Complex.ofReal_re,zero_add]
  rw [sinval] at im
  have one : ((-1:ℝ)^j)^2=1 := by rw [←pow_mul,Nat.mul_comm j 2,pow_mul]; simp
  have h : 0 < z.im*((-1:ℝ)^j*v) := by
    have E : z.im*((-1:ℝ)^j*v)=A := by
      linear_combination ((-1:ℝ)^j/2)*im + A*one
    simpa [E] using AP
  exact pos_of_mul_pos_right h hi.le

def interiorIndices {n : ℕ} (c : Fin n→ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i => c i < -left

def partialPhase {n : ℕ} (c : Fin n→ℝ) (u : ℝ) :=
  angle 0 u+∑ i∈interiorIndices c,angle (c i) u

theorem partial_le {n : ℕ} (c : Fin n→ℝ) (u : ℝ) : partialPhase c u≤phase c u := by
  unfold partialPhase phase
  apply add_le_add_right
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Real.arccos_nonneg _)

theorem continuous_strip {n : ℕ} (c : Fin n→ℝ) (pos : ∀ i,0≤c i) {a : ℝ} (h : left<a) :
    ContinuousOn (phase c) (Icc a right) := by
  have angleC (d : ℝ) (hd : 0≤d) : ContinuousOn (angle d) (Icc a right) := by
    apply Real.continuous_arccos.comp_continuousOn
    apply ContinuousOn.div (by fun_prop) (arc_cont.add continuous_const).norm.continuousOn
    intro u hu
    apply norm_ne_zero_iff.mpr
    change arc u+(d:ℂ) ≠ 0
    rcases eq_or_lt_of_le hu.2 with rfl|r
    · rw [arc_right,←Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.mpr (show right+d≠0 by linarith [right_pos])
    · intro eq
      have pos := arc_im_pos ⟨h.trans_le hu.1,r⟩
      have := congrArg Complex.im eq
      simp at this
      linarith
  exact (angleC 0 le_rfl).add (continuousOn_finsetSum _ fun i _ => angleC (c i) (pos i))

/-- Greatest hitting times order a finite set of successive phase levels. -/
theorem ordered_levels {m : ℕ} {a b : ℝ} (ab : a<b) (f : ℝ→ℝ) (cont : ContinuousOn f (Icc a b))
    (R : f b=0) (L : (m+1/2:ℝ)*Real.pi < f a) :
    ∃ t : Fin (m+1)→ℝ, StrictAnti t ∧ ∀ i, t i∈Ioo a b ∧ f (t i)=(i.val+1/2:ℝ)*Real.pi := by
  let v (i : Fin (m+1)) := (i.val+1/2:ℝ)*Real.pi
  have pos (i : Fin (m+1)) : 0<v i := by dsimp [v]; positivity
  have below (i : Fin (m+1)) : v i<f a := by
    have h : (i.val:ℝ)≤m := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    exact (mul_le_mul_of_nonneg_right (show (i.val:ℝ)+1/2 ≤ m+1/2 by linarith) Real.pi_pos.le).trans_lt L
  have last (i : Fin (m+1)) : ∃ u∈Ioo a b, f u=v i ∧
      ∀ w∈Icc a b, f w=v i → w≤u := by
    let F (x : Icc a b) := f x
    let S := F ⁻¹' {v i}
    have continuous : Continuous F := continuousOn_iff_continuous_restrict.mp cont
    have closed : IsClosed S := isClosed_singleton.preimage continuous
    have ex := intermediate_value_Ioo' ab.le cont (show v i ∈ Ioo (f b) (f a) by rw [R]; exact ⟨pos _,below _⟩)
    obtain ⟨u,uv,eq⟩ := ex
    have ne : S.Nonempty := ⟨⟨u,Ioo_subset_Icc_self uv⟩,eq⟩
    obtain ⟨w,hw,top⟩ := closed.isCompact.exists_isGreatest ne
    change f w.val=v i at hw
    have int : w.val∈Ioo a b := by
      refine ⟨lt_of_le_of_ne w.property.1 ?_,lt_of_le_of_ne w.property.2 ?_⟩
      · rintro e; rw [←e] at hw; linarith [below i]
      · rintro e; rw [e,R] at hw; linarith [pos i]
    exact ⟨w,int,hw,fun y hy ey => top (a:=⟨y,hy⟩) ey⟩
  choose t ti hit greatest using last
  refine ⟨t,?_,fun i => ⟨ti i,hit i⟩⟩
  intro i j ij
  have levels : v i<v j := by
    dsimp [v]; gcongr; exact_mod_cast ij
  have req : v i∈Ioo (f b) (f (t j)) := by rw [R,hit]; exact ⟨pos i,levels⟩
  obtain ⟨w,hw,eq⟩ := intermediate_value_Ioo' (ti j).2.le
    (cont.mono (Icc_subset_Icc_left (ti j).1.le)) req
  exact hw.1.trans_le (greatest i w ⟨(ti j).1.le.trans hw.1.le,hw.2.le⟩ eq)

theorem central_samples {n : ℕ} (c : Fin n→ℝ) (pos : ∀ i,0≤c i) :
    ∃ x : Fin ((interiorIndices c).card+1)→ℝ, StrictAnti x ∧
      (∀ i,x i ∈ Ioo (2*left-1) (2*right-1)) ∧
      ∀ i,0<(-1:ℝ)^i.val*(transform (factors c)).eval (x i) := by
  let m := (interiorIndices c).card
  have L0 : left+0<0 := by dsimp [left]; linarith [radius_pos]
  have R0 : 0<right+0 := by linarith [right_pos]
  have br (i : Fin n) : 0<right+c i := by linarith [right_pos,pos i]
  have bl (i) (hi : i∈interiorIndices c) : left+c i<0 := by
    have := (Finset.mem_filter.mp hi).2
    linarith
  have T : ContinuousOn (partialPhase c) (Icc left right) := (angle_cont 0 L0 R0).add
    (continuousOn_finsetSum _ fun i hi => angle_cont _ (bl i hi) (br i))
  have Le : partialPhase c left=(m+1:ℝ)*Real.pi := by
    dsimp [partialPhase,m]
    rw [angle_left _ L0,Finset.sum_congr rfl (fun i hi => angle_left _ (bl i hi))]
    simp; ring
  have Re : partialPhase c right=0 := by simp [partialPhase,angle_right _ R0,fun i => angle_right _ (br i)]
  have v : (m+3/4:ℝ)*Real.pi ∈ Ioo (partialPhase c right) (partialPhase c left) := by
    rw [Le,Re]; constructor <;> nlinarith [Real.pi_pos, show 0 ≤ (m:ℝ)*Real.pi by positivity]
  obtain ⟨a,ha,eq⟩ := intermediate_value_Ioo' left_lt_right.le T v
  have gt : (m+1/2:ℝ)*Real.pi < phase c a := by linarith [partial_le c a,Real.pi_pos]
  have finish : phase c right=0 := by simp [phase,angle_right _ R0,fun i => angle_right _ (br i)]
  obtain ⟨t,anti,prop⟩ := ordered_levels ha.2 _ (continuous_strip c pos ha.1) finish gt
  refine ⟨fun i => 2*t i-1,?_,?_,fun i => central_sign c ⟨ha.1.trans (prop i).1.1,(prop i).1.2⟩ (prop i).2⟩
  · intro i j ij; dsimp; linarith [anti ij]
  · intro i; dsimp; constructor <;> linarith [(prop i).1.1,(prop i).1.2,ha.1]

end SquaredDelannoy
end

section
namespace SquaredDelannoy

open Polynomial Set

def shifts (n : ℕ) (i : Fin n) := position (rootAngle n (i.val+1))

theorem outer_active {n j : ℕ} (high : (interiorIndices (shifts n)).card<j) (jn : j≤n) :
    -left<position (middleAngle n j) := by
  by_contra! bad
  have member (i : Fin j) : (⟨i.val,i.isLt.trans_le jn⟩ : Fin n)∈interiorIndices (shifts n) := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    have hr := rootAngle_mem (Nat.succ_pos i.val) (Nat.succ_le_of_lt (i.isLt.trans_le jn))
    have hm := middle_mem j n jn
    apply lt_of_lt_of_le (position_strict (Ioo_subset_Icc_self hr) (Ioo_subset_Icc_self hm) ?_) bad
    unfold rootAngle middleAngle
    gcongr
    have h : ((i.val+1:ℕ):ℝ)≤j := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    linarith
  let inc (i : Fin j) : ↥(interiorIndices (shifts n)) := ⟨_,member i⟩
  have inject : Function.Injective inc := by
    intro i l h
    exact Fin.ext (congrArg (fun x : ↥(interiorIndices (shifts n)) => x.val.val) h)
  have count := Fintype.card_le_of_injective inc inject
  simp only [Fintype.card_fin,Fintype.card_coe] at count
  omega

theorem signed_samples (n : ℕ) : ∃ x : Fin (n+1)→ℝ, StrictAnti x ∧
    (∀ i,x i<0) ∧ ∀ i,0<(-1:ℝ)^i.val*(transform (row n)).eval (x i) := by
  let c := shifts n
  let m := (interiorIndices c).card
  have rc : row n=factors c := row_factors n
  obtain ⟨central,anti,loc,sign⟩ := central_samples c (fun i => sq_nonneg _)
  let x (j : Fin (n+1)) := if hj : j.val≤m then central ⟨j.val,by omega⟩
    else exterior (position (middleAngle n j.val))
  have after (i : Fin (n+1)) (hi : ¬i.val≤m) := outer_active (show (interiorIndices (shifts n)).card < i.val from Nat.lt_of_not_ge hi)
    (Nat.le_of_lt_succ i.isLt)
  refine ⟨x,?_,?_,?_⟩
  · intro i j ij
    have ord : i.val<j.val := ij
    by_cases h : j.val≤m
    · have hi : i.val≤m := by omega
      simp only [x,dif_pos h,dif_pos hi]
      exact anti (show (⟨i.val,by omega⟩ : Fin (m+1)) < ⟨j.val,by omega⟩ from ij)
    · by_cases hi : i.val≤m
      · simp only [x,dif_neg h,dif_pos hi]
        exact (exterior_before (after _ h)).trans (loc _).1
      · simp only [x,dif_neg h,dif_neg hi]
        exact exterior_anti (after _ hi) (after _ h) (position_strict
          (Ioo_subset_Icc_self (middle_mem _ _ (Nat.le_of_lt_succ i.isLt)))
          (Ioo_subset_Icc_self (middle_mem _ _ (Nat.le_of_lt_succ j.isLt))) (middle_strict n ord))
  · intro i
    dsimp [x]
    split_ifs with h
    · exact (loc _).2.trans right_bound
    · exact (exterior_before (after _ h)).trans (by dsimp [left]; linarith [radius_pos])
  · intro i
    dsimp [x]
    split_ifs with h
    · rw [rc]; exact sign ⟨i.val,by omega⟩
    · exact outer_sign _ _ (Nat.le_of_lt_succ i.isLt) (after i h)

/-- The n-th row of the ordinary square has a factorization into
exactly n distinct negative linear roots. -/
theorem square_rows (n : ℕ) : ∃ r : Fin n→ℝ, StrictAnti r ∧ (∀ i,r i<0) ∧
    transform (row n) = ∏ i,(X-C (r i)) := by
  obtain ⟨x,anti,neg,signs⟩ := signed_samples n
  let p := transform (row n)
  have pair (i : Fin n) : ∃ w∈Ioo (x i.succ) (x i.castSucc), p.eval w=0 := by
    have A := signs i.castSucc
    have B := signs i.succ
    change 0<(-1:ℝ)^i.val*p.eval (x i.castSucc) at A
    change 0<(-1:ℝ)^(i.val+1)*p.eval (x i.succ) at B
    have C : p.eval (x i.castSucc)*p.eval (x i.succ)<0 := by
      have H := mul_pos A B
      have one : (-1:ℝ)^i.val*(-1:ℝ)^i.val=1 := by rw [←mul_pow]; simp
      rw [pow_succ] at H
      nlinarith only [H,show (-1:ℝ)^i.val*p.eval (x i.castSucc)*((-1:ℝ)^i.val*(-1)*p.eval (x i.succ)) =
        -(p.eval (x i.castSucc)*p.eval (x i.succ)) by linear_combination -p.eval (x i.castSucc)*p.eval (x i.succ)*one]
    have ix := (anti i.castSucc_lt_succ).le
    rcases mul_neg_iff.mp C with ⟨h,l⟩|⟨h,l⟩
    · exact intermediate_value_Ioo ix p.continuous.continuousOn ⟨l,h⟩
    · exact intermediate_value_Ioo' ix p.continuous.continuousOn ⟨h,l⟩
  choose r inside zero using pair
  have sorted : StrictAnti r := by
    intro i j ij
    have next : i.succ≤j.castSucc := by simpa [Fin.le_def] using ij
    exact (inside j).2.trans_le ((anti.antitone next).trans (inside i).1.le)
  refine ⟨r,sorted,fun i => (inside i).2.trans (neg _),?_⟩
  have ⟨degree,lead⟩ := transform_data (row n)
  exact exact_factorization p (lead.trans (row_data n).1.leadingCoeff) (degree.trans (row_data n).2)
    r sorted.injective zero

end SquaredDelannoy
end

section
namespace SquaredDelannoy
open Polynomial Finset

inductive Step where | east | north | diagonal
  deriving DecidableEq

def horizontal : List Step→ℕ
  | [] => 0
  | .east::w | .diagonal::w => horizontal w+1
  | .north::w => horizontal w

def vertical : List Step→ℕ
  | [] => 0
  | .north::w | .diagonal::w => vertical w+1
  | .east::w => vertical w

def prepend (s : Step) : List Step ↪ List Step :=
  ⟨(s::·),fun _ _ e => (List.cons.inj e).2⟩

@[simp] theorem prepend_apply (s : Step) (w : List Step) : prepend s w = s :: w := rfl

def routes : ℕ→Finset (List Step)
  | 0 => {[]}
  | 1 => {[.east],[.north]}
  | n+2 => ((routes (n+1)).map (prepend .east) ∪ (routes (n+1)).map (prepend .north)) ∪
      (routes n).map (prepend .diagonal)

theorem route_iff (n : ℕ) (w : List Step) :
    w∈routes n ↔ horizontal w+vertical w=n := by
  have proj {a b : Step} {w : List Step} {s : Finset (List Step)} :
      b::w∈s.map (prepend a) ↔ b=a ∧ w∈s := by
    simp [Finset.mem_map, and_comm, eq_comm]
  have grade_zero (v : List Step) : horizontal v+vertical v=0 ↔ v=[] := by
    cases v with
    | nil => simp [horizontal,vertical]
    | cons g v => cases g <;> simp [horizontal,vertical] <;> omega
  induction n using Nat.twoStepInduction generalizing w with
  | zero => simpa [routes] using (grade_zero w).symm
  | one =>
    cases w with
    | nil => simp [routes,horizontal,vertical]
    | cons a w =>
      have hw := grade_zero w
      cases a <;> simp [routes,horizontal,vertical,←hw] <;> omega
  | more n ih jh =>
    cases w with
    | nil => simp [routes,prepend,Finset.mem_map,horizontal,vertical]
    | cons s w => cases s <;> simp [routes,proj,horizontal,vertical,ih,jh] <;> omega

def pathCount (n k : ℕ) := ((routes n).filter (fun w => vertical w=k)).card

theorem pathCount_exact (n k : ℕ) (hk : k≤n) (w : List Step) :
    w∈(routes n).filter (fun w => vertical w=k) ↔ horizontal w=n-k ∧ vertical w=k := by
  rw [mem_filter,route_iff]
  omega

theorem route_polynomial (n : ℕ) : ∑ w∈routes n, (X:Poly)^vertical w=row n := by
  have sep (a b : Step) (h : a≠b) (S T : Finset (List Step)) :
      Disjoint (S.map (prepend a)) (T.map (prepend b)) := by
    apply disjoint_left.mpr
    intro v va vb
    obtain ⟨_,_,rfl⟩ := mem_map.mp va
    obtain ⟨_,_,e⟩ := mem_map.mp vb
    exact h (List.cons.inj e).1.symm
  induction n using Nat.twoStepInduction with
  | zero => simp [routes,vertical,row]
  | one => simp [routes,vertical,row,add_comm]
  | more n ih jh =>
    rw [routes,Finset.sum_union (Finset.disjoint_union_left.mpr ⟨sep _ _ (by decide) _ _,sep _ _ (by decide) _ _⟩),
      Finset.sum_union (sep _ _ (by decide) _ _)]
    simp only [Finset.sum_map,prepend_apply,vertical,pow_succ,←Finset.sum_mul,ih,jh,row]
    ring

theorem count_coeff (n k : ℕ) : (row n).coeff k = pathCount n k := by
  rw [←route_polynomial,finsetSum_coeff]
  simp [coeff_X_pow,pathCount,Finset.sum_ite,eq_comm]

theorem square_coeff (n k : ℕ) : (transform (row n)).coeff k =
    ∑ j∈Finset.range (n+1), (pathCount n j:ℝ)*pathCount j k := by
  rw [coeff_transform]
  have sub : (row n).support ⊆ Finset.range (n+1) := by
    intro j hj
    have h := le_natDegree_of_mem_supp _ hj
    rw [(row_data n).2] at h
    exact mem_range.mpr (by omega)
  have sum := Finset.sum_subset sub (f:=fun j => (row n).coeff j*(row j).coeff k)
    (fun j _ hj => by simp [notMem_support_iff.mp hj])
  simpa only [count_coeff] using sum

end SquaredDelannoy
end
