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
public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Image
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section

section
namespace SharpDelannoy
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

end SharpDelannoy
end

section
namespace SharpDelannoy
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

theorem phase_zero {n : ℕ} (c : Fin n→ℝ) {u : ℝ} (hu : u∈Ioo left right)
    {j : ℕ} (eq : phase c u=j*Real.pi) : (transform (factors c)).eval (2*u-1)=0 := by
  let z := arc u
  let p := factors c
  let amp : ℝ := ‖z‖ * ∏ i, ‖z+(c i:ℂ)‖
  have polar := factored_polar c hu
  change (amp:ℂ) * Complex.exp ((phase c u:ℂ)*I) = z*valC p z at polar
  have realval : z*valC p z=(amp*(-1:ℝ)^j : ℝ) := by
    rw [←polar,eq]
    push_cast
    rw [mul_assoc (j:ℂ),Complex.exp_nat_mul,Complex.exp_pi_mul_I]
  have conjval : conj (z*valC p z) = conj z*valC p (conj z) := by
    simp [p,factors,valC,eval₂_finset_prod]
  have eqval : z*valC p z=conj z*valC p (conj z) := by
    rw [←conjval,realval,Complex.conj_ofReal]
  have ⟨qs,qp⟩ := arc_quadratic (Ioo_subset_Icc_self hu)
  have dd := divided_difference p qs qp
  change (z-conj z)*valC (transform p) ((2*u-1:ℝ):ℂ)=_ at dd
  rw [eqval,sub_self] at dd
  have nz : z-conj z≠0 := by
    intro zz
    have := congrArg Complex.im zz
    simp at this
    have pos := arc_im_pos hu
    dsimp [z] at this
    linarith
  have value := (mul_eq_zero.mp dd).resolve_left nz
  change (transform p).eval₂ Complex.ofRealHom (Complex.ofRealHom (2*u-1))=0 at value
  rw [eval₂_at_apply] at value
  exact Complex.ofReal_eq_zero.mp value

theorem distinct_interior {n : ℕ} (c : Fin n→ℝ)
    (bounds : ∀ i, 0≤c i ∧ c i < -left) :
    ∃ r : Fin n→ℝ, Function.Injective r ∧
      (∀ i, r i∈Ioo (2*left-1) (2*right-1)) ∧ ∀ i, (transform (factors c)).eval (r i)=0 := by
  have lz : left+0<0 := by dsimp [left]; linarith [radius_pos]
  have rz : 0<right+0 := by linarith [right_pos]
  have bl (i : Fin n) : left+c i<0 := by linarith [(bounds i).2]
  have br (i : Fin n) : 0<right+c i := by linarith [(bounds i).1,right_pos]
  have cont : ContinuousOn (phase c) (Icc left right) := (angle_cont 0 lz rz).add
    (continuousOn_finset_sum _ (fun i _ => angle_cont _ (bl i) (br i)))
  have L : phase c left=((n:ℝ)+1)*Real.pi := by
    simp [phase,angle_left 0 lz,fun i => angle_left _ (bl i)]
    ring
  have R : phase c right=0 := by simp [phase,angle_right 0 rz,fun i => angle_right _ (br i)]
  have choose_angle (i : Fin n) : ∃ u∈Ioo left right, phase c u=(i.val+1:ℕ)*Real.pi := by
    apply intermediate_value_Ioo' left_lt_right.le cont
    rw [L,R]
    constructor
    · positivity
    · apply mul_lt_mul_of_pos_right _ Real.pi_pos
      exact_mod_cast Nat.succ_lt_succ i.isLt
  choose t ht hh using choose_angle
  refine ⟨fun i => 2*t i-1,?_,fun i => ⟨by linarith [(ht i).1],by linarith [(ht i).2]⟩,
    fun i => phase_zero c (ht i) (hh i)⟩
  intro i j eq
  change 2*t i-1=2*t j-1 at eq
  have e : t i=t j := by linarith
  have := (hh i).symm.trans ((congrArg (phase c) e).trans (hh j))
  apply Fin.ext
  exact_mod_cast (Nat.succ.inj (by exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero this))

end SharpDelannoy
end

section
namespace SharpDelannoy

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

theorem simple_negative {n : ℕ} (c : Fin n→ℝ) (bounds : ∀ i,0≤c i ∧ c i < -left) :
    ∃ r : Fin n→ℝ, Function.Injective r ∧ (∀ i,r i∈Set.Ioo (2*left-1) (2*right-1)) ∧
      transform (factors c)=∏ i, (X-C (r i)) := by
  obtain ⟨r,hr,loc,zeros⟩ := distinct_interior c bounds
  obtain ⟨degree,lead⟩ := transform_data (factors c)
  exact ⟨r,hr,loc,exact_factorization _ (lead.trans (factors_data c).1.leadingCoeff)
    (degree.trans (factors_data c).2) r hr zeros⟩

theorem eval_transform_factors {n : ℕ} (c : Fin n→ℝ) (x : ℝ) :
    (transform (factors c)).eval x = ∑ j ∈ range (n+1),
      (∑ S ∈ (univ : Finset (Fin n)).powersetCard (n-j), ∏ i∈S, c i)*(row j).eval x := by
  have sub : (factors c).support ⊆ range (n+1) := by
    intro j hj
    have h := le_natDegree_of_mem_supp j hj
    rw [(factors_data c).2] at h
    exact mem_range.mpr (by omega)
  change ((factors c).sum (fun j a => a • row j)).eval x = _
  rw [Polynomial.sum_eq_of_subset (fun j (a : ℝ) => a • row j) (fun _ => zero_smul _ _) sub, eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j hj
  have h : j ≤ (univ : Finset (Fin n)).card := by simpa using Nat.le_of_lt_succ (mem_range.mp hj)
  simp only [factors,Finset.prod_X_add_C_coeff _ _ h,card_univ,Fintype.card_fin,smul_eq_C_mul,
    eval_mul,eval_C]

/-- The admissible interval is closed at the critical left endpoint.
Compactness of the bounded root tuples keeps all roots real in the limit. -/
theorem closed_window {n : ℕ} (c : Fin n→ℝ) (bounds : ∀ i,0≤c i ∧ c i ≤ -left) :
    ∃ r : Fin n→ℝ, (∀ i,r i∈Set.Icc (2*left-1) (2*right-1)) ∧
      transform (factors c)=∏ i, (X-C (r i)) := by
  let K := Set.Icc (2*left-1) (2*right-1)
  let output (r : Fin n→K) (x : ℝ) := ∏ i, (x-(r i:ℝ))
  have compact : IsCompact (Set.range output) := by
    apply isCompact_range
    apply continuous_pi
    intro x
    exact continuous_finsetProd _ fun i _ => continuous_const.sub (continuous_subtype_val.comp (continuous_apply i))
  let path (t x : ℝ) := (transform (factors (fun i => t*c i))).eval x
  have path_cont : Continuous path := by
    apply continuous_pi
    intro x
    simp only [path,eval_transform_factors]
    fun_prop
  have closed : IsClosed {t | path t∈Set.range output} := compact.isClosed.preimage path_cont
  have membership (t : ℝ) (h : t∈Set.Ioo 0 1) : path t∈Set.range output := by
    have strict (i : Fin n) : 0≤t*c i ∧ t*c i < -left := by
      have maxPos : 0 < -left := by dsimp [left]; linarith [radius_pos]
      exact ⟨mul_nonneg h.1.le (bounds _).1, (mul_le_mul_of_nonneg_left (bounds i).2 h.1.le).trans_lt
        (by simpa using mul_lt_mul_of_pos_right h.2 maxPos)⟩
    obtain ⟨r,_,loc,eq⟩ := simple_negative _ strict
    refine ⟨fun i => ⟨r i,Ioo_subset_Icc_self (loc i)⟩,?_⟩
    ext x
    simp [path,output,eq,eval_prod]
  have inner : closure (Set.Ioo (0:ℝ) 1) ⊆ {t | path t∈Set.range output} :=
    closure_minimal (fun t ht => membership t ht) closed
  obtain ⟨r,hr⟩ := inner (show (1:ℝ) ∈ closure (Set.Ioo (0:ℝ) 1) by rw [closure_Ioo (by norm_num)]; simp)
  refine ⟨fun i => (r i:ℝ),fun i => (r i).property,?_⟩
  apply Polynomial.funext
  intro x
  simpa [path,output,eval_prod] using congrFun hr.symm x

end SharpDelannoy
end

section
namespace SharpDelannoy
open Complex Filter Polynomial
open scoped Topology

/-- A necessary condition for a real polynomial to split over the reals. -/
theorem vertical_bound {p : Poly} (hs : p.Splits) (x : ℝ) {a b : ℝ} (ha : 0≤a) (hab : a≤b) :
    ‖valC p ⟨x,a⟩‖ ≤ ‖valC p ⟨x,b⟩‖ := by
  have lin (v : ℝ) : ‖(⟨x,a⟩:ℂ)-v‖ ≤ ‖(⟨x,b⟩:ℂ)-v‖ := by
    simp only [Complex.norm_def,Complex.normSq_apply,sub_re,sub_im,ofReal_re,ofReal_im,sub_zero]
    apply Real.sqrt_le_sqrt
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (show 0≤b+a by linarith)]
  rw [hs.eq_prod_roots]
  simp only [valC,eval₂_mul,eval₂_C,norm_mul,eval₂_multiset_prod]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  generalize p.roots = r
  induction r using Multiset.induction_on with
  | empty => simp
  | cons v r ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons,eval₂_sub,eval₂_X,eval₂_C,norm_mul]
    exact mul_le_mul (lin v) ih (norm_nonneg _) (norm_nonneg _)

def discr (x : ℂ) := (1+x)^2+4*x
def upperRoot (x : ℂ) := (1+x+(discr x).sqrt)/2
def lowerRoot (x : ℂ) := (1+x-(discr x).sqrt)/2

theorem branches (x : ℂ) : upperRoot x+lowerRoot x=1+x ∧ upperRoot x*lowerRoot x= -x := by
  have sqr : ((discr x).sqrt)^2 = discr x := by
    rw [Complex.sqrt,←Complex.cpow_mul_nat]
    norm_num
  constructor
  · unfold upperRoot lowerRoot; ring
  · dsimp [upperRoot,lowerRoot]
    unfold discr at sqr ⊢
    linear_combination -sqr/4

/-- Vertical sampling on the inverse-degree scale. -/
def probe (x t : ℝ) (n : ℕ) : ℂ := (x:ℂ)+((t:ℂ)*I)/(n:ℂ)

theorem probe_lim (x t : ℝ) : Tendsto (probe x t) atTop (𝓝 (x:ℂ)) := by
  have h : Tendsto (fun n : ℕ => (1:ℂ)/(n:ℂ)) atTop (𝓝 0) :=
    by simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).ofReal
  unfold probe
  simpa [div_eq_mul_inv] using
    (tendsto_const_nhds (x := (x:ℂ))).add (tendsto_const_nhds (x := (t:ℂ)*I) |>.mul h)

theorem discr_base (c d : ℝ) (eq : d^2=c^2-2*c-1) :
    discr ((-2*c-1:ℝ):ℂ)=((2*d:ℝ):ℂ)^2 := by
  unfold discr
  push_cast
  have h : (d:ℂ)^2=(c:ℂ)^2-2*c-1 := by exact_mod_cast eq
  linear_combination -4*h

theorem roots_lim (c d t : ℝ) (hd : 0<d) (eq : d^2=c^2-2*c-1) :
    Tendsto (fun n => upperRoot (probe (-2*c-1) t n)) atTop (𝓝 ((-c+d:ℝ):ℂ)) ∧
    Tendsto (fun n => lowerRoot (probe (-2*c-1) t n)) atTop (𝓝 ((-c-d:ℝ):ℂ)) := by
  have D : Tendsto (fun n => discr (probe (-2*c-1) t n)) atTop (𝓝 (((2*d:ℝ):ℂ)^2)) := by
    rw [←discr_base c d eq]
    exact (show Continuous discr by unfold discr; fun_prop).continuousAt.tendsto.comp (probe_lim _ _)
  have sqrtLim : Tendsto (fun n => (discr (probe (-2*c-1) t n)).sqrt) atTop (𝓝 ((2*d:ℝ):ℂ)) := by
    have pr : 0 ≤ (((2*d:ℝ):ℂ)^2).re := by rw [←Complex.ofReal_pow,Complex.ofReal_re]; positivity
    have e : (((2*d:ℝ):ℂ)^2).sqrt=((2*d:ℝ):ℂ) := by
      rw [←Complex.ofReal_pow,Complex.sqrt_of_nonneg (by exact_mod_cast sq_nonneg (2*d))]
      rw [Complex.ofReal_re,Real.sqrt_sq (by positivity : 0≤2*d)]
    rw [←e]
    exact (Complex.continuousAt_sqrt (Or.inl pr)).tendsto.comp D
  have base := (tendsto_const_nhds (x := (1:ℂ))).add (probe_lim (-2*c-1) t)
  constructor
  · have e : (1+((-2*c-1:ℝ):ℂ)+((2*d:ℝ):ℂ))/2=((-c+d:ℝ):ℂ) := by push_cast; ring
    rw [←e]; exact (base.add sqrtLim).div_const 2
  · have e : (1+((-2*c-1:ℝ):ℂ)-((2*d:ℝ):ℂ))/2=((-c-d:ℝ):ℂ) := by push_cast; ring
    rw [←e]; exact (base.sub sqrtLim).div_const 2

/-- First-order asymptotics for either root, obtained by subtracting its
quadratic equation at the sample and at the real center. -/
theorem branch_power {base t c r s : ℝ} {f : ℕ→ℂ}
    (flim : Tendsto f atTop (𝓝 (r:ℂ))) (sum : r+s=1+base) (prod : r*s= -base)
    (distinct : r≠s) (nz : r+c≠0)
    (quad : ∀ n,(f n)^2=(1+probe base t n)*f n+probe base t n) :
    Tendsto (fun n => ((f n+c)/(r+c:ℂ))^n) atTop
      (𝓝 (Complex.exp ((t:ℂ)*I*((r:ℂ)+1)/(((r:ℂ)-s)*(r+c))))) := by
  let g (n : ℕ) := (f n-(r:ℂ))/(r+c)
  have nr : (r:ℂ)+(c:ℂ)≠0 := by exact_mod_cast nz
  have ds : (r:ℂ)-(s:ℂ)≠0 := by exact_mod_cast sub_ne_zero.mpr distinct
  have ss : (r:ℂ)+s=1+(base:ℂ) := by exact_mod_cast sum
  have pp : (r:ℂ)*s= -(base:ℂ) := by exact_mod_cast prod
  have eq (n : ℕ) : (f n-(r:ℂ))*(f n-(s:ℂ))=((t:ℂ)*I/n)*(f n+1) := by
    have q := quad n
    unfold probe at q
    linear_combination q-(f n)*ss+pp
  have lim := ((tendsto_const_nhds (x := (t:ℂ)*I)).mul (flim.add_const 1)).div
    ((flim.sub_const (s:ℂ)).mul_const ((r:ℂ)+c)) (mul_ne_zero ds nr)
  have gh : Tendsto (fun n : ℕ => (n:ℂ)*g n) atTop
      (𝓝 ((t:ℂ)*I*((r:ℂ)+1)/(((r:ℂ)-s)*(r+c)))) := by
    apply lim.congr'
    filter_upwards [eventually_ne_atTop (0:ℕ),(flim.sub_const (s:ℂ)).eventually_ne ds] with n hn hh
    have hn' : (n:ℂ)≠0 := by exact_mod_cast hn
    have e := eq n
    dsimp [g] at hh ⊢
    field_simp [nr,hh,hn'] at e ⊢
    linear_combination -e
  apply (Complex.tendsto_one_add_pow_exp_of_tendsto gh).congr
  intro n
  dsimp [g]
  congr 1
  field_simp
  ring

end SharpDelannoy
end

section
namespace SharpDelannoy
open Complex Filter Polynomial
open scoped Topology

def binomialImage (c : ℝ) (n : ℕ) := transform ((X+C c)^n)

def oscillation (c d e t : ℝ) (n : ℕ) : ℂ :=
  let x := probe (-2*c-1) t n
  let z := upperRoot x
  let w := lowerRoot x
  (z*((z+c)/d)^n-e*w*((w+c)/(-d))^n)/(z-w)

def frequency (r s c : ℝ) : ℝ := (r+1)/((r-s)*(r+c))

def amplitude (r s e α β t : ℝ) : ℂ :=
  (r*Complex.exp (((t*α:ℝ):ℂ)*I)-e*s*Complex.exp (((t*β:ℝ):ℂ)*I))/(r-s:ℂ)

theorem oscillation_lim (c d e t : ℝ) (hd : 0<d) (eq : d^2=c^2-2*c-1) :
    let r := -c+d
    let s := -c-d
    Tendsto (oscillation c d e t) atTop (𝓝 (amplitude r s e (frequency r s c) (frequency s r c) t)) := by
  dsimp only
  let r := -c+d
  let s := -c-d
  let x := probe (-2*c-1) t
  let z (n : ℕ) := upperRoot (x n)
  let w (n : ℕ) := lowerRoot (x n)
  have ⟨uz,uw⟩ := roots_lim c d t hd eq
  have sep : r≠s := by dsimp [r,s]; linarith
  have sum : r+s=1+(-2*c-1) := by dsimp [r,s]; ring
  have prod : r*s= -(-2*c-1) := by dsimp [r,s]; nlinarith [eq]
  have quad (n : ℕ) := branches (x n)
  have qz (n : ℕ) : (z n)^2=(1+x n)*z n+x n := by
    have ⟨a,b⟩ := quad n
    dsimp [z,w]
    linear_combination upperRoot (x n)*a-b
  have qw (n : ℕ) : (w n)^2=(1+x n)*w n+x n := by
    have ⟨a,b⟩ := quad n
    dsimp [z,w]
    linear_combination lowerRoot (x n)*a-b
  have rd : r+c=d := by dsimp [r]; ring
  have sd : s+c= -d := by dsimp [s]; ring
  have h1 := branch_power (r:=r) (s:=s) (c:=c) (f:=z) uz sum prod sep (rd ▸ hd.ne') qz
  have h2 := branch_power (r:=s) (s:=r) (c:=c) (f:=w) uw (by rwa [add_comm]) (by rwa [mul_comm])
    sep.symm (sd ▸ neg_ne_zero.mpr hd.ne') qw
  have nr : (r:ℂ)-(s:ℂ)≠0 := by exact_mod_cast sub_ne_zero.mpr sep
  have limits := ((uz.mul h1).sub ((tendsto_const_nhds (x := (e:ℂ))).mul uw |>.mul h2)).div (uz.sub uw) nr
  have crd : (r:ℂ)+c=d := by exact_mod_cast rd
  have csd : (s:ℂ)+c= -d := by exact_mod_cast sd
  simp only [crd,csd] at limits
  convert limits using 1
  · rfl
  · dsimp [amplitude,frequency]; push_cast
    congr 5 <;> dsimp [r,s] <;> push_cast <;> ring

theorem scaled_image (c d e t : ℝ) (n : ℕ) (sign : (-1:ℝ)^n=e)
    (nz : upperRoot (probe (-2*c-1) t n) ≠ lowerRoot (probe (-2*c-1) t n)) :
    oscillation c d e t n = valC (binomialImage c n) (probe (-2*c-1) t n)/(d:ℂ)^n := by
  let x := probe (-2*c-1) t n
  let z := upperRoot x
  let w := lowerRoot x
  obtain ⟨add,mul⟩ := branches x
  have h := divided_difference ((X+C c)^n) add mul
  change (z-w)*valC (binomialImage c n) x = _ at h
  simp only [valC,eval₂_pow,eval₂_add,eval₂_C,eval₂_X,Complex.ofRealHom_eq_coe] at h
  change (z*((z+c)/d)^n-e*w*((w+c)/(-d))^n)/(z-w) = _
  have ep : (-1:ℂ)^n=e := by exact_mod_cast sign
  have ez : (e:ℂ) ≠ 0 := ep ▸ pow_ne_zero _ (by norm_num)
  have pow : (-(d:ℂ))^n=(e:ℂ)*(d:ℂ)^n := by simpa [←mul_pow] using congrArg (· * (d:ℂ)^n) ep
  rw [div_pow,div_pow,pow]
  change (z*((z+c)^n/(d:ℂ)^n)-e*w*((w+c)^n/(e*(d:ℂ)^n)))/(z-w) =
    (valC (binomialImage c n) x)/(d:ℂ)^n
  have h' : (z-w)*valC (binomialImage c n) x=z*(z+c)^n-w*(w+c)^n := h
  by_cases zero : (d:ℂ)^n=0
  · simp [zero]
  apply (div_eq_iff (show z-w≠0 from sub_ne_zero.mpr nz)).2
  calc
    _ = (z*(z+c)^n-w*(w+c)^n)/(d:ℂ)^n := by field_simp [ez,zero]
    _ = _ := by rw [←h']; ring

theorem oscillation_monotone (c d e : ℝ) (hd : 0<d) (eq : d^2=c^2-2*c-1)
    (freq : ∃ᶠ n : ℕ in atTop, (binomialImage c n).Splits ∧ (-1:ℝ)^n=e)
    {a b : ℝ} (ha : 0≤a) (hab : a≤b) :
    let r := -c+d
    let s := -c-d
    ‖amplitude r s e (frequency r s c) (frequency s r c) a‖ ≤
      ‖amplitude r s e (frequency r s c) (frequency s r c) b‖ := by
  apply le_of_tendsto_of_tendsto_of_frequently (oscillation_lim c d e a hd eq).norm
    (oscillation_lim c d e b hd eq).norm
  have distinct : ((-c+d:ℝ):ℂ) ≠ ((-c-d:ℝ):ℂ) := by exact_mod_cast (show -c+d ≠ -c-d by linarith)
  have eventually_sep (t : ℝ) : ∀ᶠ n : ℕ in atTop,
      upperRoot (probe (-2*c-1) t n) ≠ lowerRoot (probe (-2*c-1) t n) := by
    obtain ⟨a,b⟩ := roots_lim c d t hd eq
    apply ((a.sub b).eventually_ne (sub_ne_zero.mpr distinct)).mono
    intro n hn
    exact sub_ne_zero.mp hn
  apply (freq.and_eventually ((eventually_sep a).and (eventually_sep b))).mono
  rintro n ⟨⟨hs,par⟩,ena,enb⟩
  rw [scaled_image _ _ _ _ _ par ena,scaled_image _ _ _ _ _ par enb,norm_div,norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  have form (t : ℝ) : probe (-2*c-1) t n=⟨-2*c-1,t/n⟩ := by
    have form' : probe (-2*c-1) t n = ((-2*c-1:ℝ):ℂ)+((t/(n:ℝ):ℝ):ℂ)*I := by
      unfold probe; push_cast; ring
    rw [form']
    apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.mul_I_re,Complex.mul_I_im,neg_zero,add_zero,zero_add]
  rw [form,form]
  exact vertical_bound hs _ (div_nonneg ha (Nat.cast_nonneg _)) (div_le_div_of_nonneg_right hab (Nat.cast_nonneg _))

end SharpDelannoy
end

section
namespace SharpDelannoy

open Complex Filter Polynomial Finset
open scoped Topology

theorem mode_norm (r s e α β t q : ℝ)
    (phaseDiff : Complex.exp (((t*(α-β):ℝ):ℂ)*I) = q) :
    ‖amplitude r s e α β t‖ = |r*q-e*s| / |r-s| := by
  have add : (((t*α:ℝ):ℂ)*I) = (((t*(α-β):ℝ):ℂ)*I)+(((t*β:ℝ):ℂ)*I) := by push_cast; ring
  rw [amplitude,add,Complex.exp_add,phaseDiff]
  have fac (F : ℂ) : (r:ℂ)*(q*F)-e*s*F = ((r*q-e*s:ℝ):ℂ)*F := by push_cast; ring
  rw [fac,norm_div,norm_mul,Complex.norm_exp]
  simp [←Complex.ofReal_sub,Real.norm_eq_abs]

/-- Above the threshold, even and odd degree both violate the
vertical modulus inequality for real-rooted polynomials. -/
theorem eventually_nonreal (c : ℝ) (hc : 1+radius<c) :
    ∀ᶠ n : ℕ in atTop, ¬(binomialImage c n).Splits := by
  let d := Real.sqrt (c^2-2*c-1)
  have rad : 0 < c^2-2*c-1 := by
    nlinarith [radius_sq,radius_pos,mul_pos (show 0<c-1-radius by linarith) (show 0<c-1+radius by linarith [radius_pos])]
  have hp : 0<d := Real.sqrt_pos.mpr rad
  have hs : d^2=c^2-2*c-1 := Real.sq_sqrt rad.le
  let r := -c+d
  let s := -c-d
  have rneg : r<0 := by dsimp [r]; nlinarith [hs,hp,radius_pos]
  have sneg : s<0 := by dsimp [s]; linarith [radius_pos]
  have rs : r-s ≠ 0 := by dsimp [r,s]; linarith
  let α := frequency r s c
  let β := frequency s r c
  have alpha : α-β=1/d := by
    dsimp [α,β,frequency,r,s]
    ring_nf
    field_simp
  have fail (e : ℝ) (hne : e≠0) :
      ¬(∃ᶠ n : ℕ in atTop, (binomialImage c n).Splits ∧ (-1:ℝ)^n=e) := by
    intro often
    let t:=Real.pi*d
    have tp : 0<t := mul_pos Real.pi_pos hp
    have h1 := oscillation_monotone c d e hp hs often (a:=0) le_rfl tp.le
    have h2 := oscillation_monotone c d e hp hs often (a:=t) tp.le (show t≤2*t by linarith)
    change ‖amplitude r s e α β 0‖≤‖amplitude r s e α β t‖ at h1
    change ‖amplitude r s e α β t‖≤‖amplitude r s e α β (2*t)‖ at h2
    have tp1 : t*(α-β)=Real.pi := by rw [alpha]; dsimp [t]; field_simp
    have tp2 : (2*t)*(α-β)=2*Real.pi := by rw [mul_assoc,tp1]
    have p0 : Complex.exp (((0*(α-β):ℝ):ℂ)*I)=(1:ℝ) := by simp
    have p1 : Complex.exp (((t*(α-β):ℝ):ℂ)*I)=(-1:ℝ) := by simp [tp1,Complex.exp_pi_mul_I]
    have p2 : Complex.exp ((((2*t)*(α-β):ℝ):ℂ)*I)=(1:ℝ) := by simp [tp2,Complex.exp_two_pi_mul_I]
    rw [mode_norm _ _ _ _ _ _ _ p0,mode_norm _ _ _ _ _ _ _ p1] at h1
    rw [mode_norm _ _ _ _ _ _ _ p1,mode_norm _ _ _ _ _ _ _ p2] at h2
    have absEq := (div_left_inj' (abs_ne_zero.mpr rs)).mp (le_antisymm h1 h2)
    have z := congrArg (fun x : ℝ => x^2) absEq
    simp only [sq_abs,mul_one,mul_neg_one] at z
    have product : r*e*s=0 := by linarith only [show 4*(r*e*s)=0 by linear_combination -z]
    exact (mul_ne_zero (mul_ne_zero rneg.ne hne) sneg.ne) product
  have pos := not_frequently.mp (fail 1 one_ne_zero)
  have neg := not_frequently.mp (fail (-1) (by norm_num))
  filter_upwards [pos,neg] with n h₁ h₂ hn
  rcases neg_one_pow_eq_or ℝ n with e|e
  · exact h₁ ⟨hn,e⟩
  · exact h₂ ⟨hn,e⟩

/-- Polynomial form of the hypothesis that all complex roots lie in [-C,0]. -/
def InWindow (cap : ℝ) (p : Poly) : Prop :=
  p.Splits ∧ ∀ x∈p.roots, -cap ≤ x ∧ x ≤ 0

theorem original_factors {cap : ℝ} {p : Poly} (hp : InWindow cap p) :
    ∃ (n : ℕ) (c : Fin n→ℝ), (∀ i,0≤c i ∧ c i≤cap) ∧ p=C p.leadingCoeff * factors c := by
  classical
  let L := p.roots.toList
  let c (i : Fin L.length) := -L[i.val]
  refine ⟨_,c,?_,?_⟩
  · intro i
    have hz : L[i.val] ∈ p.roots := Multiset.mem_toList.mp (List.getElem_mem (l := L) i.isLt)
    have h := hp.2 _ hz
    dsimp [c]
    constructor <;> linarith
  · refine hp.1.eq_prod_roots.trans (congrArg (C p.leadingCoeff * ·) ?_)
    change _=∏ i : Fin L.length, (X+C (-L[i.val]))
    simp only [map_neg,←sub_eq_add_neg,←List.prod_ofFn]
    rw [List.ofFn_getElem_eq_map L (fun x : ℝ => (X:Poly)-C x)]
    conv_lhs => rw [←p.roots.coe_toList]
    rfl

theorem preservation_iff (cap : ℝ) (hc : 0≤cap) :
    (∀ p : Poly, InWindow cap p → (transform p).Splits) ↔ cap≤1+radius := by
  constructor
  · contrapose!
    intro above
    obtain ⟨n,bad⟩ := (eventually_nonreal cap above).exists
    refine ⟨(X+C cap)^n,⟨(Splits.X_add_C cap).pow n,?_⟩,bad⟩
    intro x hx
    have h := (mem_roots (pow_ne_zero n (monic_X_add_C cap).ne_zero)).mp hx
    have hn : n≠0 := by rintro rfl; simp at hx
    have ev : (x+cap)^n=0 := by simpa [IsRoot.def] using h
    have := pow_eq_zero_iff hn |>.mp ev
    constructor <;> linarith
  · intro small p hp
    obtain ⟨n,c,hc',eq⟩ := original_factors hp
    obtain ⟨r,_,e⟩ := closed_window c (fun i => ⟨(hc' i).1,(hc' i).2.trans (by dsimp [left]; linarith)⟩)
    rw [eq,←smul_eq_C_mul,map_smul,e,smul_eq_C_mul]
    exact (Splits.prod (fun i _ => Splits.X_sub_C (r i))).C_mul _

/-- Every positive-degree input in a strictly smaller window has all transformed
roots simple and negative, with the leading coefficient carried along. -/
theorem strict_polynomial {cap : ℝ} {p : Poly} (hp : InWindow cap p)
    (degree : 0<p.natDegree) (strict : cap<1+radius) :
    ∃ r : Fin p.natDegree→ℝ, Function.Injective r ∧ (∀ i,r i<0) ∧
      transform p=C p.leadingCoeff*∏ i,(X-C (r i)) := by
  obtain ⟨n,c,bounds,factor⟩ := original_factors hp
  have nz := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt degree)
  have dn : p.natDegree=n := by
    calc
      _ = (C p.leadingCoeff*factors c).natDegree := congrArg natDegree factor
      _ = n := by rw [natDegree_C_mul nz,(factors_data c).2]
  obtain ⟨r,inj,loc,eq⟩ := simple_negative c (fun i => ⟨(bounds i).1,
    (bounds i).2.trans_lt (by dsimp [left]; linarith)⟩)
  subst n
  refine ⟨r,inj,fun i => (loc i).2.trans right_bound,?_⟩
  calc
    transform p = transform (C p.leadingCoeff*factors c) := congrArg transform factor
    _ = _ := by rw [←smul_eq_C_mul,map_smul,eq,smul_eq_C_mul]

end SharpDelannoy
end

section
namespace SharpDelannoy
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

end SharpDelannoy
end
