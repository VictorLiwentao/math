module

public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section
noncomputable section

section
namespace Overwide
open Matrix Finset
open scoped BigOperators Matrix.Norms.Elementwise

abbrev Rect (n m : ℕ) := Matrix (Fin n) (Fin m) ℝ
abbrev Ix (n m : ℕ) := Fin n ⊕ Fin m
abbrev State (n m : ℕ) := Matrix (Ix n m) (Ix n m) ℝ
abbrev Factor (n m r : ℕ) := Matrix (Ix n m) (Fin r) ℝ

def gram {n m r : ℕ} (T : Factor n m r) : State n m := T*T.transpose
def stack {n m r : ℕ} (U : Rect n r) (V : Rect m r) : Factor n m r := fun i => Sum.elim U V i
def product {n m : ℕ} (H : State n m) : Rect n m := H.toBlocks₁₂
def metric {n m : ℕ} (H : State n m) (A : Rect n m) := H.toBlocks₁₁*A+A*H.toBlocks₂₂
def boost {n m : ℕ} (A : Rect n m) : State n m := fromBlocks 0 A A.transpose 0
def J (n m : ℕ) : State n m := fromBlocks 1 0 0 (-1)
def vel {n m : ℕ} (K H : State n m) := K*H+H*K.transpose
def horizontal {n m : ℕ} (A : Rect n m) (H : State n m) := vel (boost A) H
def relativeTrace {n m : ℕ} (H : State n m) := H.toBlocks₁₁.trace-H.toBlocks₂₂.trace

def lie {n m : ℕ} : Submodule ℝ (State n m) where
  carrier := {K | K.transpose*J n m+J n m*K=0}
  zero_mem' := by simp
  add_mem' := by
    intro K L hk hl
    change _=0 at hk hl ⊢
    rw [Matrix.transpose_add,add_mul,mul_add]
    rw [add_add_add_comm,hk,hl,add_zero]
  smul_mem' := by
    intro a K hk
    change _=0 at hk ⊢
    rw [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,←smul_add,hk,smul_zero]

def action {n m : ℕ} (H : State n m) : State n m →ₗ[ℝ] State n m where
  toFun K := vel K H
  map_add' K L := by simp [vel,add_mul,mul_add,add_add_add_comm]
  map_smul' a K := by simp [vel,smul_add]

def boosts {n m : ℕ} : Rect n m →ₗ[ℝ] State n m where
  toFun := boost
  map_add' A B := by ext i j;cases i <;> cases j <;> simp [boost,fromBlocks]
  map_smul' a A := by ext i j;cases i <;> cases j <;> simp [boost,fromBlocks,Matrix.smul_apply]

def horizMap {n m : ℕ} (H : State n m) : Rect n m →ₗ[ℝ] State n m := (action H).comp boosts
def tangent {n m : ℕ} (H : State n m) := lie.map (action H)
def testedRank {n m : ℕ} (H : State n m) := Module.finrank ℝ (tangent H)

theorem blocks_gram {n m r : ℕ} (U : Rect n r) (V : Rect m r) :
    gram (stack U V)=fromBlocks (U*U.transpose) (U*V.transpose) (V*U.transpose) (V*V.transpose) := by
  ext i j;cases i <;> cases j <;> rfl

theorem boost_transpose {n m : ℕ} (A : Rect n m) : (boost A).transpose=boost A := by
  simp [boost,Matrix.fromBlocks_transpose]

theorem boost_mem {n m : ℕ} (A : Rect n m) : boost A∈lie := by
  change (boost A).transpose*J n m+J n m*boost A=0
  rw [boost_transpose];unfold boost J
  simp only [fromBlocks_multiply,one_mul,mul_one,mul_neg,neg_mul,mul_zero,zero_mul,add_zero,zero_add]
  ext i j;cases i <;> cases j <;> simp [fromBlocks]

theorem horiz_le {n m : ℕ} (H : State n m) : (horizMap H).range≤tangent H := by
  rintro _ ⟨A,rfl⟩;exact ⟨boost A,boost_mem A,rfl⟩

theorem metric_horizontal {n m : ℕ} (A : Rect n m) (H : State n m) :
    product (horizontal A H)=metric H A := by
  rw [←fromBlocks_toBlocks H]
  unfold horizontal vel
  rw [boost_transpose]
  ext i j;simp [boost,product,metric,fromBlocks_multiply,add_comm,Matrix.toBlocks₁₂]

theorem action_bracket {n m : ℕ} (K L H : State n m) :
    vel K (vel L H)-vel L (vel K H)=vel (K*L-L*K) H := by
  unfold vel;rw [Matrix.transpose_sub,Matrix.transpose_mul,Matrix.transpose_mul];noncomm_ring

theorem trace_gram {n m r : ℕ} (T : Factor n m r) : (gram T).transpose=gram T := by
  simp [gram,Matrix.transpose_mul]

theorem observed_gram {n m : ℕ} [NeZero n] [NeZero m] {H K : State n m}
    (sH : H.transpose=H) (sK : K.transpose=K) (p : product H=product K)
    (operator : ∀ A : Rect n m,metric H A=metric K A) (tr : relativeTrace H=relativeTrace K) : H=K := by
  let P := H.toBlocks₁₁-K.toBlocks₁₁
  let Q := H.toBlocks₂₂-K.toBlocks₂₂
  have zero (A : Rect n m) : P*A+A*Q=0 := by
    unfold P Q;rw [Matrix.sub_mul,Matrix.mul_sub]
    have h := operator A;unfold metric at h
    calc
      _ = (H.toBlocks₁₁*A+A*H.toBlocks₂₂)-(K.toBlocks₁₁*A+A*K.toBlocks₂₂) := by abel
      _ = _ := sub_eq_zero.mpr h
  have pa (i k : Fin n) (ne : i≠k) :
      P i k=0 := by
    let j : Fin m := 0
    have e := congrArg (fun X : Rect n m => X i j) (zero (single k j 1))
    simpa [Matrix.mul_single_apply_same,Matrix.single_mul_apply_of_ne _ _ _ _ _ ne,
      j] using e
  have qb (j l : Fin m) (ne : j≠l) : Q j l=0 := by
    let i : Fin n := 0
    have e := congrArg (fun X : Rect n m => X i l) (zero (single i j 1))
    simpa [Matrix.single_mul_apply_same,Matrix.mul_single_apply_of_ne _ _ _ _ _ ne.symm,
      i] using e
  have diag (i : Fin n) (j : Fin m) : P i i+Q j j=0 := by
    have e := congrArg (fun X : Rect n m => X i j) (zero (single i j 1))
    simpa using e
  let c := P 0 0
  have pdiag (i : Fin n) : P i i=c := by linarith [diag i 0,diag 0 0]
  have qdiag (j : Fin m) : Q j j= -c := by linarith [diag 0 j]
  have t : P.trace-Q.trace=0 := by unfold P Q relativeTrace at *;rw [trace_sub,trace_sub];linarith
  simp only [Matrix.trace,Matrix.diag_apply,pdiag,qdiag,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at t
  have nn : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have mm : (0:ℝ)<m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have c0 : c=0 := (mul_eq_zero.mp (show ((n:ℝ)+m)*c=0 by linarith)).resolve_left (by positivity)
  have heq : H.toBlocks₁₁=K.toBlocks₁₁ := by
    apply sub_eq_zero.mp;ext i k
    change P i k=0
    by_cases eq : i=k
    · subst k;rw [pdiag,c0]
    · exact pa _ _ eq
  have keq : H.toBlocks₂₂=K.toBlocks₂₂ := by
    apply sub_eq_zero.mp;ext j l
    change Q j l=0
    by_cases eq : j=l
    · subst l;rw [qdiag,c0,neg_zero]
    · exact qb _ _ eq
  ext i j;cases i with
  | inl i => cases j with
    | inl j => exact congrFun (congrFun heq i) j
    | inr j => exact congrFun (congrFun p i) j
  | inr i => cases j with
    | inl j =>
      have h := congrFun (congrFun sH (Sum.inl j)) (Sum.inr i)
      have k := congrFun (congrFun sK (Sum.inl j)) (Sum.inr i)
      exact h.trans ((congrFun (congrFun p j) i).trans k.symm)
    | inr j => exact congrFun (congrFun keq i) j

end Overwide
end

section
namespace Overwide
open Matrix Finset
open scoped BigOperators Matrix.Norms.Elementwise

def dot {n m : ℕ} (A B : Rect n m) := (A.transpose*B).trace

theorem dot_sum {n m : ℕ} (A B : Rect n m) : dot A B=∑ i,∑ j,A i j*B i j := by
  unfold dot Matrix.trace
  simp only [Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply];exact sum_comm

theorem dot_positive {n m : ℕ} (A : Rect n m) : 0≤dot A A := by
  rw [dot_sum];exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_self_nonneg _

theorem dot_definite {n m : ℕ} (A : Rect n m) (e : dot A A=0) : A=0 := by
  rw [dot_sum] at e;ext i j
  have row := single_le_sum (fun j (_ : j∈univ) => mul_self_nonneg (A i j)) (mem_univ j)
  have all := single_le_sum (fun i (_ : i∈univ) => sum_nonneg fun j (_ : j∈univ) => mul_self_nonneg (A i j)) (mem_univ i)
  have h := row.trans (all.trans_eq e)
  change A i j=0
  nlinarith [sq_nonneg (A i j)]

theorem metric_sum_squares {n m r : ℕ} (U : Rect n r) (V : Rect m r) (A : Rect n m) :
    dot A (metric (gram (stack U V)) A)=dot (U.transpose*A) (U.transpose*A)+dot (A*V) (A*V) := by
  rw [blocks_gram]
  simp only [metric,toBlocks_fromBlocks₁₁,toBlocks_fromBlocks₂₂,dot,Matrix.mul_add,Matrix.trace_add,
    Matrix.transpose_mul,Matrix.transpose_transpose]
  congr 1
  · congr 1;simp only [Matrix.mul_assoc]
  · have eq := Matrix.trace_mul_comm ((A.transpose*A)*V) V.transpose
    calc
      _ = (((A.transpose*A)*V)*V.transpose).trace := by congr 1;simp only [Matrix.mul_assoc]
      _ = _ := eq
      _ = _ := by congr 1;simp only [Matrix.mul_assoc]

theorem left_injective {n m r : ℕ} (U : Rect n r) (full : LinearIndependent ℝ U)
    (A : Rect n m) (zero : U.transpose*A=0) : A=0 := by
  ext i j
  apply (Fintype.linearIndependent_iff.mp full (fun k => A k j) _ i)
  funext l
  have h := congrArg (fun B : Rect r m => B l j) zero
  simpa [Matrix.mul_apply,Finset.sum_apply,mul_comm] using h

def metricLin {n m : ℕ} (H : State n m) : Rect n m →ₗ[ℝ] Rect n m where
  toFun := metric H
  map_add' A B := by simp [metric,Matrix.add_mul,Matrix.mul_add,add_add_add_comm]
  map_smul' c A := by simp [metric,smul_add]

theorem metric_inj {n m r : ℕ} (U : Rect n r) (V : Rect m r) (full : LinearIndependent ℝ U) :
    Function.Injective (metricLin (gram (stack U V))) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.2
  intro A zero
  change metric (gram (stack U V)) A=0 at zero
  have e := metric_sum_squares U V A
  rw [zero,show dot A 0=0 by simp [dot]] at e
  exact left_injective U full A (dot_definite _ (le_antisymm (by linarith [dot_positive (A*V)]) (dot_positive _)))

theorem horiz_injective {n m : ℕ} (H : State n m) (inj : Function.Injective (metricLin H)) :
    Function.Injective (horizMap H) := by
  intro A B eq
  apply inj
  change metric H A=metric H B
  rw [←metric_horizontal,←metric_horizontal]
  exact congrArg product eq

theorem rank_criterion {n m : ℕ} (H : State n m) (inj : Function.Injective (metricLin H)) :
    n*m≤testedRank H ∧ (testedRank H=n*m ↔ tangent H=(horizMap H).range) := by
  have rank : Module.finrank ℝ (horizMap H).range=n*m := by
    rw [LinearMap.finrank_range_of_inj (horiz_injective H inj)]
    simp [Rect,Module.finrank_matrix]
  have le := horiz_le H
  constructor
  · rw [←rank];exact Submodule.finrank_mono le
  · constructor
    · intro eq;exact (Submodule.eq_of_le_of_finrank_le le (by rw [rank];exact eq.le)).symm
    · intro eq;unfold testedRank;rw [eq,rank]

end Overwide
end

section
namespace Overwide
open Matrix Finset
open scoped BigOperators

def rotate {n m : ℕ} (g H : State n m) := g*H*g.transpose
def reciprocal {n m : ℕ} (g : State n m) := J n m*g.transpose*J n m
def IsometryJ {n m : ℕ} (g : State n m) := g.transpose*J n m*g=J n m

theorem J_transpose (n m : ℕ) : (J n m).transpose=J n m := by simp [J,fromBlocks_transpose]
theorem J_square (n m : ℕ) : J n m*J n m=1 := by
  simp [J,fromBlocks_multiply,Matrix.fromBlocks_one]

theorem recip_left {n m : ℕ} {g : State n m} (h : IsometryJ g) : reciprocal g*g=1 := by
  unfold reciprocal
  calc
    _ = J n m*(g.transpose*J n m*g) := by noncomm_ring
    _ = _ := by rw [show g.transpose*J n m*g=J n m from h,J_square]

theorem recip_right {n m : ℕ} {g : State n m} (h : IsometryJ g) : g*reciprocal g=1 :=
  mul_eq_one_comm.mp (recip_left h)

theorem recip_recip {n m : ℕ} (g : State n m) : reciprocal (reciprocal g)=g := by
  unfold reciprocal;simp only [transpose_mul,J_transpose,transpose_transpose]
  calc
    _ = (J n m*J n m)*g*(J n m*J n m) := by noncomm_ring
    _ = _ := by rw [J_square,one_mul,mul_one]

theorem recip_iso {n m : ℕ} {g : State n m} (h : IsometryJ g) : IsometryJ (reciprocal g) := by
  let b := reciprocal g
  have e : b.transpose*(g.transpose*J n m*g)*b=J n m := by
    calc
      _ = (g*b).transpose*J n m*(g*b) := by rw [transpose_mul];noncomm_ring
      _ = _ := by rw [show g*b=1 from recip_right h,transpose_one,one_mul,mul_one]
  rw [show g.transpose*J n m*g=J n m from h] at e
  exact e

theorem adjoint_mem {n m : ℕ} {g : State n m} (h : IsometryJ g) {K : State n m} (k : K∈lie) :
    g*K*reciprocal g∈lie := by
  let b := reciprocal g
  let j := J n m
  have p : g.transpose*j=j*b := by
    calc
      _ = g.transpose*j*(g*b) := by rw [show g*b=1 from recip_right h,mul_one]
      _ = _ := by rw [←mul_assoc,show g.transpose*j*g=j from h]
  have q : j*g=b.transpose*j := by
    have e := congrArg Matrix.transpose p
    simpa [j,transpose_mul,J_transpose] using e
  change (g*K*b).transpose*j+j*(g*K*b)=0
  simp only [transpose_mul]
  calc
    _ = b.transpose*K.transpose*(g.transpose*j)+(j*g)*K*b := by noncomm_ring
    _ = b.transpose*(K.transpose*j+j*K)*b := by rw [p,q];noncomm_ring
    _ = _ := by rw [show K.transpose*j+j*K=0 from k,mul_zero,zero_mul]

theorem rotate_inverse {n m : ℕ} {g : State n m} (h : IsometryJ g) (H : State n m) :
    rotate (reciprocal g) (rotate g H)=H := by
  unfold rotate
  calc
    _ = (reciprocal g*g)*H*(reciprocal g*g).transpose := by rw [transpose_mul];noncomm_ring
    _ = _ := by rw [recip_left h,transpose_one,one_mul,mul_one]

def orbitEquiv {n m : ℕ} (g : State n m) (h : IsometryJ g) : State n m ≃ₗ[ℝ] State n m where
  toFun H := rotate g H
  invFun H := rotate (reciprocal g) H
  left_inv := rotate_inverse h
  right_inv H := by have eq := rotate_inverse (recip_iso h) H;simpa only [recip_recip] using eq
  map_add' H K := by simp [rotate,Matrix.mul_add,Matrix.add_mul]
  map_smul' c H := by simp [rotate]

theorem vel_covariant {n m : ℕ} {g : State n m} (h : IsometryJ g) (K H : State n m) :
    vel (g*K*reciprocal g) (rotate g H)=rotate g (vel K H) := by
  let b := reciprocal g
  have e : b*g=1 := recip_left h
  unfold vel rotate;simp only [transpose_mul]
  calc
    _ = g*K*(b*g)*H*g.transpose+g*H*(b*g).transpose*K.transpose*g.transpose := by
      simp only [transpose_mul];noncomm_ring
    _ = _ := by rw [e,transpose_one,mul_one];noncomm_ring

theorem tangent_rotate {n m : ℕ} {g : State n m} (h : IsometryJ g) (H : State n m) :
    (tangent H).map (orbitEquiv g h).toLinearMap=tangent (rotate g H) := by
  have fwd {x : State n m} (hx : x∈tangent H) : rotate g x∈tangent (rotate g H) := by
    obtain ⟨K,k,rfl⟩ := hx
    exact ⟨g*K*reciprocal g,adjoint_mem h k,vel_covariant h K H⟩
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩;exact fwd hx
  · rintro _ ⟨L,l,rfl⟩
    let K := reciprocal g*L*g
    have k : K∈lie := by simpa [K,recip_recip] using adjoint_mem (recip_iso h) l
    refine ⟨vel K H,⟨K,k,rfl⟩,?_⟩
    change rotate g (vel K H)=vel L (rotate g H)
    rw [←vel_covariant h]
    have e : g*K*reciprocal g=L := by
      change g*(reciprocal g*L*g)*reciprocal g=L
      calc
        _ = (g*reciprocal g)*L*(g*reciprocal g) := by noncomm_ring
        _ = _ := by rw [recip_right h,one_mul,mul_one]
    rw [e]

theorem rank_rotate {n m : ℕ} {g : State n m} (iso : IsometryJ g) (H : State n m) :
    testedRank (rotate g H)=testedRank H := by
  unfold testedRank;rw [←tangent_rotate iso,LinearEquiv.finrank_map_eq]

end Overwide
end

section
namespace Overwide
open Matrix Finset Filter NormedSpace
open scoped BigOperators Topology Matrix.Norms.Elementwise ContDiff

theorem mul_curve {a b c : Type*} [Fintype a] [Fintype b] [Fintype c] {X : ℝ → Matrix a b ℝ} {Y : ℝ → Matrix b c ℝ}
    {V : Matrix a b ℝ} {D : Matrix b c ℝ} {t : ℝ} (x : HasDerivAt X V t) (y : HasDerivAt Y D t) :
    HasDerivAt (fun r => X r*Y r) (V*Y t+X t*D) t := by
  change HasDerivAt (fun r (i : a) (j : c) => (X r*Y r) i j) (fun i j => (V*Y t+X t*D) i j) t
  apply hasDerivAt_pi.mpr;intro i;apply hasDerivAt_pi.mpr;intro j
  have e (k : b) := (hasDerivAt_pi.mp (hasDerivAt_pi.mp x i) k).mul (hasDerivAt_pi.mp (hasDerivAt_pi.mp y k) j)
  simpa only [Matrix.add_apply,Matrix.mul_apply,sum_add_distrib,Pi.mul_apply] using HasDerivAt.fun_sum (u:=univ) (fun k _ => e k)

theorem transp_curve {a b : Type*} [Fintype a] [Fintype b] {X : ℝ → Matrix a b ℝ} {V : Matrix a b ℝ} {t : ℝ} (x : HasDerivAt X V t) :
    HasDerivAt (fun r => (X r).transpose) V.transpose t := by
  change HasDerivAt (fun r (i : b) (j : a) => X r j i) (fun i j => V j i) t
  apply hasDerivAt_pi.mpr;intro i;apply hasDerivAt_pi.mpr;intro j
  exact hasDerivAt_pi.mp (hasDerivAt_pi.mp x j) i

theorem product_curve {n m : ℕ} {H : ℝ → State n m} {V : State n m} {t : ℝ} (h : HasDerivAt H V t) :
    HasDerivAt (fun r => product (H r)) (product V) t := by
  apply hasDerivAt_pi.mpr;intro i;apply hasDerivAt_pi.mpr;intro j
  exact hasDerivAt_pi.mp (hasDerivAt_pi.mp h (.inl i)) (.inr j)

theorem rotate_curve {n m : ℕ} {X : ℝ → State n m} {V : State n m} {t : ℝ} (x : HasDerivAt X V t) (H : State n m) :
    HasDerivAt (fun r => rotate (X r) H) (V*H*(X t).transpose+X t*H*V.transpose) t := by
  have e := mul_curve (mul_curve x (hasDerivAt_const t H)) (transp_curve x)
  simpa only [rotate,mul_zero,add_zero] using e

abbrev Entries (n m : ℕ) := Ix n m → Ix n m → ℝ

def leftCL {n m : ℕ} (B : State n m) : Entries n m →L[ℝ] Entries n m :=
  (show Entries n m →ₗ[ℝ] Entries n m from {
    toFun := fun X => B*(show State n m from X)
    map_add' := fun X Y => Matrix.mul_add B X Y
    map_smul' := fun c X => Matrix.mul_smul B c X }).toContinuousLinearMap

def generator (n m : ℕ) : Rect n m →L[ℝ] (Entries n m →L[ℝ] Entries n m) :=
  (show Rect n m →ₗ[ℝ] (Entries n m →L[ℝ] Entries n m) from {
    toFun A := leftCL (boost A)
    map_add' := by intro A B;ext X i j;change (boost (A+B)*(show State n m from X)) i j=_;rw [show boost (A+B)=boost A+boost B from boosts.map_add _ _,Matrix.add_mul];rfl
    map_smul' := by intro c A;ext X i j;change (boost (c • A)*(show State n m from X)) i j=_;rw [show boost (c • A)=c • boost A from boosts.map_smul _ _,Matrix.smul_mul];rfl
  }).toContinuousLinearMap

def groupChart {n m : ℕ} (A : Rect n m) : State n m := (exp (generator n m A)) (1:State n m)
def node {n m : ℕ} (H : State n m) (A : Rect n m) := rotate (groupChart A) H
def chart {n m : ℕ} (H : State n m) (A : Rect n m) := product (node H A)

theorem group_zero (n m : ℕ) : groupChart (0 : Rect n m)=1 := by
  simp [groupChart,exp_zero];rfl

theorem node_zero {n m : ℕ} (H : State n m) : node H 0=H := by
  simp [node,group_zero,rotate]

theorem chart_zero {n m : ℕ} (H : State n m) : chart H 0=product H := by rw [chart,node_zero]

theorem group_time {n m : ℕ} (A : Rect n m) (t : ℝ) :
    HasDerivAt (fun r : ℝ => groupChart (r • A)) (boost A*groupChart (t • A)) t := by
  let A' := generator n m A
  have e := hasDerivAt_exp_smul_const' A' t
  have d := e.clm_apply (hasDerivAt_const t (show Entries n m from (1:State n m)))
  change HasDerivAt (fun r : ℝ => (exp (r • A')) (1:State n m)) (((A'*exp (t • A')) (1:State n m))+(exp (t • A')) 0) t at d
  rw [map_zero,add_zero] at d
  have val : ((A'*exp (t • A')) (1:State n m))=boost A*(show State n m from (exp (t • A')) (1:State n m)) := rfl
  rw [val] at d
  apply hasDerivAt_pi.mpr;intro i;apply hasDerivAt_pi.mpr;intro j
  simpa only [groupChart,map_smul,A'] using hasDerivAt_pi.mp (hasDerivAt_pi.mp d i) j

theorem node_time {n m : ℕ} (H : State n m) (A : Rect n m) (t : ℝ) :
    HasDerivAt (fun r : ℝ => node H (r • A)) (horizontal A (node H (t • A))) t := by
  have e := rotate_curve (group_time A t) H
  convert e using 1
  · rfl
  unfold horizontal vel node rotate;rw [transpose_mul];noncomm_ring

theorem group_smooth (n m : ℕ) : ContDiff ℝ ω (groupChart (n:=n) (m:=m)) := by
  have e : ContDiff ℝ ω (exp : (Entries n m →L[ℝ] Entries n m) → (Entries n m →L[ℝ] Entries n m)) :=
    contDiff_iff_contDiffAt.mpr fun a => (exp_analytic (𝕂:=ℝ) a).contDiffAt
  exact (e.comp (generator n m).contDiff).clm_apply contDiff_const

theorem node_smooth {n m : ℕ} (H : State n m) : ContDiff ℝ ω (node H) := by
  have g := group_smooth n m
  apply contDiff_pi.mpr;intro i;apply contDiff_pi.mpr;intro j
  change ContDiff ℝ ω (fun A : Rect n m => ∑ k,(∑ l,groupChart A i l*H l k)*groupChart A j k)
  apply ContDiff.sum;intro k _
  apply ContDiff.mul _ (contDiff_pi.mp (contDiff_pi.mp g j) k)
  apply ContDiff.sum;intro l _
  exact (contDiff_pi.mp (contDiff_pi.mp g i) l).mul contDiff_const

theorem chart_smooth {n m : ℕ} (H : State n m) : ContDiff ℝ ω (chart H) := by
  have c := node_smooth H
  apply contDiff_pi.mpr;intro i;apply contDiff_pi.mpr;intro j
  exact contDiff_pi.mp (contDiff_pi.mp c (.inl i)) (.inr j)

theorem chart_deriv {n m : ℕ} (H : State n m) :
    HasFDerivAt (chart H) (metricLin H).toContinuousLinearMap 0 := by
  have d := ((chart_smooth H).differentiable (by simp) 0).hasFDerivAt
  have eq : (metricLin H).toContinuousLinearMap=fderiv ℝ (chart H) 0 := by
    apply ContinuousLinearMap.ext;intro A
    have line : HasDerivAt (fun r : ℝ => r • A) A 0 := by
      apply hasDerivAt_pi.mpr;intro p;apply hasDerivAt_pi.mpr;intro q
      simpa only [id_eq,one_mul,Matrix.smul_apply,smul_eq_mul] using (hasDerivAt_id (0:ℝ)).mul_const (A p q)
    have e := d.comp_hasDerivAt_of_eq 0 line (by simp)
    have v := product_curve (node_time H A 0)
    rw [zero_smul,node_zero,metric_horizontal] at v
    exact v.unique e
  rwa [eq]

theorem inverse_chart {n m : ℕ} (H : State n m) (inj : Function.Injective (metricLin H)) :
    ∃ inv : Rect n m → Rect n m, inv (product H)=0 ∧ ContDiffAt ℝ ω inv (product H) ∧
      (∀ᶠ A in 𝓝 (0:Rect n m),inv (chart H A)=A) ∧ (∀ᶠ Z in 𝓝 (product H),chart H (inv Z)=Z) := by
  let e := LinearEquiv.ofBijective (metricLin H) ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩
  let E := e.toContinuousLinearEquiv
  have D : HasFDerivAt (chart H) (E : Rect n m →L[ℝ] Rect n m) 0 := chart_deriv H
  have sm := (chart_smooth H).contDiffAt (x:=0)
  have nz : (ω : WithTop ℕ∞)≠0 := by simp
  let inv := sm.localInverse D nz
  have strict := sm.hasStrictFDerivAt' D nz
  rw [←chart_zero H]
  exact ⟨inv,sm.localInverse_apply_image D nz,sm.to_localInverse D nz,
    strict.eventually_left_inverse,strict.eventually_right_inverse⟩

end Overwide
end

section
namespace Overwide
open Matrix
open scoped Matrix.Norms.Elementwise

theorem gram_curve {n m r : ℕ} {T : ℝ → Factor n m r} {A : Rect n m} {t : ℝ}
    (dt : HasDerivAt T (boost A*T t) t) :
    HasDerivAt (fun s => gram (T s)) (horizontal A (gram (T t))) t := by
  have e := mul_curve dt (transp_curve dt)
  convert e using 1
  · rfl
  unfold horizontal vel gram;rw [Matrix.transpose_mul];simp only [Matrix.mul_assoc]

end Overwide
end

section
namespace Overwide
open Matrix Finset Filter
open scoped BigOperators Topology Matrix.Norms.Elementwise ContDiff

theorem induced_form_deriv {n m : ℕ} {g : ℝ → State n m} {D : State n m} {t : ℝ} (d : HasDerivAt g D t) :
    HasDerivAt (fun r => (g r).transpose*J n m*g r)
      (D.transpose*J n m*g t+(g t).transpose*J n m*D) t := by
  simpa only [mul_zero,add_zero] using mul_curve (mul_curve (transp_curve d) (hasDerivAt_const t (J n m))) d

theorem group_iso {n m : ℕ} (A : Rect n m) : IsometryJ (groupChart A) := by
  let g (t : ℝ) := groupChart (t • A)
  let P (t : ℝ) := (g t).transpose*J n m*g t
  have e (t : ℝ) : HasDerivAt P 0 t := by
    have d := induced_form_deriv (group_time A t)
    have zero : (boost A*g t).transpose*J n m*g t+(g t).transpose*J n m*(boost A*g t)=0 := by
      rw [transpose_mul]
      calc
        _ = (g t).transpose*((boost A).transpose*J n m+J n m*boost A)*g t := by noncomm_ring
        _ = _ := by rw [show (boost A).transpose*J n m+J n m*boost A=0 from boost_mem A,mul_zero,zero_mul]
    exact zero ▸ d
  have id (i j : Ix n m) : P 1 i j=P 0 i j := by
    have d (t : ℝ) := hasDerivAt_pi.mp (hasDerivAt_pi.mp (e t) i) j
    apply is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv)
  change (groupChart A).transpose*J n m*groupChart A=J n m
  ext i j
  simpa [P,g,group_zero] using id i j

theorem moving_group_lie {n m : ℕ} {g : ℝ → State n m} {D : State n m} {t : ℝ} (dt : HasDerivAt g D t)
    (iso : ∀ r,IsometryJ (g r)) : D*reciprocal (g t)∈lie := by
  let U := g t
  let b := reciprocal U
  have e := induced_form_deriv dt
  have id : (fun r => (g r).transpose*J n m*g r)=fun _ => J n m := funext iso
  rw [id] at e
  have zero : D.transpose*J n m*U+U.transpose*J n m*D=0 := e.unique (hasDerivAt_const t _)
  have ub : U*b=1 := recip_right (iso t)
  change (D*b).transpose*J n m+J n m*(D*b)=0
  calc
    _ = b.transpose*(D.transpose*J n m*U+U.transpose*J n m*D)*b := by
      rw [transpose_mul]
      symm
      calc
        _ = b.transpose*D.transpose*J n m*(U*b)+(U*b).transpose*J n m*D*b := by
          rw [transpose_mul];noncomm_ring
        _ = _ := by rw [ub,transpose_one,mul_one,one_mul];noncomm_ring
    _ = _ := by rw [zero,mul_zero,zero_mul]

theorem curve_tangent {n m : ℕ} {g : ℝ → State n m} {D : State n m} {t : ℝ} (dt : HasDerivAt g D t)
    (iso : ∀ r,IsometryJ (g r)) (H : State n m) :
    D*H*(g t).transpose+g t*H*D.transpose∈tangent (rotate (g t) H) := by
  let b := reciprocal (g t)
  have e : b*g t=1 := recip_left (iso t)
  refine ⟨D*b,moving_group_lie dt iso,?_⟩
  change (D*b)*(g t*H*(g t).transpose)+(g t*H*(g t).transpose)*(D*b).transpose=_
  calc
    _ = D*(b*g t)*H*(g t).transpose+g t*H*(b*g t).transpose*D.transpose := by
      simp only [transpose_mul];noncomm_ring
    _ = _ := by simp only [e,transpose_one,mul_one]

def projLin (n m : ℕ) : State n m →ₗ[ℝ] Rect n m where
  toFun := product
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rect_line {n m : ℕ} (Z A : Rect n m) : HasDerivAt (fun t : ℝ => Z+t • A) A 0 := by
  apply hasDerivAt_pi.mpr;intro i;apply hasDerivAt_pi.mpr;intro j
  simpa only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,id_eq,one_mul] using ((hasDerivAt_id (0:ℝ)).mul_const (A i j)).const_add (Z i j)

theorem chart_sheet {n m : ℕ} (H : State n m) (inj : Function.Injective (metricLin H)) :
    ∃ σ : Rect n m → State n m, ∃ I : Rect n m → Rect n m,
      I (product H)=0 ∧ σ (product H)=H ∧ (∀ Z,σ Z=node H (I Z)) ∧
      (∀ᶠ A in 𝓝 (0:Rect n m),I (chart H A)=A) ∧
      (∀ᶠ Z in 𝓝 (product H),ContDiffAt ℝ ω I Z ∧ ContDiffAt ℝ ω σ Z ∧ product (σ Z)=Z) := by
  obtain ⟨I,I0,ci,l,r⟩ := inverse_chart H inj
  let σ Z := node H (I Z)
  have c : ContDiffAt ℝ ω σ (product H) := (node_smooth H).contDiffAt.comp _ ci
  exact ⟨σ,I,I0,by simp [σ,I0,node_zero],fun _ => rfl,l,by
    filter_upwards [ci.eventually (by simp),c.eventually (by simp),r] with Z ri rs iz
    exact ⟨ri,rs,iz⟩⟩

theorem sheet_derivative {n m : ℕ} (H : State n m) (I : Rect n m → Rect n m) (Z : Rect n m)
    (σ : Rect n m → State n m) (eq : ∀ z,σ z=node H (I z))
    (ci : ContDiffAt ℝ ω I Z) (cs : ContDiffAt ℝ ω σ Z)
    (section_id : ∀ᶠ z in 𝓝 Z,product (σ z)=z)
    (rank : testedRank H=n*m) (A : Rect n m) :
    (fderiv ℝ σ Z) (metric (σ Z) A)=horizontal A (σ Z) := by
  let L := fderiv ℝ σ Z
  have ds := (cs.differentiableAt (by simp)).hasFDerivAt
  have der (B : Rect n m) : HasDerivAt (fun r : ℝ => σ (Z+r • B)) (L B) 0 :=
    ds.comp_hasDerivAt_of_eq 0 (rect_line Z B) (by simp)
  have id (B : Rect n m) : product (L B)=B := by
    have ev : (fun r : ℝ => product (σ (Z+r • B))) =ᶠ[𝓝 0] fun r => Z+r • B :=
      by
        have up := (rect_line Z B).continuousAt.tendsto
        change Tendsto (fun t : ℝ => Z+t • B) (𝓝 0) (𝓝 (Z+(0:ℝ) • B)) at up
        rw [zero_smul,add_zero] at up
        exact up.eventually section_id
    exact ((product_curve (der B)).congr_of_eventuallyEq ev.symm).unique (rect_line Z B)
  have li : Function.Injective L.toLinearMap := by
    intro B C h
    exact (id B).symm.trans ((congrArg product h).trans (id C))
  have inc : L.toLinearMap.range≤tangent (σ Z) := by
    rintro _ ⟨B,rfl⟩
    let g (r : ℝ) := groupChart (I (Z+r • B))
    have cg := (group_smooth n m).contDiffAt.comp Z ci
    have d := (cg.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (rect_line Z B) (by simp)
    change HasDerivAt g _ 0 at d
    have bound := curve_tangent d (fun r => group_iso _) H
    have rv := rotate_curve d H
    have func : (fun r => rotate (g r) H)=fun r => σ (Z+r • B) := funext fun r => (eq _).symm
    rw [func] at rv
    have h := rv.unique (der B)
    rw [h] at bound
    change L B∈tangent (σ Z)
    rw [eq Z]
    simpa only [g,zero_smul,add_zero,node] using bound
  have dims : Module.finrank ℝ (tangent (σ Z))=Module.finrank ℝ L.toLinearMap.range := by
    change testedRank (σ Z)=_
    rw [eq,node,rank_rotate (group_iso _),rank,LinearMap.finrank_range_of_inj li]
    simp [Rect,Module.finrank_matrix]
  have sur := Submodule.eq_of_le_of_finrank_le inc dims.le
  have h : horizontal A (σ Z)∈L.toLinearMap.range := sur ▸ (horiz_le _ ⟨A,rfl⟩)
  obtain ⟨B,hb⟩ := h
  have pp := congrArg product hb
  change product (L B)=product (horizontal A (σ Z)) at pp
  rw [id,metric_horizontal] at pp
  exact pp ▸ hb

end Overwide
end

section
namespace Overwide
open Matrix Finset Filter Set
open scoped BigOperators Topology Matrix.Norms.Elementwise ContDiff

theorem horizontal_sub {n m : ℕ} (A : Rect n m) (H K : State n m) :
    horizontal A (H-K)=horizontal A H-horizontal A K := by
  unfold horizontal vel;rw [Matrix.mul_sub,Matrix.sub_mul];abel

theorem metric_sub {n m : ℕ} (H K : State n m) (A : Rect n m) :
    metric (H-K) A=metric H A-metric K A := by
  change (H.toBlocks₁₁-K.toBlocks₁₁)*A+A*(H.toBlocks₂₂-K.toBlocks₂₂)=_
  unfold metric;rw [Matrix.sub_mul,Matrix.mul_sub];abel

abbrev Outputs (n m : ℕ) := Fin n → Fin m → ℝ

def controlOperator {n m : ℕ} (A : Rect n m) : Entries n m →L[ℝ] Entries n m :=
  (show Entries n m →ₗ[ℝ] Entries n m from {
    toFun := horizontal A
    map_add' := by
      intro X Y
      change horizontal A ((show State n m from X)+(show State n m from Y))=horizontal A X+horizontal A Y
      unfold horizontal vel;rw [Matrix.mul_add,Matrix.add_mul,add_add_add_comm]
    map_smul' := by
      intro c X
      change horizontal A (c • (show State n m from X))=c • horizontal A X
      unfold horizontal vel;rw [Matrix.mul_smul,Matrix.smul_mul,smul_add]
  }).toContinuousLinearMap

def operatorMap (n m : ℕ) : Rect n m →L[ℝ] (Entries n m →L[ℝ] Entries n m) :=
  (show Rect n m →ₗ[ℝ] (Entries n m →L[ℝ] Entries n m) from {
    toFun := controlOperator
    map_add' := by intro A B;apply ContinuousLinearMap.ext;intro H;exact (horizMap H).map_add A B
    map_smul' := by intro c A;apply ContinuousLinearMap.ext;intro H;exact (horizMap H).map_smul c A
  }).toContinuousLinearMap

theorem horizontal_bound {n m : ℕ} (A : Rect n m) (H : State n m) :
    ‖horizontal A H‖≤‖controlOperator A‖*‖H‖ := (controlOperator A).le_opNorm H

def Controlled {n m r : ℕ} (T : ℝ → Factor n m r) (A : ℝ → Rect n m) (a b : ℝ) :=
  ContinuousOn T (Icc a b) ∧ ContinuousOn A (Icc a b) ∧ ∀ t∈Icc a b,HasDerivAt T (boost (A t)*T t) t

/-- A sheet that carries every gradient arc and can be continued across
successive arcs at any point where the first one ends. -/
def InvariantSheet {n m : ℕ} (H : State n m) (σ : Rect n m → State n m) (O : Set (Rect n m)) :=
  IsOpen O ∧ product H∈O ∧ σ (product H)=H ∧
  (∀ z∈O,ContDiffAt ℝ ω σ z ∧ product (σ z)=z) ∧
  ∀ (r : ℕ) (T : ℝ → Factor n m r) (A : ℝ → Rect n m) (a b : ℝ), Controlled T A a b →
    (∀ t∈Icc a b,product (gram (T t))∈O) → gram (T a)=σ (product (gram (T a))) →
    ∀ t∈Icc a b,gram (T t)=σ (product (gram (T t)))

theorem sheet_invariant {n m : ℕ} (H : State n m) (inj : Function.Injective (metricLin H)) (rank : testedRank H=n*m) :
    ∃ σ O,InvariantSheet H σ O := by
  obtain ⟨σ,I,I0,s0,eq,_,near⟩ := chart_sheet H inj
  obtain ⟨O,sub,op,mem⟩ := mem_nhds_iff.mp near
  have vals z (hz : z∈O) := sub hz
  have section_id z (hz : z∈O) : ∀ᶠ y in 𝓝 z,product (σ y)=y :=
    by filter_upwards [op.mem_nhds hz] with y hy;exact (sub hy).2.2
  have tangentAt z (hz : z∈O) (A : Rect n m) :=
    sheet_derivative H I z σ eq (sub hz).1 (sub hz).2.1 (section_id z hz) rank A
  refine ⟨σ,O,op,mem,s0,fun z hz => (vals z hz).2,?_⟩
  intro r T A a b ctl loc start
  let h t := gram (T t)
  let Z t := product (h t)
  let D t := h t-σ (Z t)
  let S : Outputs n m → Entries n m := σ
  let L t := fderiv ℝ S (Z t)
  let R t := horizontal (A t) (D t)-(show State n m from L t (metric (D t) (A t)))
  have dh t (ht : t∈Icc a b) : HasDerivAt h (horizontal (A t) (h t)) t := gram_curve (ctl.2.2 _ ht)
  have dz t (ht : t∈Icc a b) : HasDerivAt Z (metric (h t) (A t)) t := by
    simpa only [metric_horizontal] using product_curve (dh t ht)
  have dd t (ht : t∈Icc a b) : HasDerivAt D (R t) t := by
    have g := ((sub (loc t ht)).2.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (dz t ht)
    have e := (dh t ht).sub g
    change HasDerivAt D (horizontal (A t) (h t)-(show State n m from L t (metric (h t) (A t)))) t at e
    convert e using 1
    have split : L t (metric (h t) (A t)-metric (σ (Z t)) (A t))=
        (show State n m from L t (metric (h t) (A t)))-(show State n m from L t (metric (σ (Z t)) (A t))) :=
      (L t).map_sub (metric (h t) (A t)) (metric (σ (Z t)) (A t))
    unfold R D;rw [horizontal_sub,metric_sub,split]
    rw [show L t (metric (σ (Z t)) (A t))=horizontal (A t) (σ (Z t)) from tangentAt _ (loc t ht) _]
    ext i j
    change ((horizontal (A t) (h t)) i j-(horizontal (A t) (σ (Z t))) i j)-((L t (metric (h t) (A t))) i j-(horizontal (A t) (σ (Z t))) i j)=_
    change _=(horizontal (A t) (h t)) i j-(L t (metric (h t) (A t))) i j
    ring
  have ca : ContinuousOn (fun t => ‖controlOperator (A t)‖) (Icc a b) :=
    ((operatorMap n m).continuous.comp_continuousOn ctl.2.1).norm
  have cl : ContinuousOn (fun t => ‖L t‖) (Icc a b) := by
    intro t ht
    have cs : ContDiffAt ℝ ω S (Z t) := (sub (loc t ht)).2.1
    have cz : ContinuousAt (fun s => (show Outputs n m from Z s)) t := (dz t ht).continuousAt
    exact ((cs.continuousAt_fderiv (by simp)).comp cz).norm.continuousWithinAt
  obtain ⟨M,ma⟩ := (isCompact_Icc.image_of_continuousOn ca).bddAbove
  obtain ⟨C,mc⟩ := (isCompact_Icc.image_of_continuousOn cl).bddAbove
  let π : Entries n m →L[ℝ] Outputs n m := (projLin n m).toContinuousLinearMap
  have bound (t : ℝ) (ht : t∈Ico a b) : ‖R t‖≤((1+|C| *‖π‖)*|M|) *‖D t‖ := by
    have hs := Ico_subset_Icc_self ht
    have l : ‖L t‖≤|C| := (mc ⟨t,hs,rfl⟩).trans (le_abs_self _)
    have mb : ‖controlOperator (A t)‖≤|M| := (ma ⟨t,hs,rfl⟩).trans (le_abs_self _)
    let E := horizontal (A t) (D t)
    have mh : metric (D t) (A t)=π E := (metric_horizontal _ _).symm
    change ‖E-(show State n m from L t (metric (D t) (A t)))‖≤_
    rw [mh]
    calc
      _ ≤ ‖E‖+‖L t‖*‖π E‖ := (norm_sub_le _ _).trans (add_le_add_right ((L t).le_opNorm _) _)
      _ ≤ ‖E‖+|C| *(‖π‖*‖E‖) := by gcongr;exact π.le_opNorm _
      _ = (1+|C| *‖π‖)*‖E‖ := by ring
      _ ≤ (1+|C| *‖π‖)*(‖controlOperator (A t)‖*‖D t‖) := by gcongr;exact horizontal_bound _ _
      _ ≤ _ := by rw [mul_assoc];gcongr
  have e := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (fun t ht => (dd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (dd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (show D a=0 from sub_eq_zero.mpr start) bound
  exact fun t ht => sub_eq_zero.mp (e t ht)

end Overwide
end

section
namespace Overwide
open Matrix Finset Filter Set
open scoped BigOperators Topology Matrix.Norms.Elementwise ContDiff

def dotLin {n m : ℕ} (A : Rect n m) : Rect n m →ₗ[ℝ] ℝ where
  toFun := dot A
  map_add' B C := by simp [dot,Matrix.mul_add,Matrix.trace_add]
  map_smul' c B := by simp [dot]

def SmoothLoss {n m : ℕ} (f : Rect n m → ℝ) (a : Rect n m → Rect n m) :=
  ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ a ∧ ∀ Z, HasFDerivAt f (dotLin (-a Z)).toContinuousLinearMap Z

def output {n m r : ℕ} (T : Factor n m r) := product (gram T)

/-- All smooth autonomous losses must use the same product-dependent metric
throughout one neighborhood of this initialization. -/
def CommonOn {n m r : ℕ} (T₀ : Factor n m r) (O : Set (Factor n m r)) (K : Rect n m → Rect n m → Rect n m) :=
  ∀ (f : Rect n m → ℝ) (a : Rect n m → Rect n m), SmoothLoss f a →
    ∀ (T : ℝ → Factor n m r) (b : ℝ), 0≤b → T 0=T₀ →
      (∀ t∈Icc 0 b,T t∈O ∧ HasDerivAt T (boost (a (output (T t)))*T t) t) →
      K (output (T b))=metric (gram (T b))

def CommonMetric {n m r : ℕ} (T₀ : Factor n m r) :=
  ∃ O : Set (Factor n m r), IsOpen O ∧ T₀∈O ∧ ∃ K : Rect n m → Rect n m → Rect n m,CommonOn T₀ O K

theorem dot_add_left {n m : ℕ} (A B X : Rect n m) : dot (A+B) X=dot A X+dot B X := by
  simp [dot,Matrix.transpose_add,Matrix.add_mul,Matrix.trace_add]

theorem dot_smul_left {n m : ℕ} (A X : Rect n m) (c : ℝ) : dot (c • A) X=c*dot A X := by simp [dot]

theorem dot_neg_left {n m : ℕ} (A X : Rect n m) : dot (-A) X= -dot A X := by simp [dot,Matrix.neg_mul]

theorem linear_loss {n m : ℕ} (A : Rect n m) : SmoothLoss (dot (-A)) (fun _ => A) :=
  ⟨(dotLin (-A)).toContinuousLinearMap.contDiff,contDiff_const,fun _ => (dotLin (-A)).toContinuousLinearMap.hasFDerivAt⟩

def scalar {n m : ℕ} (B Z₀ Z : Rect n m) := dot B (Z-Z₀)
def prescribed {n m : ℕ} (A B Z₀ Z : Rect n m) := A+scalar B Z₀ Z • B

/-- A quadratic potential has the affine negative gradient used to test the
commutators. It is a globally smooth autonomous loss. -/
theorem quadratic_loss {n m : ℕ} (A B Z₀ : Rect n m) :
    SmoothLoss (fun Z => -dot A Z-(scalar B Z₀ Z)^2/2) (prescribed A B Z₀) := by
  let L := (dotLin B).toContinuousLinearMap
  let M := (dotLin A).toContinuousLinearMap
  have c : ContDiff ℝ ω (scalar B Z₀) := L.contDiff.comp (contDiff_id.sub contDiff_const)
  refine ⟨M.contDiff.neg.sub ((c.of_le (by simp)).pow 2 |>.div_const _),
    contDiff_const.add ((c.of_le (by simp)).smul contDiff_const),?_⟩
  intro Z
  have s : HasFDerivAt (scalar B Z₀) L Z := by
    have eq : scalar B Z₀=fun X => L X-L Z₀ := by funext X;exact L.map_sub X Z₀
    rw [eq];exact L.hasFDerivAt.sub_const _
  have e := M.hasFDerivAt.neg.sub (((s.mul s).const_mul (1/2:ℝ)))
  have fn : (fun X => -dot A X-(scalar B Z₀ X)^2/2)=(-⇑M-fun X => (1/2:ℝ)*(scalar B Z₀*scalar B Z₀) X) := by
    funext X;change -M X-scalar B Z₀ X^2/2= -M X-(1/2)*(scalar B Z₀ X*scalar B Z₀ X);ring
  have op : (dotLin (-prescribed A B Z₀ Z)).toContinuousLinearMap= -M-(1/2:ℝ) • (scalar B Z₀ Z • L+scalar B Z₀ Z • L) := by
    apply ContinuousLinearMap.ext;intro X
    change dot (-(A+scalar B Z₀ Z • B)) X= -dot A X-(1/2)*(scalar B Z₀ Z*dot B X+scalar B Z₀ Z*dot B X)
    rw [dot_neg_left,dot_add_left,dot_smul_left];ring
  rw [fn,op];exact e

theorem all_smooth_losses_have_gradient {n m : ℕ} (f : Rect n m → ℝ) (hf : ContDiff ℝ ∞ f) :
    ∃ a : Rect n m → Rect n m,SmoothLoss f a := by
  let E (i : Fin n) (j : Fin m) : Rect n m := single i j 1
  let a (Z : Rect n m) : Rect n m := fun i j => -(fderiv ℝ f Z) (E i j)
  have deriv := hf.contDiff_fderiv_apply (m:=∞) (by simp)
  refine ⟨a,hf,?_,?_⟩
  · apply contDiff_pi.mpr;intro i;apply contDiff_pi.mpr;intro j
    exact (deriv.comp (contDiff_id.prodMk (contDiff_const (c:=E i j)))).neg
  · intro Z
    have d := (hf.differentiable (by simp) Z).hasFDerivAt
    have eq : (dotLin (-a Z)).toContinuousLinearMap=fderiv ℝ f Z := by
      apply ContinuousLinearMap.ext;intro X
      change dot (-a Z) X=_
      rw [dot_sum]
      let L := fderiv ℝ f Z
      have rep : (∑ i,∑ j,X i j • E i j)=X := by
        simp only [E,Matrix.smul_single,smul_eq_mul,mul_one]
        exact (Matrix.matrix_eq_sum_single X).symm
      have e := congrArg L rep
      simp only [map_sum,map_smul,smul_eq_mul] at e
      have coef (i : Fin n) (j : Fin m) : (-a Z) i j=L (E i j) := neg_neg _
      simp only [coef]
      simpa only [mul_comm,L] using e
    rwa [eq]

theorem neg_loss {n m : ℕ} {f : Rect n m → ℝ} {a : Rect n m → Rect n m} (loss : SmoothLoss f a) :
    SmoothLoss (fun z => -f z) (fun z => -a z) := by
  refine ⟨loss.1.neg,loss.2.1.neg,?_⟩
  intro z
  have eq : (dotLin (- -a z)).toContinuousLinearMap= -(dotLin (-a z)).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext;intro X
    change dot (- -a z) X= -dot (-a z) X;rw [neg_neg,dot_neg_left,neg_neg]
  rw [eq];exact (loss.2.2 z).neg

theorem gram_rotate {n m r : ℕ} (g : State n m) (T : Factor n m r) : gram (g*T)=rotate g (gram T) := by
  simp [gram,rotate,Matrix.transpose_mul,Matrix.mul_assoc]

theorem output_smooth (n m r : ℕ) : ContDiff ℝ ω (output (n:=n) (m:=m) (r:=r)) := by
  unfold output product gram
  apply contDiff_pi.mpr;intro i;apply contDiff_pi.mpr;intro j
  change ContDiff ℝ ω (fun X : Factor n m r => ∑ k,X (.inl i) k*X (.inr j) k)
  fun_prop

theorem autonomous_solution {n m r : ℕ} (T₀ : Factor n m r) {f : Rect n m → ℝ} {a : Rect n m → Rect n m}
    (loss : SmoothLoss f a) : ∃ T : ℝ → Factor n m r,T 0=T₀ ∧
      ∀ᶠ t in 𝓝 0, HasDerivAt T (boost (a (output (T t)))*T t) t := by
  have aS := loss.2.1.comp ((output_smooth n m r).of_le (by simp))
  have bS := (boosts (n:=n) (m:=m)).toContinuousLinearMap.contDiff.comp aS
  have S : ContDiff ℝ 1 (fun T : Factor n m r => boost (a (output T))*T) := by
    apply contDiff_pi.mpr;intro i;apply contDiff_pi.mpr;intro j
    change ContDiff ℝ 1 (fun T : Factor n m r => ∑ k,boost (a (output T)) i k*T k j)
    apply ContDiff.sum;intro k _
    exact ((contDiff_pi.mp (contDiff_pi.mp bS i) k).of_le (by simp)).mul (by fun_prop)
  obtain ⟨T,t0,ε,ep,path⟩ := S.contDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ (x₀:=T₀) 0
  refine ⟨T,t0,?_⟩
  filter_upwards [Ioo_mem_nhds (by linarith : (0:ℝ)-ε<0) (by linarith : (0:ℝ)<0+ε)] with t ht
  exact path t ht

end Overwide
end

section
namespace Overwide
open Matrix Finset Filter Set
open scoped BigOperators Topology Matrix.Norms.Elementwise ContDiff

theorem trace_pair {n m : ℕ} (H : State n m) : relativeTrace H=(J n m*H).trace := by
  have blocks : J n m*H=fromBlocks H.toBlocks₁₁ H.toBlocks₁₂ (-H.toBlocks₂₁) (-H.toBlocks₂₂) := by
    calc
      _ = J n m*fromBlocks H.toBlocks₁₁ H.toBlocks₁₂ H.toBlocks₂₁ H.toBlocks₂₂ := congrArg (J n m*·) (fromBlocks_toBlocks H).symm
      _ = _ := by simp [J,Matrix.fromBlocks_multiply,Matrix.neg_mul]
  rw [blocks];unfold relativeTrace Matrix.trace Matrix.diag
  simp only [Fintype.sum_sum_type,fromBlocks_apply₁₁,fromBlocks_apply₂₂,Matrix.neg_apply,sum_neg_distrib,sub_eq_add_neg]

theorem trace_rotate {n m : ℕ} {g : State n m} (iso : IsometryJ g) (H : State n m) :
    relativeTrace (rotate g H)=relativeTrace H := by
  rw [trace_pair,trace_pair];unfold rotate
  calc
    _ = ((J n m*g*H)*g.transpose).trace := by congr 1;noncomm_ring
    _ = (g.transpose*(J n m*g*H)).trace := Matrix.trace_mul_comm _ _
    _ = ((g.transpose*J n m*g)*H).trace := by congr 1;noncomm_ring
    _ = _ := by rw [show g.transpose*J n m*g=J n m from iso]

theorem trace_vel {n m : ℕ} {K : State n m} (kin : K∈lie) (H : State n m) : relativeTrace (vel K H)=0 := by
  rw [trace_pair];unfold vel;rw [mul_add,trace_add]
  have commute : (J n m*(H*K.transpose)).trace=((K.transpose*J n m)*H).trace := by
    rw [←mul_assoc,Matrix.trace_mul_comm,←mul_assoc]
  rw [commute,←mul_assoc,←trace_add,←add_mul]
  have zero : J n m*K+K.transpose*J n m=0 := (add_comm _ _).trans kin
  rw [zero,zero_mul,trace_zero]

def traceCL (n m : ℕ) : State n m →L[ℝ] ℝ :=
  (show State n m →ₗ[ℝ] ℝ from {
    toFun := relativeTrace
    map_add' A B := by rw [trace_pair,trace_pair,trace_pair,mul_add,trace_add]
    map_smul' c A := by rw [trace_pair,trace_pair,Matrix.mul_smul,trace_smul];rfl
  }).toContinuousLinearMap

theorem trace_germ {n m r : ℕ} {T : ℝ → Factor n m r} {A : ℝ → Rect n m}
    (ode : ∀ᶠ t in 𝓝 0,HasDerivAt T (boost (A t)*T t) t) :
    ∀ᶠ t in 𝓝 0,relativeTrace (gram (T t))=relativeTrace (gram (T 0)) := by
  let P t := relativeTrace (gram (T t))
  have der : ∀ᶠ t in 𝓝 0,HasDerivAt P 0 t := by
    filter_upwards [ode] with t ht
    have h := (traceCL n m).hasFDerivAt.comp_hasDerivAt t (gram_curve ht)
    change HasDerivAt P (relativeTrace (vel (boost (A t)) (gram (T t)))) t at h
    rwa [trace_vel (boost_mem _)] at h
  obtain ⟨e,ep,cover⟩ := Metric.mem_nhds_iff.mp der
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) ep] with t ht
  exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
    (fun z hz => (cover hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (cover hz).deriv) ht (Metric.mem_ball_self ep)

theorem common_germ {n m r : ℕ} {T₀ : Factor n m r} {O : Set (Factor n m r)} (openO : IsOpen O) (mem : T₀∈O)
    {K : Rect n m → Rect n m → Rect n m} (common : CommonOn T₀ O K) {f : Rect n m → ℝ} {a : Rect n m → Rect n m}
    (loss : SmoothLoss f a) (T : ℝ → Factor n m r) (initial : T 0=T₀)
    (ode : ∀ᶠ t in 𝓝 0,HasDerivAt T (boost (a (output (T t)))*T t) t) :
    ∀ᶠ t in 𝓝 0,K (output (T t))=metric (gram (T t)) := by
  have nb : ∀ᶠ t in 𝓝 0,T t∈O := ode.self_of_nhds.continuousAt.preimage_mem_nhds (openO.mem_nhds (initial ▸ mem))
  obtain ⟨e,ep,all⟩ := Metric.mem_nhds_iff.mp (nb.and ode)
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) ep] with t ht
  rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] at ht
  by_cases pos : 0≤t
  · exact common f a loss T t pos initial (fun s hs => all (by
      rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hs.1];exact hs.2.trans_lt ((abs_of_nonneg pos) ▸ ht)))
  · let T' s := T (-s)
    have result := common _ _ (neg_loss loss) T' (-t) (by linarith) (by simpa [T'] using initial) (by
      intro s hs
      have b : -s∈Metric.ball (0:ℝ) e := by
        rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_neg,abs_of_nonneg hs.1]
        have := hs.2;rw [abs_of_neg (lt_of_not_ge pos)] at ht;linarith
      obtain ⟨o,d⟩ := all b
      refine ⟨o,?_⟩
      have g : boost (-a (output (T (-s))))*T (-s)= -(boost (a (output (T (-s))))*T (-s)) := by
        rw [show boost (-a (output (T (-s))))= -boost (a (output (T (-s)))) from boosts.map_neg _,Matrix.neg_mul]
      change HasDerivAt T' (boost (-a (output (T (-s))))*T (-s)) s
      rw [g];apply hasDerivAt_pi.mpr;intro i;apply hasDerivAt_pi.mpr;intro j
      simpa [T',Function.comp_def] using (hasDerivAt_pi.mp (hasDerivAt_pi.mp d i) j).comp s (hasDerivAt_neg' s))
    simpa [T'] using result

theorem constant_endpoints {n m r : ℕ} {T₀ : Factor n m r} {O : Set (Factor n m r)} (openO : IsOpen O) (mem : T₀∈O)
    {K : Rect n m → Rect n m → Rect n m} (common : CommonOn T₀ O K) :
    ∀ᶠ A in 𝓝 (0:Rect n m),K (chart (gram T₀) A)=metric (node (gram T₀) A) := by
  have ct : Continuous (fun A : Rect n m => groupChart A*T₀) :=
    (group_smooth n m).continuous.matrix_mul continuous_const
  obtain ⟨e,ep,all⟩ := Metric.mem_nhds_iff.mp ((ct.continuousAt (x:=0)).preimage_mem_nhds (openO.mem_nhds (by simpa [group_zero] using mem)))
  filter_upwards [Metric.ball_mem_nhds (0:Rect n m) ep] with A ha
  let T (t : ℝ) := groupChart (t • A)*T₀
  have result := common _ _ (linear_loss A) T 1 zero_le_one (by simp [T,group_zero]) (by
    intro t ht
    have b : t • A∈Metric.ball (0:Rect n m) e := by
      rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      rw [Metric.mem_ball,dist_zero_right] at ha
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt ha
    refine ⟨all b,?_⟩
    have v := mul_curve (group_time A t) (hasDerivAt_const t T₀)
    simpa only [T,Matrix.mul_zero,add_zero,Matrix.mul_assoc] using v)
  simpa only [T,one_smul,output,gram_rotate,chart,node] using result

end Overwide
end

section
namespace Overwide
open Filter
open scoped Topology ContDiff
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

def along (X : E → E) (f : E → F) (x : E) := fderiv ℝ f x (X x)

@[fun_prop] theorem smooth_along {X : E → E} {f : E → F} {x : E}
    (sX : ContDiffAt ℝ ω X x) (sf : ContDiffAt ℝ ω f x) : ContDiffAt ℝ ω (along X f) x :=
  (sf.fderiv_right (m:=ω) (by simp)).clm_apply sX

theorem along_add (X : E → E) {f g : E → F} {x : E} (a : DifferentiableAt ℝ f x) (b : DifferentiableAt ℝ g x) :
    along X (fun z => f z+g z) x=along X f x+along X g x := by
  unfold along;rw [fderiv_fun_add a b,ContinuousLinearMap.add_apply]

theorem along_smul (X : E → E) {f : E → ℝ} {g : E → F} {x : E}
    (a : DifferentiableAt ℝ f x) (b : DifferentiableAt ℝ g x) :
    along X (fun z => f z • g z) x=along X f x • g x+f x • along X g x := by
  unfold along
  rw [fderiv_fun_smul a b]
  simp [add_comm]

theorem along_field_add (X Y : E → E) (f : E → F) (x : E) :
    along (fun z => X z+Y z) f x=along X f x+along Y f x := by simp [along]

theorem along_perturb (X B : E → E) (h : E → ℝ) (f : E → F) (x : E) :
    along (fun z => X z+h z • B z) f x=along X f x+h x • along B f x := by simp [along]

theorem along_congr {X : E → E} {f g : E → F} {x : E} (eq : f=ᶠ[𝓝 x]g) : along X f x=along X g x :=
  congrArg (fun C : E →L[ℝ] F => C (X x)) eq.fderiv_eq

theorem mixed_second {X B : E → E} {f : E → F} {x : E}
    (sX : ContDiffAt ℝ ω X x) (sB : ContDiffAt ℝ ω B x) (sf : ContDiffAt ℝ ω f x) :
    let Z y := X y+B y
    along Z (along Z f) x=along X (along X f) x+along X (along B f) x+
      along B (along X f) x+along B (along B f) x := by
  let Z y := X y+B y
  have id : along Z f=fun z => along X f z+along B f z := funext fun _ => along_field_add _ _ _ _
  change along Z (along Z f) x=_
  rw [id,along_add _ ((smooth_along sX sf).differentiableAt (by simp)) ((smooth_along sB sf).differentiableAt (by simp))]
  simp only [Z,along_field_add];abel

theorem perturbed_third {X B : E → E} {f : E → F} {h : E → ℝ} {x : E}
    (sX : ContDiffAt ℝ ω X x) (sB : ContDiffAt ℝ ω B x) (sf : ContDiffAt ℝ ω f x)
    (sh : ContDiffAt ℝ ω h x) (h0 : h x=0) (b0 : along B f x=0) :
    let Y z := X z+h z • B z
    along Y (along Y (along Y f)) x = along X (along X (along X f)) x+
      along X h x • (along B (along X f) x+along X (along B f) x+along X (along B f) x) := by
  let Y z := X z+h z • B z
  let F₁ := along X f
  let F₂ := along B f
  let q := along Y h
  have sy : ContDiffAt ℝ ω Y x := sX.add (sh.smul sB)
  have c1 : ContDiffAt ℝ ω F₁ x := smooth_along sX sf
  have c2 : ContDiffAt ℝ ω F₂ x := smooth_along sB sf
  have cq : ContDiffAt ℝ ω q x := smooth_along sy sh
  have L1 : along Y f=fun z => F₁ z+h z • F₂ z := funext (along_perturb X B h f)
  have L2 : along Y (along Y f)=ᶠ[𝓝 x] fun z =>
      (along X F₁ z+h z • along B F₁ z)+(q z • F₂ z+h z • along Y F₂ z) := by
    filter_upwards [c1.eventually (by simp),c2.eventually (by simp),sh.eventually (by simp)] with z e1 e2 eh
    have g1 := e1.differentiableAt (by simp)
    have g2 := e2.differentiableAt (by simp)
    have gh := eh.differentiableAt (by simp)
    rw [L1,along_add Y g1 (gh.fun_smul g2),along_smul Y gh g2]
    rw [show along Y F₁ z=along X F₁ z+h z • along B F₁ z from along_perturb ..]
  change along Y (along Y (along Y f)) x=_
  rw [along_perturb X B h,h0,zero_smul,add_zero,along_congr L2]
  have a1 := (smooth_along sX c1).differentiableAt (by simp)
  have a2 := (smooth_along sB c1).differentiableAt (by simp)
  have a3 := (smooth_along sy c2).differentiableAt (by simp)
  have a4 := c2.differentiableAt (by simp)
  have ah := sh.differentiableAt (by simp)
  have aq := cq.differentiableAt (by simp)
  rw [along_add X (a1.fun_add (ah.fun_smul a2)) ((aq.fun_smul a4).fun_add (ah.fun_smul a3)),
    along_add X a1 (ah.fun_smul a2),along_add X (aq.fun_smul a4) (ah.fun_smul a3),
    along_smul X ah a2,along_smul X aq a4,along_smul X ah a3]
  have q0 : q x=along X h x := by simp [q,Y,along_perturb,h0]
  have F0 : F₂ x=0 := b0
  have y0 : along Y F₂ x=along X F₂ x := by simp [Y,along_perturb,h0]
  simp only [h0,F0,q0,y0,zero_smul,smul_zero,add_zero,zero_add,smul_add,F₁,F₂];abel

theorem along_commute {X B : E → E} {f : E → F} {x : E}
    (sX : ContDiffAt ℝ ω X x) (sB : ContDiffAt ℝ ω B x) (sf : ContDiffAt ℝ ω f x) :
    along X (along B f) x-along B (along X f) x=
      fderiv ℝ f x (along X B x-along B X x) := by
  have d := (sf.fderiv_right (m:=ω) (by simp)).differentiableAt (by simp)
  have v1 := d.hasFDerivAt.clm_apply (sB.differentiableAt (by simp)).hasFDerivAt
  have v2 := d.hasFDerivAt.clm_apply (sX.differentiableAt (by simp)).hasFDerivAt
  unfold along
  rw [v1.fderiv,v2.fderiv,map_sub]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  have sym := sf.isSymmSndFDerivAt_of_omega (X x) (B x)
  rw [sym];abel

theorem along_zero_curve {x : E} {c : ℝ → E} {X : E → E} {f : E → F} (at0 : c 0=x)
    (ode : ∀ᶠ t in 𝓝 0,HasDerivAt c (X (c t)) t) (sf : ContDiffAt ℝ ω f x)
    (zero : ∀ᶠ t in 𝓝 0,f (c t)=0) : ∀ᶠ t in 𝓝 0,along X f (c t)=0 := by
  have ct : Tendsto c (𝓝 0) (𝓝 x) := at0 ▸ ode.self_of_nhds.continuousAt
  have sn := ct.eventually (sf.eventually (by simp))
  filter_upwards [sn,ode,eventually_eventually_nhds.mpr zero] with t s d z
  have e := (s.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t d
  have near : (fun r => f (c r))=ᶠ[𝓝 t] fun _ => 0 := z
  exact e.unique ((hasDerivAt_const t (0:F)).congr_of_eventuallyEq near)

end Overwide
end

section
namespace Overwide
open Matrix Finset Filter Set
open scoped BigOperators Topology Matrix.Norms.Elementwise ContDiff

/-- Any common model determines the actual Gram locally because linear
losses cover an output neighborhood and the trace is a first integral. -/
theorem common_graph {n m r : ℕ} [NeZero n] [NeZero m] (T₀ : Factor n m r)
    (inj : Function.Injective (metricLin (gram T₀))) (common : CommonMetric T₀) :
    ∃ σ : Rect n m → State n m, ContDiffAt ℝ ω σ (output T₀) ∧
      ∀ (f : Rect n m → ℝ) (a : Rect n m → Rect n m),SmoothLoss f a →
      ∃ T : ℝ → Factor n m r, T 0=T₀ ∧
        (∀ᶠ t in 𝓝 0,HasDerivAt T (boost (a (output (T t)))*T t) t) ∧
        ∀ᶠ t in 𝓝 0, gram (T t)=σ (output (T t)) := by
  obtain ⟨O,op,mem,K,model⟩ := common
  let H₀ := gram T₀
  obtain ⟨σ,I,I0,_,eq,_,near⟩ := chart_sheet H₀ inj
  have at0 := near.self_of_nhds
  have lim : Tendsto I (𝓝 (output T₀)) (𝓝 0) := I0 ▸ at0.1.continuousAt
  have metricEq : ∀ᶠ z in 𝓝 (output T₀),K z=metric (σ z) := by
    filter_upwards [lim.eventually (constant_endpoints op mem model),near] with z h good
    change K (product (node H₀ (I z)))=metric (node H₀ (I z)) at h
    rw [←eq] at h
    rwa [good.2.2] at h
  have symmetric (z : Rect n m) : (σ z).transpose=σ z := by
    rw [eq];unfold node
    rw [←gram_rotate];exact trace_gram _
  have trσ (z : Rect n m) : relativeTrace (σ z)=relativeTrace H₀ := by
    rw [eq,node,trace_rotate (group_iso _)]
  refine ⟨σ,at0.2.1,?_⟩
  intro f a loss
  obtain ⟨T,t0,ode⟩ := autonomous_solution T₀ loss
  refine ⟨T,t0,ode,?_⟩
  have Z : Tendsto (fun t => output (T t)) (𝓝 0) (𝓝 (output T₀)) := by
    rw [←t0]
    exact ((output_smooth n m r).continuous.continuousAt.comp ode.self_of_nhds.continuousAt)
  have truth := common_germ op mem model loss T t0 ode
  have tr := trace_germ ode
  rw [t0] at tr
  filter_upwards [truth,tr,Z.eventually metricEq,Z.eventually near] with t h m k v
  exact observed_gram (trace_gram _) (symmetric _) v.2.2.symm
    (fun A => congrFun (h.symm.trans k) A) (m.trans (trσ _).symm)

theorem common_from_sheet {n m r : ℕ} (T₀ : Factor n m r) {σ : Rect n m → State n m}
    {O : Set (Rect n m)} (inv : InvariantSheet (gram T₀) σ O) : CommonMetric T₀ := by
  refine ⟨output ⁻¹' O,inv.1.preimage (output_smooth n m r).continuous,inv.2.1,
    (fun z => metric (σ z)),?_⟩
  intro f a loss T b bp t0 path
  have cont : ContinuousOn T (Icc 0 b) := fun t ht => (path t ht).2.continuousAt.continuousWithinAt
  let A t := a (output (T t))
  have ctl : Controlled T A 0 b :=
    ⟨cont,loss.2.1.continuous.comp_continuousOn ((output_smooth n m r).continuous.comp_continuousOn cont),fun t ht => (path t ht).2⟩
  have res := inv.2.2.2.2 r T A 0 b ctl (fun t ht => (path t ht).1)
    (by rw [t0];exact inv.2.2.1.symm) b ⟨bp,le_rfl⟩
  exact congrArg metric res.symm

end Overwide
end

section
namespace Overwide
open Matrix Finset
open scoped BigOperators Matrix.Norms.Elementwise

def bracket {n m : ℕ} (A B : Rect n m) := boost A*boost B-boost B*boost A

def upper {n m : ℕ} (A : Rect n n) : State n m := fromBlocks A 0 0 0
def lower {n m : ℕ} (A : Rect m m) : State n m := fromBlocks 0 0 0 A

theorem lie_blocks {n m : ℕ} {K : State n m} (h : K∈lie) :
    K.toBlocks₁₁.transpose= -K.toBlocks₁₁ ∧ K.toBlocks₂₂.transpose= -K.toBlocks₂₂ ∧
      K.toBlocks₂₁=K.toBlocks₁₂.transpose := by
  change K.transpose*J n m+J n m*K=0 at h
  let P := K.toBlocks₁₁
  let A := K.toBlocks₁₂
  let C := K.toBlocks₂₁
  let Q := K.toBlocks₂₂
  have eq : K=fromBlocks P A C Q := (fromBlocks_toBlocks K).symm
  rw [eq] at h
  unfold J at h
  simp only [Matrix.fromBlocks_transpose,fromBlocks_multiply,one_mul,mul_one,neg_mul,mul_neg,
    Matrix.zero_mul,Matrix.mul_zero,Matrix.one_mul,Matrix.mul_one,Matrix.neg_mul,Matrix.mul_neg,add_zero,zero_add,fromBlocks_add] at h
  have tl := congrArg Matrix.toBlocks₁₁ h
  have br := congrArg Matrix.toBlocks₂₂ h
  have bl := congrArg Matrix.toBlocks₂₁ h
  change P.transpose= -P ∧ Q.transpose= -Q ∧ C=A.transpose
  constructor
  · ext i j
    have e := congrFun (congrFun tl i) j
    change P j i+P i j=0 at e
    change P j i= -P i j;linarith
  constructor
  · ext i j
    have e := congrFun (congrFun br i) j
    change -Q j i+ -Q i j=0 at e
    change Q j i= -Q i j;linarith
  · ext i j
    have e := congrFun (congrFun bl i) j
    change A j i+ -C i j=0 at e
    change C i j=A j i;linarith

theorem elementary_upper {n m : ℕ} [NeZero m] (i j : Fin n) :
    bracket (m:=m) (single i 0 1) (single j 0 1)=upper (single i j 1-single j i 1) := by
  unfold bracket boost upper
  by_cases e : i=j
  · subst j;simp
  simp only [transpose_single,fromBlocks_multiply,zero_mul,mul_zero,add_zero,zero_add,
    Matrix.single_mul_single_same,one_mul,Matrix.single_mul_single_of_ne _ _ _ _ e,
    Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm e)]
  ext a b;cases a <;> cases b <;> simp [fromBlocks]

theorem elementary_lower {n m : ℕ} [NeZero n] (i j : Fin m) :
    bracket (n:=n) (single 0 i 1) (single 0 j 1)=lower (single i j 1-single j i 1) := by
  unfold bracket boost lower
  by_cases e : i=j
  · subst j;simp
  simp only [transpose_single,fromBlocks_multiply,zero_mul,mul_zero,add_zero,zero_add,
    Matrix.single_mul_single_same,one_mul,Matrix.single_mul_single_of_ne _ _ _ _ e,
    Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm e)]
  ext a b;cases a <;> cases b <;> simp [fromBlocks]

theorem skew_formula {n : ℕ} (A : Rect n n) (sk : A.transpose= -A) :
    A=∑ i,∑ j,(A i j/2) • (single i j 1-single j i 1) := by
  ext a b
  simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,mul_sub,sum_sub_distrib]
  have eq : (∑ i,∑ j,A i j/2*single i j (1:ℝ) a b)=A a b/2 := by simp [Matrix.single,ite_and,mul_ite]
  have sw : (∑ i,∑ j,A i j/2*single j i (1:ℝ) a b)=A b a/2 := by simp [Matrix.single,ite_and,mul_ite]
  rw [eq,sw]
  have neg := congrFun (congrFun sk a) b
  change A b a= -A a b at neg;linarith

theorem lie_generated {n m : ℕ} [NeZero n] [NeZero m] (S : Submodule ℝ (State n m))
    (bs : ∀ A : Rect n m,boost A∈S) (br : ∀ A B : Rect n m,bracket A B∈S) : lie≤S := by
  intro K kin
  obtain ⟨ps,qs,cs⟩ := lie_blocks kin
  have up := S.sum_mem (t:=univ) (fun (i : Fin n) _ => S.sum_mem (t:=univ)
    (fun (j : Fin n) _ => S.smul_mem (K.toBlocks₁₁ i j/2) (br (single i 0 1) (single j 0 1))))
  have lo := S.sum_mem (t:=univ) (fun (i : Fin m) _ => S.sum_mem (t:=univ)
    (fun (j : Fin m) _ => S.smul_mem (K.toBlocks₂₂ i j/2) (br (single 0 i 1) (single 0 j 1))))
  simp_rw [elementary_upper] at up
  simp_rw [elementary_lower] at lo
  have tu (v : Rect n n) (sv : v.transpose= -v) :
      (∑ i,∑ j,(v i j/2) • upper (m:=m) (single i j 1-single j i 1))=upper v := by
    have e := skew_formula v sv
    ext a b
    cases a <;> cases b <;> simp [upper,fromBlocks,Matrix.sum_apply,Matrix.smul_apply]
    rename_i i j;simpa [Matrix.sum_apply,Matrix.smul_apply] using (congrFun (congrFun e i) j).symm
  have tl (v : Rect m m) (sv : v.transpose= -v) :
      (∑ i,∑ j,(v i j/2) • lower (n:=n) (single i j 1-single j i 1))=lower v := by
    have e := skew_formula v sv
    ext a b
    cases a <;> cases b <;> simp [lower,fromBlocks,Matrix.sum_apply,Matrix.smul_apply]
    rename_i i j;simpa [Matrix.sum_apply,Matrix.smul_apply] using (congrFun (congrFun e i) j).symm
  rw [tu _ ps] at up
  rw [tl _ qs] at lo
  have eq : K=upper K.toBlocks₁₁+boost K.toBlocks₁₂+lower K.toBlocks₂₂ := by
    ext a b;cases a <;> cases b <;> simp [upper,lower,boost,fromBlocks]
    all_goals first | rfl | exact congrFun (congrFun cs _) _
  rw [eq];exact S.add_mem (S.add_mem up (bs _)) lo

theorem bracket_criterion {n m : ℕ} [NeZero n] [NeZero m] (H : State n m) (inj : Function.Injective (metricLin H))
    (br : ∀ A B : Rect n m, vel (bracket A B) H∈(horizMap H).range) : testedRank H=n*m := by
  apply (rank_criterion H inj).2.mpr
  apply le_antisymm _ (horiz_le H)
  rintro _ ⟨K,h,rfl⟩
  let S := (horizMap H).range.comap (action H)
  have bs (A : Rect n m) : boost A∈S := ⟨A,rfl⟩
  exact (lie_generated S bs br) h

end Overwide
end

section
namespace Overwide
open Matrix Finset Filter Set
open scoped BigOperators Topology Matrix.Norms.Elementwise ContDiff

def constraint {n m : ℕ} (σ : Rect n m → State n m) (H : State n m) := H-σ (product H)

theorem constraint_smooth {n m : ℕ} {σ : Rect n m → State n m} {H : State n m}
    (s : ContDiffAt ℝ ω σ (product H)) : ContDiffAt ℝ ω (constraint σ) H :=
  contDiffAt_id.sub (s.comp H (projLin n m).toContinuousLinearMap.contDiff.contDiffAt)

theorem constraint_direction {n m : ℕ} {σ : Rect n m → State n m} {H : State n m}
    (s : ContDiffAt ℝ ω σ (product H)) (B : State n m) :
    fderiv ℝ (constraint σ) H B=B-(fderiv ℝ σ (product H)) (product B) := by
  let π := (projLin n m).toContinuousLinearMap
  have g := (s.differentiableAt (by simp)).hasFDerivAt.comp H π.hasFDerivAt
  have e := (hasFDerivAt_id H).sub g
  change HasFDerivAt (constraint σ) _ H at e
  rw [e.fderiv];rfl

theorem horizontal_smooth {n m : ℕ} {A : Rect n m} {H : State n m} :
    ContDiffAt ℝ ω (horizontal A) H := (controlOperator A).contDiff.contDiffAt

theorem field_scalar_deriv {n m : ℕ} (B : Rect n m) (H : State n m) :
    HasFDerivAt (fun U => scalar B (product H) (product U))
      ((dotLin B).toContinuousLinearMap.comp (projLin n m).toContinuousLinearMap) H := by
  let π := (projLin n m).toContinuousLinearMap
  let L := (dotLin B).toContinuousLinearMap
  have e := (L.comp π).hasFDerivAt (x:=H) |>.sub_const (dot B (product H))
  have eq : (fun U => scalar B (product H) (product U))=fun U => L (π U)-dot B (product H) := by
    funext U;exact L.map_sub _ _
  rw [eq];exact e

theorem tangent_of_losses {n m r : ℕ} [NeZero n] [NeZero m] (T₀ : Factor n m r)
    (inj : Function.Injective (metricLin (gram T₀))) (common : CommonMetric T₀) :
    testedRank (gram T₀)=n*m := by
  let H := gram T₀
  obtain ⟨σ,sσ,germ⟩ := common_graph T₀ inj common
  let P := constraint σ
  have sm : ContDiffAt ℝ ω P H := constraint_smooth sσ
  let X (A : Rect n m) := horizontal A
  have sx (A : Rect n m) : ContDiffAt ℝ ω (X A) H := horizontal_smooth
  have jets (Y : State n m → State n m) (sy : ContDiffAt ℝ ω Y H) {f : Rect n m → ℝ} {a : Rect n m → Rect n m}
      (loss : SmoothLoss f a) (fy : ∀ U,Y U=horizontal (a (product U)) U) :
      along Y P H=0 ∧ along Y (along Y P) H=0 ∧ along Y (along Y (along Y P)) H=0 := by
    obtain ⟨T,t0,dt,agree⟩ := germ _ _ loss
    let c t := gram (T t)
    have c0 : c 0=H := congrArg gram t0
    have ode : ∀ᶠ t in 𝓝 0, HasDerivAt c (Y (c t)) t := by
      filter_upwards [dt] with t ht;rw [fy];exact gram_curve ht
    have zero : ∀ᶠ t in 𝓝 0, P (c t)=0 := agree.mono fun t eq => sub_eq_zero.mpr eq
    have a1 := along_zero_curve c0 ode sm zero
    have a2 := along_zero_curve c0 ode (smooth_along sy sm) a1
    have a3 := along_zero_curve c0 ode (smooth_along sy (smooth_along sy sm)) a2
    simpa only [c0] using And.intro a1.self_of_nhds (And.intro a2.self_of_nhds a3.self_of_nhds)
  have lin (A : Rect n m) := jets (X A) (sx A) (linear_loss A) (fun _ => rfl)
  have annihilate {A B : Rect n m} (non : dot B (metric H A)≠0) :
      fderiv ℝ P H (vel (bracket A B) H)=0 := by
    let f (U : State n m) := scalar B (product H) (product U)
    let Y U := X A U+f U • X B U
    have sh : ContDiffAt ℝ ω f H :=
      (dotLin B).toContinuousLinearMap.contDiff.contDiffAt.comp H
        ((projLin n m).toContinuousLinearMap.contDiff.contDiffAt.sub contDiffAt_const)
    have sy : ContDiffAt ℝ ω Y H := (sx A).add (sh.smul (sx B))
    have f0 : f H=0 := by simp [f,scalar,dot]
    have eqY (U : State n m) : Y U=horizontal (prescribed A B (product H) (product U)) U := by
      change (horizMap U A)+f U • horizMap U B=horizMap U (A+f U • B)
      rw [map_add,map_smul]
    have test := jets Y sy (quadratic_loss A B (product H)) eqY
    have ex : (fun U => X A U+X B U)=X (A+B) := funext fun U => ((horizMap U).map_add _ _).symm
    let M := along (X A) (along (X B) P) H
    let Q := along (X B) (along (X A) P) H
    have sym := mixed_second (sx A) (sx B) sm
    dsimp only at sym
    rw [ex,(lin _).2.1,(lin _).2.1,(lin _).2.1,zero_add,add_zero] at sym
    change 0=M+Q at sym
    have hom := perturbed_third (sx A) (sx B) sm sh f0 (lin B).1
    change along Y (along Y (along Y P)) H=
      along (X A) (along (X A) (along (X A) P)) H+along (X A) f H • (Q+M+M) at hom
    rw [test.2.2,(lin A).2.2,zero_add] at hom
    have deriv : along (X A) f H=dot B (metric H A) := by
      let L := (dotLin B).toContinuousLinearMap.comp (projLin n m).toContinuousLinearMap
      have d : HasFDerivAt f L H := field_scalar_deriv B H
      exact (congrArg (fun l : State n m →L[ℝ] ℝ => l (X A H)) d.fderiv).trans (congrArg (dot B) (metric_horizontal _ _))
    rw [deriv] at hom
    have v := (smul_eq_zero.mp hom.symm).resolve_left non
    have neg : Q+M=0 := (add_comm _ _).trans sym.symm
    rw [neg,zero_add] at v
    have q0 : Q=0 := by simpa [v] using sym.symm
    have e := along_commute (sx B) (sx A) sm
    change Q-M=_ at e
    rw [v,q0,sub_self] at e
    have derivX (A B : Rect n m) : along (X A) (X B) H=horizontal B (horizontal A H) := by
      let L := (show State n m →ₗ[ℝ] State n m from {
        toFun := horizontal B
        map_add' := by intro U V;unfold horizontal vel;rw [mul_add,add_mul,add_add_add_comm]
        map_smul' := by intro c V;unfold horizontal vel;rw [Matrix.mul_smul,Matrix.smul_mul,smul_add];rfl
        }).toContinuousLinearMap
      have d : HasFDerivAt (X B) L H := L.hasFDerivAt
      exact congrArg (fun l : State n m →L[ℝ] State n m => l (X A H)) d.fderiv
    rw [derivX,derivX] at e
    change 0=fderiv ℝ P H (vel (boost A) (vel (boost B) H)-vel (boost B) (vel (boost A) H)) at e
    rw [action_bracket] at e
    exact e.symm
  have every (A B : Rect n m) : fderiv ℝ P H (vel (bracket A B) H)=0 := by
    by_cases a0 : A=0
    · subst A;simp [bracket,show boost (0:Rect n m)=0 from boosts.map_zero,vel]
    by_cases nc : dot B (metric H A)=0
    · let C := metric H A
      have nz : C≠0 := by intro z;exact a0 (inj (show metricLin H A=metricLin H 0 by rw [map_zero];exact z))
      have cc : dot C C≠0 := fun e => nz (dot_definite C e)
      have s : dot (B+C) C≠0 := by rw [dot_add_left,nc,zero_add];exact cc
      have sum := annihilate (A:=A) (B:=B+C) s
      have base := annihilate (A:=A) (B:=C) cc
      have split : bracket A (B+C)=bracket A B+bracket A C := by
        unfold bracket;rw [show boost (B+C)=boost B+boost C from boosts.map_add _ _,mul_add,add_mul];abel
      rw [split,show vel (bracket A B+bracket A C) H=vel (bracket A B) H+vel (bracket A C) H from (action H).map_add _ _,map_add,base,add_zero] at sum
      exact sum
    · exact annihilate nc
  apply bracket_criterion H inj
  intro A B
  let V := vel (bracket A B) H
  obtain ⟨C,val⟩ := (LinearMap.injective_iff_surjective.mp inj) (product V)
  refine ⟨C,?_⟩
  have eq := (lin C).1
  change (fderiv ℝ (constraint σ) H) (horizontal C H)=0 at eq
  have eq' := every A B
  change (fderiv ℝ (constraint σ) H) V=0 at eq'
  rw [constraint_direction sσ,metric_horizontal] at eq
  rw [constraint_direction sσ] at eq'
  change metric H C=product V at val
  rw [val] at eq
  exact (sub_eq_zero.mp eq).trans (sub_eq_zero.mp eq').symm

end Overwide
end

section
namespace Overwide
open Matrix Filter Set
open scoped Topology Matrix.Norms.Elementwise ContDiff

/-- The rank criterion at the fixed overwide full-row-rank initialization.
The quantifier over losses allows every globally smooth autonomous loss. -/
theorem intrinsic_iff_rank {n m r : ℕ} [NeZero n] [NeZero m] (width : max n m<r)
    (U : Rect n r) (V : Rect m r) (u : LinearIndependent ℝ U) (v : LinearIndependent ℝ V) :
    CommonMetric (stack U V) ↔ testedRank (gram (stack U V))=n*m := by
  have inj := metric_inj U V u
  constructor
  · exact tangent_of_losses _ inj
  · intro eq
    obtain ⟨σ,O,inv⟩ := sheet_invariant _ inj eq
    exact common_from_sheet _ inv

/-- For each sheet the induced metric depends smoothly on product and control.
The invariance assertion includes every continuous control on each arc, so it
applies repeatedly at the endpoints of a finite concatenation. -/
theorem smooth_metric_for_concatenations {n m r : ℕ} [NeZero n] [NeZero m]
    (U : Rect n r) (V : Rect m r) (u : LinearIndependent ℝ U)
    (rank : testedRank (gram (stack U V))=n*m) :
    ∃ σ O,InvariantSheet (gram (stack U V)) σ O ∧ ∀ z∈O, ∀ A : Rect n m,
      ContDiffAt ℝ ∞ (fun p : Rect n m × Rect n m => metric (σ p.1) p.2) (z,A) := by
  obtain ⟨σ,O,inv⟩ := sheet_invariant _ (metric_inj U V u) rank
  refine ⟨σ,O,inv,?_⟩
  intro z hz A
  have c := (inv.2.2.2.1 z hz).1.of_le (by simp : (∞ : WithTop ℕ∞)≤ω)
  have s := c.comp (z,A) contDiffAt_fst
  apply contDiffAt_pi.mpr;intro i;apply contDiffAt_pi.mpr;intro j
  change ContDiffAt ℝ ∞ (fun p : Rect n m × Rect n m =>
    (∑ k,σ p.1 (.inl i) (.inl k)*p.2 k j)+(∑ k,p.2 i k*σ p.1 (.inr k) (.inr j))) (z,A)
  apply ContDiffAt.add
  · apply ContDiffAt.sum;intro k _
    exact (contDiffAt_pi.mp (contDiffAt_pi.mp s (.inl i)) (.inl k)).mul (by fun_prop)
  · apply ContDiffAt.sum;intro k _
    exact ContDiffAt.mul (by fun_prop) (contDiffAt_pi.mp (contDiffAt_pi.mp s (.inr k)) (.inr j))

end Overwide
end

section
namespace Overwide
open Matrix Finset
open scoped BigOperators Topology Matrix.Norms.Elementwise ContDiff

def factorPair {n m r : ℕ} (T V : Factor n m r) := ∑ a,∑ k,T a k*V a k

theorem factor_adjoint {n m r : ℕ} (A : Rect n m) (T V : Factor n m r) :
    dot A (product (V*T.transpose+T*V.transpose))=factorPair (boost A*T) V := by
  have top (i : Fin n) (k : Fin r) : (boost A*T) (.inl i) k=∑ j,A i j*T (.inr j) k := by
    simp [Matrix.mul_apply,Fintype.sum_sum_type,boost,Matrix.fromBlocks]
  have bottom (j : Fin m) (k : Fin r) : (boost A*T) (.inr j) k=∑ i,A i j*T (.inl i) k := by
    simp [Matrix.mul_apply,Fintype.sum_sum_type,boost,Matrix.fromBlocks]
  rw [dot_sum]
  change (∑ i,∑ j,A i j*((∑ k,V (.inl i) k*T (.inr j) k)+(∑ k,T (.inl i) k*V (.inr j) k)))=_
  unfold factorPair
  rw [Fintype.sum_sum_type]
  simp_rw [top,bottom,mul_add,mul_sum,sum_mul,sum_add_distrib]
  congr 1
  · apply sum_congr rfl;intro i _
    rw [sum_comm];apply sum_congr rfl;intro k _;apply sum_congr rfl;intro j _;ring
  · rw [sum_comm];apply sum_congr rfl;intro j _
    rw [sum_comm];apply sum_congr rfl;intro k _;apply sum_congr rfl;intro i _;ring

/-- The factor ODE is ordinary Euclidean gradient descent on the pulled-back
autonomous loss. This identity evaluates its Fréchet differential on every
factor perturbation. -/
theorem original_factor_gradient {n m r : ℕ} {f : Rect n m → ℝ} {a : Rect n m → Rect n m}
    (loss : SmoothLoss f a) (T V : Factor n m r) :
    fderiv ℝ (fun X => f (output X)) T V= -factorPair (boost (a (output T))*T) V := by
  have line : HasDerivAt (fun t : ℝ => T+t • V) V 0 := by
    apply hasDerivAt_pi.mpr;intro i;apply hasDerivAt_pi.mpr;intro j
    simpa only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,id_eq,one_mul] using
      ((hasDerivAt_id (0:ℝ)).mul_const (V i j)).const_add (T i j)
  have g := mul_curve line (transp_curve line)
  simp only [zero_smul,add_zero] at g
  have z := product_curve g
  have v := (loss.2.2 (output T)).comp_hasDerivAt_of_eq 0 z (by simp [output,gram])
  have d := (loss.1.comp ((output_smooth n m r).of_le (by simp))).differentiable (by simp) T
  have via := d.hasFDerivAt.comp_hasDerivAt_of_eq 0 line (by simp)
  have e := via.unique v
  change _=dot (-a (output T)) (product (V*T.transpose+T*V.transpose)) at e
  rw [dot_neg_left,factor_adjoint] at e
  exact e

end Overwide
end

section
namespace Overwide
open Matrix Finset
open scoped BigOperators

def diagonalState {n m : ℕ} (p : Fin n → ℝ) (q : Fin m → ℝ) : State n m :=
  fromBlocks (diagonal p) 0 0 (diagonal q)

theorem diagonal_metric {n m : ℕ} (p : Fin n → ℝ) (q : Fin m → ℝ) (A : Rect n m) (i : Fin n) (j : Fin m) :
    metric (diagonalState p q) A i j=(p i+q j)*A i j := by
  simp [metric,diagonalState,Matrix.diagonal_mul,Matrix.mul_diagonal];ring

theorem diagonal_metric_inj {n m : ℕ} {p : Fin n → ℝ} {q : Fin m → ℝ} (hp : ∀ i,0<p i) (hq : ∀ j,0<q j) :
    Function.Injective (metricLin (diagonalState p q)) := by
  intro A B h;ext i j
  have e := congrArg (fun C : Rect n m => C i j) h
  change metric (diagonalState p q) A i j=metric (diagonalState p q) B i j at e
  rw [diagonal_metric,diagonal_metric] at e
  exact (mul_right_inj' (add_pos (hp i) (hq j)).ne').mp e

theorem bracket_blocks {n m : ℕ} (A B : Rect n m) :
    bracket A B=fromBlocks (A*B.transpose-B*A.transpose) 0 0 (A.transpose*B-B.transpose*A) := by
  unfold bracket boost
  simp only [fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add]
  ext i j;cases i <;> cases j <;> simp [fromBlocks]

theorem scalar_blocks_pass {n m : ℕ} [NeZero n] [NeZero m] {p q : ℝ} (hp : 0<p) (hq : 0<q) :
    testedRank (diagonalState (n:=n) (m:=m) (fun _ => p) (fun _ => q))=n*m := by
  let H := diagonalState (n:=n) (m:=m) (fun _ => p) (fun _ => q)
  apply bracket_criterion H (diagonal_metric_inj (fun _ => hp) (fun _ => hq))
  intro A B
  have neg : (bracket A B).transpose= -bracket A B := by
    unfold bracket;rw [transpose_sub,transpose_mul,transpose_mul,boost_transpose,boost_transpose,neg_sub]
  have comm : bracket A B*H=H*bracket A B := by
    rw [bracket_blocks];unfold H diagonalState
    simp only [fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add]
    congr 1 <;> ext i j <;> simp [Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm]
  have zero : vel (bracket A B) H=0 := by unfold vel;rw [neg,Matrix.mul_neg,comm,add_neg_cancel]
  rw [zero];exact Submodule.zero_mem _

theorem diagonal_rotation {d : ℕ} (p : Fin d → ℝ) {i j : Fin d} (diff : p i≠p j) :
    (single i j 1-single j i 1)*diagonal p+diagonal p*(single i j (1:ℝ)-single j i 1).transpose≠0 := by
  intro eq
  have ne : i≠j := fun e => diff (congrArg p e)
  have val := congrArg (fun C : Rect d d => C i j) eq
  simp [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.single,ne,Ne.symm ne] at val
  exact diff (by linarith)

theorem anisotropic_blocks_fail {n m : ℕ} [NeZero n] [NeZero m] {p : Fin n → ℝ} {q : Fin m → ℝ}
    (hp : ∀ i,0<p i) (hq : ∀ j,0<q j) (distinct : (∃ i j,p i≠p j) ∨ ∃ i j,q i≠q j) :
    n*m<testedRank (diagonalState p q) := by
  let H := diagonalState p q
  have inj : Function.Injective (metricLin H) := diagonal_metric_inj hp hq
  have criterion := rank_criterion H inj
  apply lt_of_le_of_ne criterion.1
  intro eq
  have tang := criterion.2.mp eq.symm
  have fails (K : State n m) (mem : K∈lie) (abs : vel K H≠0) (pr : product (vel K H)=0) : False := by
    have v : vel K H∈tangent H := ⟨K,mem,rfl⟩
    rw [tang] at v
    obtain ⟨A,ha⟩ := v
    have e := congrArg product ha
    change product (horizontal A H)=product (vel K H) at e
    rw [metric_horizontal,pr] at e
    have a0 : A=0 := inj ((show metricLin H A=0 from e).trans (metricLin H).map_zero.symm)
    rw [a0,map_zero] at ha
    exact abs ha.symm
  rcases distinct with ⟨i,j,neq⟩|⟨i,j,neq⟩
  · let B : Rect n n := single i j 1-single j i 1
    have sk : B.transpose= -B := by simp [B,transpose_sub,transpose_single]
    have mem : upper (m:=m) B∈lie := by
      change (upper B).transpose*J n m+J n m*upper B=0
      simp [upper,J,fromBlocks_transpose,fromBlocks_multiply,sk,fromBlocks_add]
    have V : vel (upper B) H=upper (B*diagonal p+diagonal p*B.transpose) := by
      simp only [vel,upper,H,diagonalState,fromBlocks_transpose,fromBlocks_multiply,fromBlocks_add,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,Matrix.transpose_zero]
    apply fails _ mem
    · rw [V];intro e;apply diagonal_rotation p neq
      exact congrArg Matrix.toBlocks₁₁ e
    · rw [V];rfl
  · let B : Rect m m := single i j 1-single j i 1
    have sk : B.transpose= -B := by simp [B,transpose_sub,transpose_single]
    have mem : lower (n:=n) B∈lie := by
      change (lower B).transpose*J n m+J n m*lower B=0
      simp [lower,J,fromBlocks_transpose,fromBlocks_multiply,sk,fromBlocks_add]
    have V : vel (lower B) H=lower (B*diagonal q+diagonal q*B.transpose) := by
      simp only [vel,lower,H,diagonalState,fromBlocks_transpose,fromBlocks_multiply,fromBlocks_add,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,Matrix.transpose_zero]
    apply fails _ mem
    · rw [V];intro e;apply diagonal_rotation q neq
      exact congrArg Matrix.toBlocks₂₂ e
    · rw [V];rfl

end Overwide
end

section
namespace Overwide
open Matrix Finset
open scoped BigOperators

theorem realize_diagonal {n m r : ℕ} (width : n+m≤r) (p : Fin n → ℝ) (q : Fin m → ℝ)
    (hp : ∀ i,0<p i) (hq : ∀ j,0<q j) :
    ∃ U : Rect n r,∃ V : Rect m r,LinearIndependent ℝ U ∧ LinearIndependent ℝ V ∧
      gram (stack U V)=diagonalState p q := by
  let e : Ix n m ↪ Fin r := finSumFinEquiv.toEmbedding.trans (Fin.castLEEmb width)
  let w : Ix n m → ℝ := Sum.elim p q
  let T (i : Ix n m) (k : Fin r) : ℝ := if k=e i then Real.sqrt (w i) else 0
  let U : Rect n r := fun i => T (.inl i)
  let V : Rect m r := fun j => T (.inr j)
  have pos (i : Ix n m) : 0<w i := by cases i with | inl j => exact hp j | inr j => exact hq j
  have independent : LinearIndependent ℝ T := by
    apply Fintype.linearIndependent_iff.mpr
    intro g h i
    have c := congrFun h (e i)
    simp [T,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_ite,e.injective.eq_iff] at c
    exact c.resolve_right (Real.sqrt_pos.2 (pos i)).ne'
  refine ⟨U,V,independent.comp Sum.inl Sum.inl_injective,independent.comp Sum.inr Sum.inr_injective,?_⟩
  have d : gram (stack U V)=diagonal w := by
    ext i j
    have id (a : Ix n m) : stack U V a=T a := by cases a <;> rfl
    change ∑ k,stack U V i k*stack U V j k=diagonal w i j
    simp only [id,T]
    rw [sum_eq_single (e i)]
    · by_cases ij : i=j
      · subst j;simp [←sq,Real.sq_sqrt (pos i).le]
      · simp [ij,Matrix.diagonal_apply_ne _ ij,e.injective.ne ij]
    · intro k _ ne;simp [ne]
    · simp
  rw [d]
  ext i j;cases i <;> cases j <;> simp [diagonalState,fromBlocks,diagonal_apply,w]

end Overwide
end
