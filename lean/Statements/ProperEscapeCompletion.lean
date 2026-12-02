module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus

@[expose] public section
noncomputable section

section
namespace CompletionEscape
open Matrix Finset
open scoped BigOperators

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

def Orth {d : ℕ} (Q : Mat d) := Q.transpose*Q=1 ∧ Q*Q.transpose=1

def fromFrame {d : ℕ} (U X V : Mat d) := U*X*V.transpose
def inFrame {d : ℕ} (U X V : Mat d) := U.transpose*X*V

def pairing {d : ℕ} (A B : Mat d) := ∑ i, ∑ j,A i j * B i j

theorem frame_inverse {d : ℕ} {U V : Mat d} (hu : Orth U) (hv : Orth V) (X : Mat d) :
    inFrame U (fromFrame U X V) V=X := by
  unfold inFrame fromFrame
  calc
    _ = (U.transpose*U)*X*(V.transpose*V) := by noncomm_ring
    _ = _ := by rw [hu.1,hv.1,one_mul,mul_one]

theorem frame_inverse' {d : ℕ} {U V : Mat d} (hu : Orth U) (hv : Orth V) (X : Mat d) :
    fromFrame U (inFrame U X V) V=X := by
  unfold inFrame fromFrame
  calc
    _ = (U*U.transpose)*X*(V*V.transpose) := by noncomm_ring
    _ = _ := by rw [hu.2,hv.2,one_mul,mul_one]

theorem pairing_trace {d : ℕ} (A B : Mat d) : pairing A B=(A.transpose*B).trace := by
  unfold pairing Matrix.trace
  simp only [Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply]
  exact Finset.sum_comm

theorem pairing_from {d : ℕ} {U V : Mat d} (hu : Orth U) (hv : Orth V) (X Y : Mat d) :
    pairing (fromFrame U X V) (fromFrame U Y V)=pairing X Y := by
  rw [pairing_trace,pairing_trace]
  simp only [fromFrame,Matrix.transpose_mul,Matrix.transpose_transpose]
  rw [show V*(X.transpose*U.transpose)*(U*Y*V.transpose)=V*(X.transpose*Y)*V.transpose by
    calc
      _ = V*(X.transpose*(U.transpose*U)*Y)*V.transpose := by noncomm_ring
      _ = _ := by rw [hu.1,mul_one]]
  rw [Matrix.trace_mul_cycle, hv.1,one_mul]

theorem frame_adjoint {d : ℕ} {U V : Mat d} (hu : Orth U) (hv : Orth V) (X Y : Mat d) :
    pairing X (fromFrame U Y V)=pairing (inFrame U X V) Y := by
  rw [←pairing_from hu hv (inFrame U X V) Y,frame_inverse' hu hv]

theorem orth_entry {d : ℕ} {U : Mat d} (hu : Orth U) (i j : Fin d) : |U i j|≤1 := by
  have e := congrFun (congrFun hu.1 j) j
  rw [Matrix.one_apply_eq] at e
  simp only [Matrix.mul_apply,Matrix.transpose_apply] at e
  have h := Finset.single_le_sum (f:=fun k => U k j*U k j) (fun k _ => mul_self_nonneg _) (Finset.mem_univ i)
  rw [e] at h
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (U i j+1)],by nlinarith [sq_nonneg (U i j-1)]⟩

theorem diag_norm {d : ℕ} (s : Fin d → ℝ) : pairing (diagonal s) (diagonal s)=∑ i,(s i)^2 := by
  unfold pairing
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp [pow_two]
  · intro j _ ne;simp [Matrix.diagonal_apply_ne _ ne.symm]
  · simp

theorem singular_frames {d N : ℕ} (n0 : 0<N) (W : Mat d) (inv : W.det≠0) :
    ∃ U V : Mat d, ∃ s : Fin d → ℝ, Orth U ∧ Orth V ∧ (∀ i,0<s i) ∧
      W=fromFrame U (diagonal (fun i => s i^N)) V := by
  let H := W.transpose*W
  have pos : H.PosSemidef := by simpa only [H,Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self W
  let v := pos.isHermitian.eigenvalues
  let Q := pos.isHermitian.eigenvectorUnitary
  let V : Mat d := Q
  have vvL : V.transpose*V=1 := by
    simpa only [V,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using Unitary.coe_star_mul_self Q
  have vv : Orth V := ⟨vvL,mul_eq_one_comm.mp vvL⟩
  have eig : V.transpose*H*V=diagonal v := by
    simpa [V,Q,v,Unitary.conjStarAlgAut_star_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using pos.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have all : ∀ i,0<v i := by
    have detne : H.det≠0 := by simp [H,Matrix.det_mul,inv]
    have prod : H.det=∏ i,v i := by
      simpa [v] using pos.isHermitian.det_eq_prod_eigenvalues
    rw [prod] at detne
    exact fun i => lt_of_le_of_ne (pos.eigenvalues_nonneg i)
      (.symm (Finset.prod_ne_zero_iff.mp detne i (Finset.mem_univ i)))
  let z (i : Fin d) := Real.sqrt (v i)
  let s (i : Fin d) := (z i)^(1/(N:ℝ))
  have np : (N:ℝ)≠0 := by exact_mod_cast n0.ne'
  have zp (i) : 0<z i := Real.sqrt_pos.mpr (all i)
  have sn (i) : s i^N=z i := by
    dsimp [s];rw [←Real.rpow_natCast,←Real.rpow_mul (zp i).le,div_mul_cancel₀ _ np,Real.rpow_one]
  let A := diagonal (fun i => (z i)⁻¹)
  let U := W*V*A
  have tr : A.transpose=A := Matrix.diagonal_transpose _
  have unit : U.transpose*U=1 := by
    calc
      _ = A*(V.transpose*H*V)*A := by simp only [U,Matrix.transpose_mul,tr,H];noncomm_ring
      _ = 1 := by
        rw [eig]
        dsimp [A]
        rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
        ext i j
        by_cases same : i=j
        · subst j
          have sq := Real.sq_sqrt (all i).le
          change z i^2=v i at sq
          simp [←sq,pow_two,(zp i).ne',mul_assoc]
        · simp [Matrix.diagonal_apply_ne _ same,Matrix.one_apply_ne same]
  have ua : Orth U := ⟨unit,mul_eq_one_comm.mp unit⟩
  refine ⟨U,V,s,ua,vv,fun i => Real.rpow_pos_of_pos (zp i) _,?_⟩
  have ds : A*diagonal (fun i => s i^N)=1 := by
    dsimp [A];rw [Matrix.diagonal_mul_diagonal]
    simp [sn,fun i => (zp i).ne']
  unfold fromFrame U
  calc
    W = W*(V*V.transpose) := by rw [vv.2,mul_one]
    _ = W*V*(A*diagonal (fun i => s i^N))*V.transpose := by rw [ds,mul_one,mul_assoc]
    _ = _ := by noncomm_ring

end CompletionEscape
end

section
namespace CompletionEscape
open Finset
open scoped BigOperators

def dividedPower (N : ℕ) (x y : ℝ) := ∑ k∈range N,x^k*y^(N-1-k)

def dividedDeriv (N : ℕ) (x y : ℝ) := ∑ k∈range N,(k:ℝ)*x^(k-1)*y^(N-1-k)

def indexPairs (d : ℕ) := (univ : Finset (Fin d × Fin d)).filter (fun q => q.1<q.2)

def entropyPoly {d : ℕ} (N : ℕ) (values : Fin d → ℝ) :=
  ∏ q∈indexPairs d,dividedPower N (values q.1) (values q.2)

theorem divided_nonnegative {N : ℕ} {x y : ℝ} (hx : 0≤x) (hy : 0≤y) : 0≤dividedPower N x y :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hx _) (pow_nonneg hy _)

theorem divided_pos {N : ℕ} (hN : 2≤N) {x y : ℝ} (hx : 0≤x) (hy : 0≤y) :
    0<dividedPower N x y ↔ 0<x ∨ 0<y := by
  constructor
  · intro h
    by_contra! no
    obtain ⟨rfl,rfl⟩ := And.intro (le_antisymm no.1 hx) (le_antisymm no.2 hy)
    have ez (k : ℕ) (hk : k∈range N) : (0:ℝ)^k*0^(N-1-k)=0 := by
      by_cases z : k=0
      · simp [z,zero_pow (by omega : N-1≠0)]
      · simp [zero_pow z]
    unfold dividedPower at h
    rw [Finset.sum_eq_zero ez] at h;exact (lt_irrefl _ h)
  · intro which
    apply Finset.sum_pos' (fun _ _ => mul_nonneg (pow_nonneg hx _) (pow_nonneg hy _))
    rcases which with xp|yp
    · exact ⟨N-1,mem_range.mpr (by omega),by simpa using pow_pos xp (N-1)⟩
    · exact ⟨0,mem_range.mpr (by omega),by simpa using pow_pos yp (N-1)⟩

theorem divided_deriv_at (N : ℕ) (x y : ℝ) : HasDerivAt (fun z => dividedPower N z y) (dividedDeriv N x y) x := by
  apply HasDerivAt.fun_sum
  intro k _
  have h := ((hasDerivAt_id x).pow k).mul_const (y^(N-1-k))
  change HasDerivAt (fun z : ℝ => z^k*y^(N-1-k)) (_*y^(N-1-k)) x at h
  simpa only [id_eq,mul_one] using h

theorem divided_deriv_pos {N : ℕ} (hN : 2≤N) {x y : ℝ} (hx : 0≤x) (hy : 0≤y)
    (some : 0<x ∨ 0<y) : 0<dividedDeriv N x y := by
  apply Finset.sum_pos' (fun k _ => by positivity)
  rcases some with xp|yp
  · refine ⟨N-1,mem_range.mpr (by omega),?_⟩
    have k : 0<((N-1:ℕ):ℝ) := by exact_mod_cast (by omega : 0<N-1)
    simp only [Nat.sub_self,pow_zero,mul_one]
    exact mul_pos k (pow_pos xp _)
  · refine ⟨1,mem_range.mpr (by omega),?_⟩
    simpa using pow_pos yp (N-1-1)

theorem divided_scale (N : ℕ) (s x y : ℝ) : dividedPower N (s*x) (s*y)=s^(N-1)*dividedPower N x y := by
  unfold dividedPower;rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have kN : k<N := mem_range.mp hk
  have e : k+(N-1-k)=N-1 := by omega
  rw [mul_pow,mul_pow,← e]
  rw [pow_add]
  have eq : k+(N-1-k)-k=N-1-k := by omega
  rw [eq];ring

theorem entropy_nonnegative {d N : ℕ} {values : Fin d → ℝ} (h : ∀ i,0≤values i) : 0≤entropyPoly N values :=
  Finset.prod_nonneg fun _ _ => divided_nonnegative (h _) (h _)

theorem entropy_pos {d N : ℕ} (hN : 2≤N) {values : Fin d → ℝ} (h : ∀ i,0≤values i) :
    0<entropyPoly N values ↔ ∀ i j : Fin d,i<j → 0<values i ∨ 0<values j := by
  constructor
  · intro all i j ord
    have mem : (i,j)∈indexPairs d := by simp [indexPairs,ord]
    apply (divided_pos hN (h i) (h j)).1
    have nz := Finset.prod_ne_zero_iff.mp all.ne' (i,j) mem
    exact lt_of_le_of_ne (divided_nonnegative (h i) (h j)) (Ne.symm nz)
  · intro all
    apply Finset.prod_pos
    intro q hq
    exact (divided_pos hN (h _) (h _)).2 (all _ _ (mem_filter.mp hq).2)

theorem entropy_scale {d : ℕ} (N : ℕ) (values : Fin d → ℝ) (s : ℝ) :
    entropyPoly N (fun i => s*values i)=s^((N-1)*(indexPairs d).card)*entropyPoly N values := by
  simp only [entropyPoly,divided_scale,Finset.prod_mul_distrib,Finset.prod_const,pow_mul]

end CompletionEscape
end

section
namespace CompletionEscape
open Finset
open scoped BigOperators

theorem divided_comm (N : ℕ) (x y : ℝ) : dividedPower N x y=dividedPower N y x := by
  unfold dividedPower
  rw [←Finset.sum_range_reflect (fun k => y^k*x^(N-1-k)) N]
  apply Finset.sum_congr rfl
  intro k hk
  have r : N-1-(N-1-k)=k := by have := mem_range.mp hk;omega
  rw [r,mul_comm]

def share (N : ℕ) (x y : ℝ) := ∑ k∈range N,(k:ℝ)*(x^k*y^(N-1-k))

theorem mul_dividedDeriv (N : ℕ) (x y : ℝ) : x*dividedDeriv N x y=share N x y := by
  unfold dividedDeriv share
  rw [mul_sum]
  apply Finset.sum_congr rfl;intro k _
  cases k with
  | zero => simp
  | succ k => rw [Nat.succ_sub_one,pow_succ x];ring

theorem shared_degree (N : ℕ) (x y : ℝ) :
    x*dividedDeriv N x y+y*dividedDeriv N y x=(N-1:ℕ)*dividedPower N x y := by
  rw [mul_dividedDeriv,mul_dividedDeriv]
  unfold share dividedPower
  rw [←Finset.sum_range_reflect (fun k => (k:ℝ)*(y^k*x^(N-1-k))) N,
    ←Finset.sum_add_distrib,mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have kN := mem_range.mp hk
  have r : N-1-(N-1-k)=k := by omega
  rw [r,Nat.cast_sub (by omega : k≤N-1)]
  ring

def coordSlope {d : ℕ} (N : ℕ) (v : Fin d → ℝ) (i : Fin d) :=
  ∑ q∈indexPairs d, ((if q.1=i then dividedDeriv N (v q.1) (v q.2) else 0)+
    (if q.2=i then dividedDeriv N (v q.2) (v q.1) else 0))/dividedPower N (v q.1) (v q.2)

theorem slope_degree {d N : ℕ} (v : Fin d → ℝ) (good : entropyPoly N v≠0) :
    (∑ i,v i*coordSlope N v i)=((indexPairs d).card:ℝ)*(N-1:ℕ) := by
  simp only [coordSlope,mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _q∈indexPairs d,((N-1:ℕ):ℝ) := by
      apply Finset.sum_congr rfl
      intro q hq
      have nz := Finset.prod_ne_zero_iff.mp good q hq
      let a := dividedDeriv N (v q.1) (v q.2)
      let b := dividedDeriv N (v q.2) (v q.1)
      let z := dividedPower N (v q.1) (v q.2)
      change (∑ i,v i*(((if q.1=i then a else 0)+(if q.2=i then b else 0))/z))=_
      simp only [mul_div_assoc']
      rw [←Finset.sum_div]
      simp only [mul_add,Finset.sum_add_distrib,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
      exact (div_eq_iff nz).mpr (shared_degree _ _ _)
    _ = _ := by simp

theorem slope_continuousAt {d : ℕ} (N : ℕ) (i : Fin d) (v : Fin d → ℝ)
    (good : entropyPoly N v≠0) : ContinuousAt (fun w => coordSlope N w i) v := by
  apply tendsto_finsetSum
  intro q hq
  apply ContinuousAt.div
  · apply ContinuousAt.add <;> split_ifs <;> first | exact continuousAt_const | (unfold dividedDeriv; fun_prop)
  · unfold dividedPower; fun_prop
  · exact Finset.prod_ne_zero_iff.mp good q hq

theorem slope_pos {d N : ℕ} (hd : 2≤d) (hN : 2≤N) (v : Fin d → ℝ)
    (non : ∀ i,0≤v i) (good : 0<entropyPoly N v) (i : Fin d) : 0<coordSlope N v i := by
  let T (q : Fin d × Fin d) := ((if q.1=i then dividedDeriv N (v q.1) (v q.2) else 0)+
    (if q.2=i then dividedDeriv N (v q.2) (v q.1) else 0))/dividedPower N (v q.1) (v q.2)
  have ne (q : Fin d × Fin d) (hq : q∈indexPairs d) : 0<dividedPower N (v q.1) (v q.2) := by
    exact lt_of_le_of_ne (divided_nonnegative (non _) (non _))
      (.symm (Finset.prod_ne_zero_iff.mp good.ne' q hq))
  have nn (j k : Fin d) : 0≤dividedDeriv N (v j) (v k) :=
    Finset.sum_nonneg (fun m _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (non _) _))
      (pow_nonneg (non _) _))
  have valid : ∀ q∈indexPairs d,0≤T q := by
    intro q hq
    exact div_nonneg (add_nonneg (ite_nonneg (nn _ _) le_rfl)
      (ite_nonneg (nn _ _) le_rfl)) (ne q hq).le
  have other : ∃ j : Fin d, i≠j := by
    by_cases i0 : i.val=0
    · exact ⟨⟨1,by omega⟩,by intro eq;have e := congrArg Fin.val eq;change i.val=1 at e;omega⟩
    · exact ⟨⟨0,by omega⟩,by intro eq;exact i0 (congrArg Fin.val eq)⟩
  obtain ⟨j,ij⟩ := other
  apply Finset.sum_pos' valid
  rcases lt_or_gt_of_ne ij with h|h
  · have mem : (i,j)∈indexPairs d := by simp [indexPairs,h]
    have some := (divided_pos hN (non i) (non j)).mp (ne _ mem)
    exact ⟨(i,j),mem,by simpa [T,Ne.symm ij] using div_pos (divided_deriv_pos hN (non i) (non j) some) (ne _ mem)⟩
  · have mem : (j,i)∈indexPairs d := by simp [indexPairs,h]
    have some := (divided_pos hN (non j) (non i)).mp (ne _ mem)
    exact ⟨(j,i),mem,by simpa [T,Ne.symm ij] using div_pos (divided_deriv_pos hN (non i) (non j) some.symm) (ne _ mem)⟩

end CompletionEscape
end

section
namespace CompletionEscape
open Matrix Finset Polynomial
open scoped BigOperators

def spectrumSum (N : ℕ) (m : Multiset ℝ) :=
  (m.map fun x => (m.map fun y => Real.log (dividedPower N x y)).sum).sum -
  (m.map fun x => Real.log (dividedPower N x x)).sum

def matrixEntropy {d : ℕ} (N : ℕ) (W : Mat d) :=
  spectrumSum N (((W.transpose*W).charpoly.roots).map (fun x : ℝ => x^(1/(N:ℝ))))/4

def diagonalLoss {d : ℕ} (W : Mat d) := (∑ i,(W i i-1)^2)/2
def freeEnergy {d : ℕ} (N : ℕ) (β : ℝ) (W : Mat d) := diagonalLoss W - matrixEntropy N W/β
def residual {d : ℕ} (W : Mat d) := diagonal (fun i => W i i-1)

theorem orth_gram {d : ℕ} {U V : Mat d} (hu : Orth U) (v : Fin d → ℝ) :
    (fromFrame U (diagonal v) V).transpose*(fromFrame U (diagonal v) V)=
      V*(diagonal (fun i => (v i)^2))*V.transpose := by
  simp only [fromFrame,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.diagonal_transpose]
  calc
    _ = V*(diagonal v*(U.transpose*U)*diagonal v)*V.transpose := by noncomm_ring
    _ = _ := by rw [hu.1,mul_one,Matrix.diagonal_mul_diagonal];simp [pow_two]

theorem rotated_charpoly {d : ℕ} {U : Mat d} (hu : Orth U) (A : Mat d) :
    (U*A*U.transpose).charpoly=A.charpoly := by
  rw [Matrix.charpoly_mul_comm,←mul_assoc,hu.1,one_mul]

theorem rotate_gram_charpoly {d : ℕ} {U V : Mat d} (hu : Orth U) (hv : Orth V) (A : Mat d) :
    ((fromFrame U A V).transpose*fromFrame U A V).charpoly=(A.transpose*A).charpoly := by
  unfold fromFrame
  rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_mul]
  rw [show V*(A.transpose*U.transpose)*(U*A*V.transpose)=V*(A.transpose*A)*V.transpose by
    calc
      _ = V*(A.transpose*(U.transpose*U)*A)*V.transpose := by noncomm_ring
      _ = _ := by rw [hu.1,mul_one]]
  exact rotated_charpoly hv _

theorem entropy_invariant {d : ℕ} (N : ℕ) {U V : Mat d} (hu : Orth U) (hv : Orth V) (A : Mat d) :
    matrixEntropy N (fromFrame U A V)=matrixEntropy N A := by
  unfold matrixEntropy; rw [rotate_gram_charpoly hu hv]

theorem frame_roots {d : ℕ} {U V : Mat d} (hu : Orth U) (hv : Orth V) (v : Fin d → ℝ) :
    (((fromFrame U (diagonal v) V).transpose*(fromFrame U (diagonal v) V)).charpoly).roots =
      univ.val.map (fun i => (v i)^2) := by
  rw [orth_gram hu,rotated_charpoly hv,Matrix.charpoly_diagonal]
  simpa only [Multiset.map_map,Function.comp_def,Finset.prod] using Polynomial.roots_multiset_prod_X_sub_C (univ.val.map (fun i => (v i)^2))

theorem pair_sum {d : ℕ} (N : ℕ) (v : Fin d → ℝ) :
    spectrumSum N (univ.val.map v)=2*∑ q∈indexPairs d,Real.log (dividedPower N (v q.1) (v q.2)) := by
  let f (i j : Fin d) := Real.log (dividedPower N (v i) (v j))
  let tri (i j : Fin d) := if i<j then f i j else 0
  have sym (i j : Fin d) : f i j=f j i := congrArg Real.log (divided_comm N _ _)
  have split (i j : Fin d) : f i j=tri i j+tri j i+(if i=j then f i i else 0) := by
    rcases lt_trichotomy i j with l|eq|r
    · simp [tri,l,l.not_gt,l.ne]
    · subst j;simp [tri]
    · simp [tri,r,r.not_gt,r.ne',sym i j]
  have total : ∑ i,∑ j,f i j = (∑ i,∑ j,tri i j) + (∑ j,∑ i,tri i j) + ∑ i,f i i := by
    conv_lhs => arg 2;intro i;arg 2;intro j;rw [split i j]
    simp [Finset.sum_add_distrib]
  have h : (∑ i,∑ j,tri i j)=∑ q∈indexPairs d,Real.log (dividedPower N (v q.1) (v q.2)) := by
    simp only [indexPairs,Finset.sum_filter,Fintype.sum_prod_type,tri,f]
  unfold spectrumSum
  simp only [Multiset.map_map,Function.comp_def]
  change (∑ i,∑ j,f i j) -∑ i,f i i=_
  rw [total,←h,Finset.sum_comm (f:=fun j i => tri i j)]
  ring

theorem entropy_in_frame {d N : ℕ} (n0 : 0<N) {U V : Mat d} (hu : Orth U) (hv : Orth V)
    (s : Fin d → ℝ) (non : ∀ i,0≤s i) :
    matrixEntropy N (fromFrame U (diagonal (fun i => s i^N)) V)=
      (∑ q∈indexPairs d,Real.log (dividedPower N ((s q.1)^2) ((s q.2)^2)))/2 := by
  unfold matrixEntropy
  rw [frame_roots hu hv,Multiset.map_map]
  have np : (N:ℝ)≠0 := by exact_mod_cast n0.ne'
  have eq (i : Fin d) : ((s i^N)^2)^(1/(N:ℝ))=s i^2 := by
    rw [show (s i^N)^2=(s i^2)^N by rw [←pow_mul,←pow_mul,Nat.mul_comm]]
    rw [←Real.rpow_natCast,←Real.rpow_mul (sq_nonneg _),mul_one_div_cancel np,Real.rpow_one]
  change spectrumSum N (univ.val.map (fun i => ((s i^N)^2)^(1/(N:ℝ))))/4=_
  simp_rw [eq]
  rw [pair_sum];ring

end CompletionEscape
end

section
namespace CompletionEscape
open Matrix Finset
open scoped BigOperators

theorem minor_bound {ι : Type*} {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (i j : ι) :
    (A i j)^2 ≤ A i i*A j j := by
  let e : Fin 2 → ι := ![i,j]
  have d := (hA.submatrix e).det_nonneg
  have sym : A j i=A i j := by simpa using hA.isHermitian.apply i j
  rw [Matrix.det_fin_two] at d
  change 0≤ A i i*A j j-A i j*A j i at d
  rw [sym] at d
  nlinarith

theorem offdiag_bound {x a b u v : ℝ} (hu : u≠0) (hv : v≠0)
    (left : (u*x)^2≤u*a*(v*b)) (right : (v*x)^2≤u*a*(v*b)) :
    x^2≤|a| * |b| := by
  let M := |a| * |b|
  have m0 : 0≤M := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have h : u*a*(v*b) ≤ |u| * |v| *M := by
    apply (le_abs_self _).trans_eq
    dsimp [M];simp only [abs_mul];ring
  rcases le_total |u| |v| with uv|vu
  · have vpos : 0 < |v| * |v| := mul_pos (abs_pos.mpr hv) (abs_pos.mpr hv)
    apply (mul_le_mul_iff_left₀ vpos).mp
    have le := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right uv (abs_nonneg v)) m0
    change _ ≤ |v| * |v| *M at le
    calc
      _ = (v*x)^2 := by nlinarith [congrArg (· * x^2) (sq_abs v)]
      _ ≤ _ := right.trans h
      _ ≤ _ := le.trans_eq (by ring)
  · have upos : 0 < |u| * |u| := mul_pos (abs_pos.mpr hu) (abs_pos.mpr hu)
    apply (mul_le_mul_iff_left₀ upos).mp
    have le := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left vu (abs_nonneg u)) m0
    calc
      _ = (u*x)^2 := by nlinarith [congrArg (· * x^2) (sq_abs u)]
      _ ≤ _ := left.trans h
      _ ≤ _ := le.trans_eq (by ring)

/-- Positivity on both sides of the product controls every matrix entry by the two
diagonal entries. The kernel implication holds at a stationary factor tuple when
the entropy derivative in its first Gram matrix is positive definite. -/
theorem critical_entries {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ)
    (left : ((Matrix.diagonal (fun i => W i i-1))*W.transpose).PosSemidef)
    (right : (W.transpose*(Matrix.diagonal (fun i => W i i-1))).PosSemidef)
    (ker : ∀ i, W i i=1 → ∀ j,W j i=0) (i j : Fin d) :
    (W i j)^2 ≤ |W i i| * |W j j| := by
  have nz (k : Fin d) : W k k-1 ≠0 := by
    intro eq
    have one : W k k=1 := by linarith
    linarith [ker k one k]
  have l := minor_bound left j i
  have r := minor_bound right j i
  simp only [Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.transpose_apply] at l r
  rw [mul_comm |W i i| |W j j|]
  apply offdiag_bound (nz j) (nz i)
  · exact l
  · nlinarith [r]

theorem diagonal_bound {d : ℕ} {a : Fin d → ℝ} {k : ℝ}
    (radial : (∑ i,a i*(1-a i))+k=0) (j : Fin d) :
    |a j| ≤ 1+Real.sqrt (k+d/4) := by
  have eq (i : Fin d) : (a i-1/2)^2=1/4-a i*(1-a i) := by ring
  have all : (∑ i,(a i-1/2)^2)=k+d/4 := by
    simp_rw [eq,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith
  have le := Finset.single_le_sum (f:=fun i => (a i-1/2)^2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  rw [all] at le
  have root := Real.sq_sqrt ((sq_nonneg _).trans le)
  have s := Real.sqrt_nonneg (k+d/4)
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg (a j-1/2),sq_nonneg (a j),le,root,
    sq_nonneg (a j-1/2-Real.sqrt (k+d/4)),sq_nonneg (a j-1/2+Real.sqrt (k+d/4))]

theorem critical_uniform_bound {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) {k : ℝ}
    (left : ((Matrix.diagonal (fun i => W i i-1))*W.transpose).PosSemidef)
    (right : (W.transpose*(Matrix.diagonal (fun i => W i i-1))).PosSemidef)
    (ker : ∀ i, W i i=1 → ∀ j,W j i=0) (radial : (∑ i,W i i*(1-W i i))+k=0) (i j : Fin d) :
    |W i j|≤1+Real.sqrt (k+d/4) := by
  have h := critical_entries W left right ker i j
  have m := mul_le_mul (diagonal_bound radial i) (diagonal_bound radial j) (abs_nonneg _) (by positivity)
  have b := (abs_nonneg (W i j))
  apply (sq_le_sq₀ b (by positivity)).mp
  rw [sq_abs]; nlinarith

end CompletionEscape
end

section
namespace CompletionEscape
open Matrix Finset
open scoped BigOperators

abbrev Datum (d : ℕ) := Mat d × Mat d × (Fin d → ℝ)
def endProduct {d : ℕ} (N : ℕ) (z : Datum d) :=
  fromFrame z.1 (diagonal (fun i => z.2.2 i^N)) z.2.1
def gramVals {d : ℕ} (z : Datum d) (i : Fin d) := (z.2.2 i)^2
def frameResidual {d : ℕ} (N : ℕ) (z : Datum d) :=
  inFrame z.1 (residual (endProduct N z)) z.2.1
def weight {d : ℕ} (N k : ℕ) (s : Fin d → ℝ) (i j : Fin d) := s i^k*s j^(N-1-k)
def factorField {d : ℕ} (N : ℕ) (β : ℝ) (z : Datum d) (k : Fin N) (i j : Fin d) :=
  weight N k z.2.2 i j * frameResidual N z i j -
    if i=j then z.2.2 i*coordSlope N (gramVals z) i/(N*β) else 0
def dissipation {d : ℕ} (N : ℕ) (β : ℝ) (z : Datum d) :=
  ∑ k, ∑ i,∑ j,(factorField N β z k i j)^2
def depthConstant (N d : ℕ) (β : ℝ) := ((indexPairs d).card:ℝ)*(N-1:ℕ)/(N*β)

theorem field_zero {d N : ℕ} {β : ℝ} {z : Datum d} (zero : dissipation N β z=0)
    (k : Fin N) (i j : Fin d) : factorField N β z k i j=0 := by
  have r1 (k : Fin N) (i : Fin d) : 0≤∑ j,(factorField N β z k i j)^2 := sum_nonneg fun j _ => sq_nonneg _
  have r2 (k : Fin N) : 0≤∑ i,∑ j,(factorField N β z k i j)^2 := sum_nonneg fun i _ => r1 _ _
  have a := single_le_sum (fun j (_ : j∈univ) => sq_nonneg (factorField N β z k i j)) (mem_univ j)
  have b := single_le_sum (fun i (_ : i∈univ) => r1 k i) (mem_univ i)
  have c := single_le_sum (fun k (_ : k∈univ) => r2 k) (mem_univ k)
  change _ ≤ dissipation N β z at c
  nlinarith [a.trans (b.trans (c.trans_eq zero)),sq_nonneg (factorField N β z k i j)]

theorem stationary_entries {d N : ℕ} (d2 : 2≤d) (n2 : 2≤N) {β : ℝ} (bp : 0<β) (z : Datum d)
    (ou : Orth z.1) (ov : Orth z.2.1) (nn : ∀ i,0≤z.2.2 i) (good : 0<entropyPoly N (gramVals z))
    (zero : dissipation N β z=0) (i j : Fin d) :
    |endProduct N z i j| ≤ 1+Real.sqrt (depthConstant N d β+d/4) := by
  let U := z.1
  let V := z.2.1
  let s := z.2.2
  let g (a : Fin d) := s a^N
  let W := endProduct N z
  let D := residual W
  let C := frameResidual N z
  let h (a : Fin d) := coordSlope N (gramVals z) a
  let p (a : Fin d) := g a*C a a
  have np : 0<(N:ℝ) := by exact_mod_cast (by omega : 0<N)
  have ng : ∀ a,0≤g a := fun a => pow_nonneg (nn a) _
  have hp (a : Fin d) : 0<h a := slope_pos d2 n2 _ (fun i => sq_nonneg _) good a
  let k0 : Fin N := ⟨0,by omega⟩
  let kL : Fin N := ⟨N-1,by omega⟩
  have diag (a : Fin d) : s a^(N-1)*C a a = s a*h a/(N*β) := by
    have h0 := field_zero zero k0 a a
    simpa [factorField,weight,k0,sub_eq_zero,s,C,h] using h0
  have pd (a : Fin d) (sa : 0<s a) : 0<C a a :=
    pos_of_mul_pos_right ((diag a) ▸ div_pos (mul_pos sa (hp a)) (mul_pos np bp)) (pow_nonneg sa.le _)
  have gp (a : Fin d) (sa : 0<s a) : 0<p a := mul_pos (pow_pos sa _) (pd a sa)
  have pn (a : Fin d) : 0≤p a := by
    rcases eq_or_lt_of_le (nn a) with za|sa
    · have zz : s a=0 := za.symm
      simp [p,g,zz,zero_pow (by omega : N≠0)]
    · exact (gp a sa).le
  have offL {a b : Fin d} (ab : a≠b) (sa : 0<s a) : C a b=0 := by
    have eq := field_zero zero kL a b
    simpa [factorField,weight,kL,C,ab,sa.ne',s] using eq
  have offR {a b : Fin d} (ab : a≠b) (sb : 0<s b) : C a b=0 := by
    have eq := field_zero zero k0 a b
    simpa [factorField,weight,k0,C,ab,sb.ne',s] using eq
  have dg : diagonal g*C=diagonal p := by
    ext a b
    by_cases eq : a=b
    · subst b;simp [p]
    rw [Matrix.diagonal_mul,Matrix.diagonal_apply_ne _ eq]
    rcases eq_or_lt_of_le (nn a) with za|sa
    · simp [g,show s a=0 from za.symm,zero_pow (by omega : N≠0)]
    · rw [offL eq sa,mul_zero]
  have gd : C*diagonal g=diagonal p := by
    ext a b
    by_cases eq : a=b
    · subst b;simp [p,mul_comm]
    rw [Matrix.mul_diagonal,Matrix.diagonal_apply_ne _ eq]
    rcases eq_or_lt_of_le (nn b) with zb|sb
    · simp [g,show s b=0 from zb.symm,zero_pow (by omega : N≠0)]
    · rw [offR eq sb,zero_mul]
  have deq : D=U*C*V.transpose := (frame_inverse' ou ov D).symm
  have weq : W=U*diagonal g*V.transpose := rfl
  have wt : W.transpose=V*diagonal g*U.transpose := by rw [weq];simp [Matrix.transpose_mul,Matrix.mul_assoc]
  have first : D*W.transpose=U*diagonal p*U.transpose := by
    rw [deq,wt]
    calc
      _ = U*(C*(V.transpose*V)*diagonal g)*U.transpose := by noncomm_ring
      _ = _ := by rw [ov.1,mul_one,gd]
  have second : W.transpose*D=V*diagonal p*V.transpose := by
    rw [deq,wt]
    calc
      _ = V*(diagonal g*(U.transpose*U)*C)*V.transpose := by noncomm_ring
      _ = _ := by rw [ou.1,mul_one,dg]
  have pos := Matrix.PosSemidef.diagonal (d:=p) pn
  have left : (D*W.transpose).PosSemidef := first ▸ (by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using pos.mul_mul_conjTranspose_same U)
  have right : (W.transpose*D).PosSemidef := second ▸ (by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using pos.mul_mul_conjTranspose_same V)
  have ker (a : Fin d) (wa : W a a=1) (b : Fin d) : W b a=0 := by
    have eq : V.transpose*W.transpose*D=diagonal p*V.transpose := by
      rw [Matrix.mul_assoc,second,←Matrix.mul_assoc,←Matrix.mul_assoc,ov.1,one_mul]
    have comp (l : Fin d) : p l*V a l=0 := by
      have id := congrArg (fun A : Mat d => A l a) eq
      change ((V.transpose*W.transpose)*diagonal (fun i => W i i-1)) l a=(diagonal p*V.transpose) l a at id
      simpa [Matrix.mul_diagonal,Matrix.diagonal_mul,wa] using id.symm
    rw [weq,Matrix.mul_apply]
    apply sum_eq_zero;intro l _
    rw [Matrix.mul_diagonal,Matrix.transpose_apply]
    rcases eq_or_lt_of_le (nn l) with sl|sl
    · simp [g,show s l=0 from sl.symm,zero_pow (by omega : N≠0)]
    · rw [(mul_eq_zero.mp (comp l)).resolve_left (gp l sl).ne',mul_zero]
  have row (a : Fin d) : g a*C a a = gramVals z a*h a/(N*β) := by
    have eq := congrArg (s a*·) (diag a)
    have e : s a*s a^(N-1)=g a := by change _=s a^N;rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤N)]
    change s a*(s a^(N-1)*C a a)=s a*(s a*h a/(N*β)) at eq
    rw [←mul_assoc,e] at eq
    rw [eq]; change _=s a^2*h a/(N*β);ring
  have E := slope_degree (N:=N) (gramVals z) good.ne'
  have ref (a : Fin d → ℝ) (X : Mat d) : pairing (diagonal a) X = ∑ k,a k*X k k := by
    unfold pairing
    apply sum_congr rfl;intro k _
    rw [sum_eq_single k]
    · simp
    · intro l _ ne;simp [Matrix.diagonal_apply_ne _ ne.symm]
    · simp
  have diagPair : pairing W D=∑ k,W k k*(W k k-1) := by
    unfold pairing;dsimp [D,residual]
    apply sum_congr rfl;intro k _
    rw [sum_eq_single k]
    · simp
    · intro l _ ne;simp [Matrix.diagonal_apply_ne _ ne.symm]
    · simp
  have eq : pairing W D=pairing (diagonal g) C := by
    rw [deq]; exact pairing_from ou ov _ _
  rw [diagPair,ref] at eq
  simp_rw [row] at eq
  rw [←Finset.sum_div] at eq
  change _=(∑ a,gramVals z a*coordSlope N (gramVals z) a)/(N*β) at eq
  rw [E] at eq
  apply critical_uniform_bound W left right ker _ i j
  have neg (a : Fin d) : W a a*(1-W a a)= -(W a a*(W a a-1)) := by ring
  simp_rw [neg,Finset.sum_neg_distrib,eq,depthConstant];ring

end CompletionEscape
end

section
namespace CompletionEscape
open Filter Set Metric
open scoped Topology ContDiff

theorem oscillation_impossible {e b : ℝ → ℝ} {δ m : ℝ} (dp : 0<δ)
    (down : AntitoneOn e (Ici 0)) (tilt : AntitoneOn (fun t => e t-δ*b t) (Ici 0))
    (near : ∀ T : ℝ, ∃ t≥T, b t=1 ∧ m≤e t) (far : ∀ T : ℝ, ∃ t≥T, b t=0) : False := by
  have drop (n : ℕ) : ∃ t : ℝ, 0≤t ∧ e t ≤ e 0 - n*δ := by
    induction n with
    | zero => exact ⟨0,le_rfl,by simp⟩
    | succ n ih =>
      obtain ⟨t,h0,he⟩ := ih
      obtain ⟨s,ts,one,_⟩ := near t
      obtain ⟨v,sv,zero⟩ := far s
      have h1 := down h0 (h0.trans ts) ts
      have h2 := tilt (h0.trans ts) ((h0.trans ts).trans sv) sv
      change e v-δ*b v≤e s-δ*b s at h2
      rw [one,zero] at h2
      refine ⟨v,(h0.trans ts).trans sv,?_⟩
      push_cast;linarith
  obtain ⟨n,hn⟩ := exists_nat_gt ((e 0-m)/δ)
  obtain ⟨t,h0,he⟩ := drop n
  obtain ⟨s,ts,_,lower⟩ := near t
  have dec := down h0 (h0.trans ts) ts
  have := (div_lt_iff₀ dp).mp hn
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem bump_deriv_zero (b : ContDiffBump (0 : E)) {y : E}
    (out : ‖y‖<b.rIn ∨ b.rOut<‖y‖) : fderiv ℝ (b : E → ℝ) y=0 := by
  rcases out with inside|outside
  · have eq : (b : E → ℝ) =ᶠ[𝓝 y] fun _ => 1 := by
      filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const inside] with z hz
      apply b.one_of_mem_closedBall
      simpa [Metric.mem_closedBall,dist_zero_right] using hz.le
    rw [eq.fderiv_eq,fderiv_const_apply]
  · have eq : (b : E → ℝ) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [continuousAt_const.eventually_lt continuous_norm.continuousAt outside] with z hz
      apply b.zero_of_le_dist;simpa using hz.le
    rw [eq.fderiv_eq,fderiv_const_apply]

end CompletionEscape
end

section
namespace CompletionEscape
open Filter Set Metric
open scoped Topology ContDiff

/-- A positive energy drop and bounded radial speed on each sufficiently distant shell
suffice even for a metric that degenerates in the limit at a singular matrix. -/
theorem radius_escape {r e v d : ℝ → ℝ} (non : ∀ t≥0,0≤r t)
    (dr : ∀ t≥0,HasDerivAt r (v t) t) (de : ∀ t≥0,HasDerivAt e (-d t) t)
    (d0 : ∀ t≥0,0≤d t) (lower : ∀ B, ∃ m : ℝ,∀ t≥0,r t≤B → m≤e t)
    (shell : ∃ C : ℝ,∀ B>C,0<B → ∃ c L : ℝ,0<c ∧ 0≤L ∧
      ∀ t≥0,B≤r t → r t≤B+1 → c≤d t ∧ |v t|≤L)
    (unbounded : ∀ B T : ℝ,∃ t≥T,B<r t) : Tendsto r atTop atTop := by
  obtain ⟨C,control⟩ := shell
  apply Filter.tendsto_atTop.2
  intro B
  by_contra fails
  have near (T : ℝ) : ∃ t≥T,r t≤B := by
    by_contra! h
    exact fails (eventually_atTop.2 ⟨T,fun t ht => (h t ht).le⟩)
  let R := max (max B C) 0+1
  have rp : 0<R := by dsimp [R];linarith [le_max_right (max B C) 0]
  have c_lt : C<R := by dsimp [R];linarith [le_max_right B C,le_max_left (max B C) 0]
  have b_lt : B<R := by dsimp [R];linarith [le_max_left B C,le_max_left (max B C) 0]
  obtain ⟨c,L,cp,L0,est⟩ := control R c_lt rp
  let b : ContDiffBump (0:ℝ) := ⟨R,R+1,rp,by linarith⟩
  have sm : ContDiff ℝ ∞ (b : ℝ → ℝ) := b.contDiff
  have C' := (contDiff_infty_iff_deriv.mp sm).2.continuous
  obtain ⟨M,bound⟩ := ((b.hasCompactSupport.deriv.isCompact_range C').image continuous_abs).bddAbove
  let a (t : ℝ) := b (r t)
  let δ := c/((|M|+1)*(L+1))
  have dp : 0<δ := div_pos cp (by positivity)
  have scale : δ*((|M|+1)*(L+1))=c := div_mul_cancel₀ _ (by positivity)
  have da (t : ℝ) (ht : 0≤t) : HasDerivAt a (deriv (b : ℝ → ℝ) (r t)*v t) t :=
    ((sm.differentiable (by simp) _).hasDerivAt).comp t (dr t ht)
  have bound' (t : ℝ) (ht : 0≤t) : δ* |deriv (b : ℝ → ℝ) (r t)*v t| ≤ d t := by
    by_cases h : R≤r t ∧ r t≤R+1
    · obtain ⟨dgt,vb⟩ := est t ht h.1 h.2
      have m := bound ⟨_,mem_range_self (r t),rfl⟩
      have db : |deriv (b : ℝ → ℝ) (r t)|≤|M| := m.trans (le_abs_self M)
      rw [abs_mul]
      have vb' := mul_le_mul db vb (abs_nonneg _) (abs_nonneg _)
      have prod : |M| *L≤(|M|+1)*(L+1) := by nlinarith [abs_nonneg M]
      exact ((mul_le_mul_of_nonneg_left (vb'.trans prod) dp.le).trans_eq scale).trans dgt
    · have ro : ‖r t‖<b.rIn ∨ b.rOut<‖r t‖ := by
        rw [Real.norm_eq_abs,abs_of_nonneg (non t ht)]
        by_contra! ne
        exact h ne
      have eq : deriv (b : ℝ → ℝ) (r t)=0 := by
        rw [←fderiv_apply_one_eq_deriv,bump_deriv_zero b ro];rfl
      simp [eq,d0 t ht]
  have anti {f w : ℝ → ℝ} (df : ∀ t≥0,HasDerivAt f (w t) t) (sg : ∀ t≥0,w t≤0) :
      AntitoneOn f (Ici 0) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
        (fun t h => (df t h).continuousAt.continuousWithinAt) (fun t h => (df t (interior_subset h)).hasDerivWithinAt)
        (fun t h => sg t (interior_subset h))
  have down := anti de (fun t h => neg_nonpos.mpr (d0 t h))
  have tilt : AntitoneOn (fun t => e t-δ*a t) (Ici 0) := by
    apply anti (fun t ht => (de t ht).sub ((da t ht).const_mul δ))
    intro t ht
    nlinarith [bound' t ht,mul_le_mul_of_nonneg_left (neg_le_abs (deriv (b : ℝ → ℝ) (r t)*v t)) dp.le]
  obtain ⟨m,lb⟩ := lower B
  apply oscillation_impossible (δ:=δ) (m:=m) dp down tilt
  · intro T
    obtain ⟨t,ht,hb⟩ := near (max T 0)
    have h0 := (le_max_right _ _).trans ht
    have inside : r t∈closedBall 0 b.rIn := by
      rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (non t h0)]
      exact hb.trans b_lt.le
    exact ⟨t,(le_max_left _ _).trans ht,b.one_of_mem_closedBall inside,lb t h0 hb⟩
  · intro T
    obtain ⟨t,ht,high⟩ := unbounded (R+1) (max T 0)
    have h0 := (le_max_right _ _).trans ht
    exact ⟨t,(le_max_left _ _).trans ht,b.zero_of_le_dist (by
      rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (non t h0)];exact high.le)⟩

end CompletionEscape
end

section
namespace CompletionEscape
open Set Matrix Finset Filter
open scoped Topology BigOperators

def radius {d : ℕ} (N : ℕ) (z : Datum d) := ∑ i,(z.2.2 i^N)^2
def radSpeed {d : ℕ} (N : ℕ) (β : ℝ) (z : Datum d) :=
  -2* ∑ k : Fin N,∑ i,(z.2.2 i^N)*weight N k z.2.2 i i*factorField N β z k i i
def paramEnergy {d : ℕ} (N : ℕ) (β : ℝ) (z : Datum d) :=
  diagonalLoss (endProduct N z) - Real.log (entropyPoly N (gramVals z))/(2*β)

theorem norm_radius {d : ℕ} (N : ℕ) (z : Datum d) (ou : Orth z.1) (ov : Orth z.2.1) :
    pairing (endProduct N z) (endProduct N z)=radius N z :=
  (pairing_from ou ov _ _).trans (diag_norm _)

theorem bounded_zeros {d N : ℕ} (d2 : 2≤d) (n2 : 2≤N) {β : ℝ} (bp : 0<β) (z : Datum d)
    (ou : Orth z.1) (ov : Orth z.2.1) (nn : ∀ i,0≤z.2.2 i) (good : 0<entropyPoly N (gramVals z))
    (zero : dissipation N β z=0) :
    radius N z≤(d:ℝ)^2*(1+Real.sqrt (depthConstant N d β+d/4))^2 := by
  let B := 1+Real.sqrt (depthConstant N d β+d/4)
  have bp' : 0≤B := by dsimp [B];positivity
  have bound (i j : Fin d) := stationary_entries d2 n2 bp z ou ov nn good zero i j
  rw [←norm_radius _ z ou ov]
  unfold pairing
  calc
    _ ≤ ∑ _i : Fin d,∑ _j : Fin d,B^2 := by
      apply sum_le_sum;intro i _;apply sum_le_sum;intro j _
      have sq := (sq_le_sq₀ (abs_nonneg _) bp').mpr (bound i j)
      rw [sq_abs] at sq; nlinarith
    _ = _ := by simp [B];ring

def matrixBox (d : ℕ) := univ.pi (fun _ : Fin d => univ.pi (fun _ : Fin d => Icc (-1:ℝ) 1))
def box (d : ℕ) (B : ℝ) : Set (Datum d) :=
  matrixBox d ×ˢ (matrixBox d ×ˢ univ.pi (fun _ : Fin d => Icc (0:ℝ) (max 1 B)))

theorem box_compact (d : ℕ) (B : ℝ) : IsCompact (box d B) := by
  have m : IsCompact (matrixBox d) := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  exact m.prod (m.prod (isCompact_univ_pi fun _ => isCompact_Icc))

theorem in_box {d N : ℕ} (np : 0<N) (z : Datum d) (ou : Orth z.1) (ov : Orth z.2.1)
    (nn : ∀ i,0≤z.2.2 i) {B : ℝ} (cap : radius N z≤B) : z∈box d B := by
  have o {U : Mat d} (h : Orth U) : U∈matrixBox d :=
    fun i _ j _ => abs_le.mp (orth_entry h i j)
  refine ⟨o ou,o ov,fun i _ => ⟨nn i,?_⟩⟩
  by_contra! too
  have l1 : 1≤z.2.2 i := (le_max_left _ _).trans too.le
  have grow := pow_le_pow_right₀ l1 (show 1≤N by omega)
  rw [pow_one] at grow
  have sum := single_le_sum (f:=fun j => (z.2.2 j^N)^2) (fun j _ => sq_nonneg _) (mem_univ i)
  change _ ≤ radius N z at sum
  nlinarith [sum.trans cap,le_max_right (1:ℝ) B,
    mul_nonneg (show 0≤z.2.2 i^N-1 by linarith) (pow_nonneg (nn i) N)]

theorem cPoly {d : ℕ} (N : ℕ) : Continuous (fun z : Datum d => entropyPoly N (gramVals z)) := by
  unfold entropyPoly dividedPower gramVals; fun_prop

theorem cRadius {d : ℕ} (N : ℕ) : Continuous (radius (d:=d) N) := by unfold radius;fun_prop

theorem cEnd {d : ℕ} (N : ℕ) : Continuous (endProduct (d:=d) N) := by
  unfold endProduct fromFrame;fun_prop

theorem closed_orth (d : ℕ) : IsClosed {U : Mat d | Orth U} :=
  (isClosed_eq (by fun_prop : Continuous (fun U : Mat d => U.transpose*U)) continuous_const).inter
    (isClosed_eq (by fun_prop : Continuous (fun U : Mat d => U*U.transpose)) continuous_const)

theorem cField {d N : ℕ} (β : ℝ) {z : Datum d} (good : entropyPoly N (gramVals z)≠0)
    (k : Fin N) (i j : Fin d) : ContinuousAt (fun x => factorField N β x k i j) z := by
  have cg : Continuous (fun x : Datum d => gramVals x) := by unfold gramVals;fun_prop
  have sl := (slope_continuousAt N i (gramVals z) good).comp cg.continuousAt
  change ContinuousAt (fun x : Datum d => coordSlope N (gramVals x) i) z at sl
  have ce : Continuous (fun x : Datum d => frameResidual N x) := by
    unfold frameResidual inFrame residual endProduct fromFrame;fun_prop
  unfold factorField weight
  split_ifs <;> fun_prop

theorem cDissipation {d N : ℕ} (β : ℝ) {z : Datum d} (good : entropyPoly N (gramVals z)≠0) :
    ContinuousAt (dissipation N β) z := by
  unfold dissipation
  apply tendsto_finsetSum; intro k _; apply tendsto_finsetSum;intro i _;apply tendsto_finsetSum; intro j _
  exact (cField β good k i j).pow 2

theorem cSpeed {d N : ℕ} (β : ℝ) {z : Datum d} (good : entropyPoly N (gramVals z)≠0) :
    ContinuousAt (radSpeed N β) z := by
  unfold radSpeed
  apply ContinuousAt.const_mul; apply tendsto_finsetSum;intro k _;apply tendsto_finsetSum;intro i _
  apply ContinuousAt.mul _ (cField β good k i i)
  unfold weight;fun_prop

theorem diss_nonneg {d : ℕ} (N : ℕ) (β : ℝ) (z : Datum d) : 0≤dissipation N β z :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

/-- The spectral-frame energy and radial identities exclude unbounded excursions
with bounded returns, even if one singular value tends to zero on a compact shell. -/
theorem escape_from_identities {d N : ℕ} (d2 : 2≤d) (n2 : 2≤N) {β : ℝ} (bp : 0<β)
    (z : ℝ → Datum d) (ou : ∀ t≥0,Orth (z t).1) (ov : ∀ t≥0,Orth (z t).2.1)
    (pos : ∀ t≥0,∀ i,0<(z t).2.2 i)
    (energy : ∀ t≥0,HasDerivAt (fun t => paramEnergy N β (z t)) (-dissipation N β (z t)) t)
    (radial : ∀ t≥0,HasDerivAt (fun t => radius N (z t)) (radSpeed N β (z t)) t)
    (unbounded : ∀ R T : ℝ,∃ t≥T,R<radius N (z t)) :
    Tendsto (fun t => radius N (z t)) atTop atTop := by
  let e t := paramEnergy N β (z t)
  have loss (x : Datum d) : 0≤diagonalLoss (endProduct N x) := div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  have P (t : ℝ) (t0 : 0≤t) : 0<entropyPoly N (gramVals (z t)) := by
    apply (entropy_pos n2 (fun i => sq_nonneg _)).2
    exact fun i _ _ => Or.inl (sq_pos_of_pos (pos t t0 i))
  have dec : AntitoneOn e (Ici 0) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun t h => (energy t h).continuousAt.continuousWithinAt)
    (fun t h => (energy t (interior_subset h)).hasDerivWithinAt) (fun t _ => neg_nonpos.mpr (diss_nonneg _ _ _))
  let δ := Real.exp (-(2*β)*e 0)
  have guard (t : ℝ) (h : 0≤t) : δ≤entropyPoly N (gramVals (z t)) := by
    have decrease := dec (show (0:ℝ)∈Set.Ici 0 from le_rfl) h h
    change diagonalLoss _-Real.log (entropyPoly N (gramVals (z t)))/(2*β)≤e 0 at decrease
    rw [←Real.exp_log (P t h)]
    apply Real.exp_le_exp.mpr
    have le : diagonalLoss (endProduct N (z t))-e 0≤Real.log (entropyPoly N (gramVals (z t)))/(2*β) := by linarith
    nlinarith [(le_div_iff₀ (show 0<2*β by positivity)).mp le,mul_nonneg (loss (z t)) bp.le]
  have inCube (t B : ℝ) (ht : 0≤t) (le : radius N (z t)≤B) :=
    in_box (by omega : 0<N) (z t) (ou t ht) (ov t ht) (fun i => (pos _ ht i).le) le
  apply radius_escape (r:=fun t => radius N (z t)) (e:=e) (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    radial energy (fun t _ => diss_nonneg _ _ _) _ _ unbounded
  · intro B
    obtain ⟨m,mB⟩ := ((box_compact d B).image_of_continuousOn (cPoly N).continuousOn).bddAbove
    refine ⟨-m/(2*β),?_⟩
    intro t ht width
    have bound := mB ⟨z t,inCube _ B ht width,rfl⟩
    have log := Real.log_le_self (P t ht).le
    change _≤diagonalLoss _-Real.log (entropyPoly N (gramVals (z t)))/(2*β)
    have L := div_le_div_of_nonneg_right (log.trans bound) (by positivity : 0≤2*β)
    rw [neg_div];linarith [loss (z t)]
  · let C := (d:ℝ)^2*(1+Real.sqrt (depthConstant N d β+d/4))^2
    refine ⟨C,?_⟩
    intro B cb bp'
    let S := {x : Datum d | x∈box d (B+1) ∧ Orth x.1 ∧ Orth x.2.1 ∧
      B≤radius N x ∧ δ≤entropyPoly N (gramVals x)}
    have compact : IsCompact S := (box_compact _ _).inter_right <|
      ((closed_orth d).preimage continuous_fst).inter <| ((closed_orth d).preimage (continuous_fst.comp continuous_snd)).inter
        ((isClosed_le continuous_const (cRadius N)).inter (isClosed_le continuous_const (cPoly N)))
    have inS (t : ℝ) (ht : 0≤t) (lo : B≤radius N (z t)) (hi : radius N (z t)≤B+1) : z t∈S :=
      ⟨inCube _ _ ht hi,ou _ ht,ov _ ht,lo,guard _ ht⟩
    have atS {x : Datum d} (mem : x∈S) : 0<entropyPoly N (gramVals x) :=
      (Real.exp_pos _).trans_le mem.2.2.2.2
    have cd : ContinuousOn (dissipation N β) S := fun _ hx => (cDissipation β (atS hx).ne').continuousWithinAt
    have cs : ContinuousOn (fun x => |radSpeed N β x|) S := fun _ hx => (cSpeed β (atS hx).ne').abs.continuousWithinAt
    rcases S.eq_empty_or_nonempty with none|some
    · exact ⟨1,0,zero_lt_one,le_rfl,fun t ht l u => (none ▸ inS t ht l u).elim⟩
    obtain ⟨a,ain,min⟩ := compact.exists_isMinOn some cd
    have nn (i : Fin d) : 0≤a.2.2 i := (ain.1.2.2 i (mem_univ _)).1
    have nz : dissipation N β a≠0 := by
      intro e0
      exact cb.not_ge (ain.2.2.2.1.trans (bounded_zeros d2 n2 bp a ain.2.1 ain.2.2.1 nn (atS ain) e0))
    obtain ⟨L,bound⟩ := (compact.image_of_continuousOn cs).bddAbove
    exact ⟨dissipation N β a,|L|,lt_of_le_of_ne (diss_nonneg _ _ _) nz.symm,abs_nonneg _,
      fun t ht lo hi => ⟨min (inS t ht lo hi),(bound ⟨z t,inS t ht lo hi,rfl⟩).trans (le_abs_self _)⟩⟩

end CompletionEscape
end

section
namespace CompletionEscape
open Finset
open scoped BigOperators

def stretch {d : ℕ} (s : Fin d → ℝ) (i : Fin d) (t : ℝ) (j : Fin d) :=
  if j=i then s j*(1+t) else s j

theorem scaled_entropy_deriv {d N : ℕ} (n2 : 2≤N) (s : Fin d → ℝ) (sp : ∀ j,0<s j) (i : Fin d) :
    HasDerivAt (fun t => (∑ q∈indexPairs d, Real.log
      (dividedPower N ((stretch s i t q.1)^2) ((stretch s i t q.2)^2)))/2)
      ((s i)^2*coordSlope N (fun j => s j^2) i) 0 := by
  let v (j : Fin d) := s j^2
  let f (q : Fin d × Fin d) := ((if q.1=i then dividedDeriv N (v q.1) (v q.2) else 0)+
    (if q.2=i then dividedDeriv N (v q.2) (v q.1) else 0))/dividedPower N (v q.1) (v q.2)
  have dsp : HasDerivAt (fun t : ℝ => (s i*(1+t))^2) (2*v i) 0 := by
    have dd := (((hasDerivAt_id (0:ℝ)).const_add 1).const_mul (s i)).pow 2
    change HasDerivAt (fun t : ℝ => (s i*(1+t))^2) _ 0 at dd
    convert dd using 1 <;> simp [v] <;> ring
  have per (q : Fin d × Fin d) (hq : q∈indexPairs d) :
      HasDerivAt (fun t : ℝ => Real.log (dividedPower N ((stretch s i t q.1)^2) ((stretch s i t q.2)^2)))
        (2*v i*f q) 0 := by
    obtain ⟨a,b⟩ := q
    have ab : a<b := by simpa [indexPairs] using hq
    have nz := ((divided_pos n2 (sq_nonneg (s a)) (sq_nonneg (s b))).mpr (.inl (sq_pos_of_pos (sp a)))).ne'
    by_cases ai : a=i
    · subst a
      have bi := ab.ne'
      have dd : HasDerivAt (fun t : ℝ => dividedPower N ((s i*(1+t))^2) (v b))
          (dividedDeriv N (v i) (v b)*(2*v i)) 0 := by
        have e := divided_deriv_at N ((s i*(1+(0:ℝ)))^2) (v b)
        simpa [Function.comp_def,v] using e.comp 0 dsp
      have lg := dd.log (by simpa [v] using nz)
      convert lg using 1 <;> simp [stretch,f,v,bi] <;> ring
    · by_cases bi : b=i
      · subst b
        have dd : HasDerivAt (fun t : ℝ => dividedPower N ((s i*(1+t))^2) (v a))
            (dividedDeriv N (v i) (v a)*(2*v i)) 0 := by
          have e := divided_deriv_at N ((s i*(1+(0:ℝ)))^2) (v a)
          simpa [Function.comp_def,v] using e.comp 0 dsp
        have nz' := (divided_comm N (v a) (v i)) ▸ nz
        have lg := dd.log (by simpa [v] using nz')
        convert lg using 1
        · funext t; simp only [stretch,if_neg ai,if_pos rfl];exact congrArg Real.log (divided_comm N _ _)
        · simp [f,ai,v,divided_comm N (s i ^ 2) (s a ^ 2)];ring
      · simpa [stretch,f,v,ai,bi] using hasDerivAt_const (0:ℝ) (Real.log (dividedPower N (v a) (v b)))
  have total := (HasDerivAt.fun_sum per).div_const (2:ℝ)
  convert total using 1
  change v i*(∑ q∈indexPairs d,f q) = (∑ q∈indexPairs d,2*v i*f q)/2
  rw [←mul_sum];ring

end CompletionEscape
end

section
namespace CompletionEscape
open Matrix Finset Filter
open scoped BigOperators Topology Matrix.Norms.Elementwise

def pairLinear {d : ℕ} (G : Mat d) : Mat d →ₗ[ℝ] ℝ where
  toFun := pairing G
  map_add' A B := by simp [pairing,mul_add,sum_add_distrib]
  map_smul' c A := by
    change (∑ i,∑ j,G i j*(c*A i j))=c*(∑ i,∑ j,G i j*A i j)
    rw [mul_sum];apply sum_congr rfl;intro i _
    rw [mul_sum];apply sum_congr rfl;intro j _
    exact mul_left_comm _ _ _

def matrixGrad {d : ℕ} (F : Mat d → ℝ) (W G : Mat d) :=
  HasFDerivAt F (pairLinear G).toContinuousLinearMap W

def represents {d : ℕ} (F : Mat d → ℝ) (W G : Mat d) :=
  ∀ {p : ℝ → Mat d} {H : Mat d} {t : ℝ}, HasDerivAt p H t → p t=W →
    HasDerivAt (fun r => F (p r)) (pairing G H) t

theorem grad_curve {d : ℕ} {F : Mat d → ℝ} {W G H : Mat d} {p : ℝ → Mat d} {t : ℝ}
    (g : matrixGrad F W G) (h : HasDerivAt p H t) (pt : p t=W) :
    HasDerivAt (fun r => F (p r)) (pairing G H) t := by
  subst W;unfold matrixGrad at g
  exact (g.comp_hasDerivAt (f:=p) t h)

def basisEntry {d : ℕ} (i j : Fin d) : Mat d := fun a b => if a=i ∧ b=j then 1 else 0

theorem pairing_basis {d : ℕ} (A : Mat d) (i j : Fin d) : pairing A (basisEntry i j)=A i j := by
  unfold pairing basisEntry
  simp [ite_and,mul_ite]

theorem pairing_scale {d : ℕ} (G H : Mat d) (c : ℝ) :
    pairing G (c • H)=c*pairing G H := (pairLinear G).map_smul c H

theorem frame_line {d : ℕ} (U A H V : Mat d) (t : ℝ) :
    fromFrame U (A+t • H) V=fromFrame U A V+t • fromFrame U H V := by
  unfold fromFrame
  rw [mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul]

theorem matrix_line_deriv {d : ℕ} (A B : Mat d) {f : ℝ → ℝ} {t v : ℝ} (df : HasDerivAt f v t) :
    HasDerivAt (fun r => A+f r • B) (v • B) t := by
  apply hasDerivAt_pi.mpr;intro i;apply hasDerivAt_pi.mpr;intro j
  exact (df.mul_const (B i j)).const_add (A i j)

theorem line_deriv {d : ℕ} (U A H V : Mat d) :
    HasDerivAt (fun t : ℝ => fromFrame U (A+t • H) V) (fromFrame U H V) 0 := by
  simp_rw [frame_line]
  simpa only [one_smul,id_eq] using matrix_line_deriv (fromFrame U A V) (fromFrame U H V) (hasDerivAt_id (0:ℝ))

def signFlip {d : ℕ} (i : Fin d) (a : Fin d) : ℝ := if a=i then -1 else 1

theorem flip_orth {d : ℕ} (i : Fin d) : Orth (diagonal (signFlip i)) := by
  have h : diagonal (signFlip i)*diagonal (signFlip i)=1 := by
    rw [Matrix.diagonal_mul_diagonal,←Matrix.diagonal_one]
    congr 1;funext a;simp [signFlip];split <;> norm_num
  exact ⟨by simpa using h,by simpa using h⟩

theorem flip_line {d : ℕ} (v : Fin d → ℝ) {i j : Fin d} (ne : i≠j) (t : ℝ) :
    fromFrame (diagonal (signFlip i)) (diagonal v+t • basisEntry i j) (diagonal (signFlip i))=
      diagonal v+(-t) • basisEntry i j := by
  ext a b
  simp only [fromFrame,Matrix.diagonal_transpose,Matrix.mul_diagonal,Matrix.diagonal_mul,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  by_cases ab : a=b
  · subst b;simp [basisEntry,Matrix.diagonal_apply_eq,signFlip]
    by_cases ai : a=i <;> simp_all
  · rw [Matrix.diagonal_apply_ne _ ab]
    by_cases ai : a=i <;> by_cases bj : b=j <;> simp_all [basisEntry,signFlip,Ne.symm ne]

theorem grad_offdiag {d N : ℕ} {U V G : Mat d} (ou : Orth U) (ov : Orth V) (v : Fin d → ℝ)
    (g : represents (matrixEntropy N) (fromFrame U (diagonal v) V) G) {i j : Fin d} (ne : i≠j) :
    inFrame U G V i j=0 := by
  let F (t : ℝ) := matrixEntropy N (fromFrame U (diagonal v+t • basisEntry i j) V)
  have der : HasDerivAt F (inFrame U G V i j) 0 := by
    have e := g (line_deriv U (diagonal v) (basisEntry i j) V) (by simp)
    simpa only [F,frame_adjoint ou ov,pairing_basis] using e
  have even (t : ℝ) : F (-t)=F t := by
    unfold F;rw [entropy_invariant N ou ov,entropy_invariant N ou ov,←flip_line v ne t,
      entropy_invariant N (flip_orth i) (flip_orth i)]
  have dneg : HasDerivAt F (inFrame U G V i j) (-0) := by simpa using der
  have other := dneg.comp 0 (hasDerivAt_neg' (0:ℝ))
  have inv : (fun t : ℝ => F (-t))=F := funext even
  change HasDerivAt (fun t => F (-t)) (_* -1) 0 at other
  rw [inv] at other
  linarith [other.unique der]

theorem grad_diagonal {d N : ℕ} (n2 : 2≤N) {U V G : Mat d} (ou : Orth U) (ov : Orth V)
    (s : Fin d → ℝ) (sp : ∀ i,0<s i)
    (g : represents (matrixEntropy N) (fromFrame U (diagonal (fun j => s j^N)) V) G) (i : Fin d) :
    (N:ℝ)*s i^N*inFrame U G V i i=s i^2*coordSlope N (fun j => s j^2) i := by
  let v (j : Fin d) := s j^N
  let a (t : ℝ) := v i*((1+t)^N-1)
  let W (t : ℝ) := fromFrame U (diagonal v+a t • basisEntry i i) V
  have a0 : a 0=0 := by simp [a]
  have av : HasDerivAt a ((N:ℝ)*v i) 0 := by
    have e := (((((hasDerivAt_id (0:ℝ)).const_add 1).pow N).sub_const 1).const_mul (v i))
    change HasDerivAt a _ 0 at e
    convert e using 1 <;> simp <;> ring
  have wv : HasDerivAt W (((N:ℝ)*v i) • fromFrame U (basisEntry i i) V) 0 := by
    simp only [W,frame_line]
    exact matrix_line_deriv (fromFrame U (diagonal v) V) (fromFrame U (basisEntry i i) V) av
  have w0 : W 0=fromFrame U (diagonal v) V := by simp [W,a0]
  have fromGrad := g wv w0
  rw [pairing_scale,frame_adjoint ou ov,pairing_basis] at fromGrad
  have wz (t : ℝ) : W t=fromFrame U (diagonal (fun j => stretch s i t j ^ N)) V := by
    unfold W;congr 1;ext j k
    by_cases jk : j=k
    · subst k;simp only [Matrix.add_apply,Matrix.diagonal_apply_eq,Matrix.smul_apply,smul_eq_mul]
      by_cases ji : j=i
      · subst j;simp [basisEntry,stretch,a,v,mul_pow];ring
      · simp [basisEntry,stretch,ji,v]
    · simp [basisEntry,Matrix.diagonal_apply_ne _ jk,show ¬(j=i ∧ k=i) from fun h => jk (h.1.trans h.2.symm)]
  have nh : ∀ᶠ t : ℝ in 𝓝 0, -1<t := Ioi_mem_nhds (by norm_num)
  have ev : (fun t => matrixEntropy N (W t)) =ᶠ[𝓝 0]
      fun t => (∑ q∈indexPairs d,Real.log (dividedPower N ((stretch s i t q.1)^2) ((stretch s i t q.2)^2)))/2 := by
    filter_upwards [nh] with t ht
    rw [wz,entropy_in_frame (by omega : 0<N) ou ov]
    intro j;unfold stretch;split
    · exact mul_nonneg (sp j).le (by linarith)
    · exact (sp j).le
  exact fromGrad.unique ((scaled_entropy_deriv n2 s sp i).congr_of_eventuallyEq ev)

end CompletionEscape
end

section
namespace CompletionEscape
open Matrix Finset
open scoped BigOperators

theorem pairing_sub_left {d : ℕ} (G J H : Mat d) : pairing (G-J) H=pairing G H-pairing J H := by
  simp [pairing,sub_mul,sum_sub_distrib]

theorem pairing_scale_left {d : ℕ} (G H : Mat d) (c : ℝ) : pairing (c • G) H=c*pairing G H := by
  simp [pairing,smul_eq_mul,mul_assoc,mul_sum]

theorem residual_pair {d : ℕ} (W H : Mat d) : pairing (residual W) H=∑ i,(W i i-1)*H i i := by
  unfold pairing residual
  apply sum_congr rfl;intro i _
  rw [sum_eq_single i]
  · simp
  · intro j _ ne;simp [Matrix.diagonal_apply_ne _ ne.symm]
  · simp

theorem loss_curve {d : ℕ} (p : ℝ → Mat d) (H : Mat d) {t : ℝ} (dt : HasDerivAt p H t) :
    HasDerivAt (fun r => diagonalLoss (p r)) (pairing (residual (p t)) H) t := by
  have coord (i : Fin d) := hasDerivAt_pi.mp (hasDerivAt_pi.mp dt i) i
  have sq (i : Fin d) : HasDerivAt (fun r => (p r i i-1)^2) (2*((p t i i-1)*H i i)) t := by
    have a := ((coord i).sub_const 1).pow 2
    change HasDerivAt (fun r => (p r i i-1)^2) _ t at a
    convert a using 1 <;> simp <;> ring
  have e := (HasDerivAt.fun_sum (u:=univ) (fun i _ => sq i)).div_const 2
  convert e using 1
  · rfl
  rw [residual_pair,←mul_sum];ring

theorem entropy_from_energy {d N : ℕ} {W G : Mat d} {β : ℝ} (bp : 0<β)
    (hf : matrixGrad (freeEnergy N β) W G) :
    represents (matrixEntropy N) W (β • (residual W-G)) := by
  intro p H t dt eq
  have e := ((loss_curve p H dt).sub (grad_curve hf dt eq)).const_mul β
  rw [←eq,pairing_scale_left,pairing_sub_left]
  convert e using 1
  funext r
  dsimp [freeEnergy];field_simp;ring

theorem frame_sub {d : ℕ} (U A B V : Mat d) : inFrame U (A-B) V=inFrame U A V-inFrame U B V := by
  unfold inFrame;rw [mul_sub,sub_mul]

theorem frame_smul {d : ℕ} (U A V : Mat d) (b : ℝ) : inFrame U (b • A) V=b • inFrame U A V := by
  unfold inFrame;rw [Matrix.mul_smul,Matrix.smul_mul]

theorem normalized_field {d N : ℕ} (n2 : 2≤N) {β : ℝ} (bp : 0<β) (z : Datum d)
    (ou : Orth z.1) (ov : Orth z.2.1) (sp : ∀ i,0<z.2.2 i) (G : Mat d)
    (grad : matrixGrad (freeEnergy N β) (endProduct N z) G) (k : Fin N) (i j : Fin d) :
    weight N k z.2.2 i j*inFrame z.1 G z.2.1 i j=factorField N β z k i j := by
  let s := z.2.2
  let J := β • (residual (endProduct N z)-G)
  have gJ : represents (matrixEntropy N) (endProduct N z) J := entropy_from_energy bp grad
  have fJ (a b : Fin d) : inFrame z.1 J z.2.1 a b=β*(frameResidual N z a b-inFrame z.1 G z.2.1 a b) := by
    rw [show J=β • (residual (endProduct N z)-G) from rfl,frame_smul,frame_sub];rfl
  unfold factorField
  by_cases ij : i=j
  · subst j
    rw [if_pos rfl]
    have diag := grad_diagonal n2 ou ov s sp gJ i
    rw [fJ] at diag
    have np : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
    have s0 := sp i
    have wt : weight N k s i i=s i^(N-1) := by
      unfold weight;rw [←pow_add];congr 1;have := k.isLt;omega
    change weight N k s i i*_=weight N k s i i*_-s i*coordSlope N (fun j => s j^2) i/(N*β)
    rw [wt]
    have pN : s i^N=s i^(N-1)*s i := by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1≤N)]
    rw [pN] at diag
    apply (mul_right_inj' (show s i≠0 from s0.ne')).mp
    field_simp [np.ne',bp.ne']
    nlinarith only [diag]
  · rw [if_neg ij,sub_zero]
    have off := grad_offdiag ou ov (fun a => s a^N) gJ ij
    rw [fJ] at off
    have eq := sub_eq_zero.mp ((mul_eq_zero.mp off).resolve_left bp.ne')
    rw [eq]

end CompletionEscape
end

section
namespace CompletionEscape
open Matrix Finset
open scoped BigOperators

/-- In a singular frame with singular values sᵢ^N these are the positive
spectral powers of WWᵀ and WᵀW that appear in the original metric. -/
def gramPower {d : ℕ} (Q : Mat d) (s : Fin d → ℝ) (k : ℕ) : Mat d :=
  fromFrame Q (diagonal (fun i => (s i^k)^2)) Q

def reducedMetric {d : ℕ} (N : ℕ) (z : Datum d) (G : Mat d) :=
  ∑ k : Fin N,gramPower z.1 z.2.2 k*G*gramPower z.2.1 z.2.2 (N-1-k)

theorem metric_frame {d N : ℕ} (z : Datum d) (ou : Orth z.1) (ov : Orth z.2.1) (G : Mat d) :
    inFrame z.1 (reducedMetric N z G) z.2.1 =
      (fun i j => ∑ k : Fin N,(weight N k z.2.2 i j)^2*inFrame z.1 G z.2.1 i j) := by
  let U := z.1
  let V := z.2.1
  let C := inFrame U G V
  let s := z.2.2
  let L (k : ℕ) : Mat d := diagonal (fun i => (s i^k)^2)
  have term (k : Fin N) :
      inFrame U (gramPower U s k*G*gramPower V s (N-1-k)) V=L k*C*L (N-1-k) := by
    change U.transpose*(((U*L k*U.transpose)*G)*(V*L (N-1-k)*V.transpose))*V=_
    calc
      _ = (U.transpose*U)*L k*(U.transpose*G*V)*L (N-1-k)*(V.transpose*V) := by noncomm_ring
      _ = _ := by rw [ou.1,ov.1,one_mul,mul_one];rfl
  have distribute : inFrame U (reducedMetric N z G) V=
      ∑ k : Fin N,inFrame U (gramPower U s k*G*gramPower V s (N-1-k)) V := by
    unfold inFrame reducedMetric
    rw [Finset.mul_sum,Finset.sum_mul]
  rw [distribute]
  simp_rw [term]
  ext i j
  simp only [Matrix.sum_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,L]
  apply sum_congr rfl;intro k _
  unfold weight;change (s i^k.val)^2*C i j*(s j^(N-1-k.val))^2=(s i^k.val*s j^(N-1-k.val))^2*C i j
  ring

theorem energy_identity {d N : ℕ} (n2 : 2≤N) {β : ℝ} (bp : 0<β) (z : Datum d)
    (ou : Orth z.1) (ov : Orth z.2.1) (sp : ∀ i,0<z.2.2 i) (G : Mat d)
    (grad : matrixGrad (freeEnergy N β) (endProduct N z) G) :
    pairing G (-reducedMetric N z G)= -dissipation N β z := by
  let M := reducedMetric N z G
  have eq := frame_adjoint ou ov G (inFrame z.1 M z.2.1)
  rw [frame_inverse' ou ov] at eq
  have neg : pairing G (-M)= -pairing G M := by simp [pairing,mul_neg,sum_neg_distrib]
  rw [neg];congr 1
  rw [eq,metric_frame z ou ov G]
  unfold pairing dissipation
  simp only [mul_sum]
  rw [sum_comm]
  conv_lhs => arg 2;intro j;rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl;intro k _
  rw [sum_comm]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  rw [←normalized_field n2 bp z ou ov sp G grad];ring

theorem radius_identity {d N : ℕ} (n2 : 2≤N) {β : ℝ} (bp : 0<β) (z : Datum d)
    (ou : Orth z.1) (ov : Orth z.2.1) (sp : ∀ i,0<z.2.2 i) (G : Mat d)
    (grad : matrixGrad (freeEnergy N β) (endProduct N z) G) :
    2*pairing (endProduct N z) (-reducedMetric N z G)= radSpeed N β z := by
  let M := reducedMetric N z G
  let v (i : Fin d) := z.2.2 i^N
  have neg : pairing (endProduct N z) (-M)= -pairing (endProduct N z) M := by simp [pairing,mul_neg,sum_neg_distrib]
  have eq := pairing_from ou ov (diagonal v) (inFrame z.1 M z.2.1)
  rw [frame_inverse' ou ov] at eq
  change pairing (endProduct N z) M=pairing (diagonal v) (inFrame z.1 M z.2.1) at eq
  rw [neg,eq,metric_frame z ou ov G]
  unfold pairing radSpeed
  have inner (i : Fin d) :
      (∑ j,diagonal v i j * ∑ k : Fin N,(weight N k z.2.2 i j)^2*inFrame z.1 G z.2.1 i j)=
        v i*∑ k : Fin N,(weight N k z.2.2 i i)^2*inFrame z.1 G z.2.1 i i := by
    rw [sum_eq_single i]
    · simp
    · intro j _ ne;simp [Matrix.diagonal_apply_ne _ ne.symm]
    · simp
  simp_rw [inner,mul_sum]
  rw [sum_comm,mul_neg]
  have id (k : Fin N) (i : Fin d) := normalized_field n2 bp z ou ov sp G grad k i i
  simp_rw [←id,v]
  ring_nf
  simp only [sum_neg_distrib,←sum_mul]

theorem energy_eval {d N : ℕ} (n2 : 2≤N) {β : ℝ} (bp : 0<β) (z : Datum d)
    (ou : Orth z.1) (ov : Orth z.2.1) (sp : ∀ i,0<z.2.2 i) :
    freeEnergy N β (endProduct N z)=paramEnergy N β z := by
  unfold freeEnergy paramEnergy
  rw [show matrixEntropy N (endProduct N z)=_ from entropy_in_frame (by omega : 0<N) ou ov z.2.2 (fun i => (sp i).le)]
  unfold entropyPoly
  rw [Real.log_prod]
  · unfold gramVals;ring
  · intro q _
    exact ((divided_pos n2 (sq_nonneg _) (sq_nonneg _)).2 (.inl (sq_pos_of_pos (sp q.1)))).ne'

theorem norm_curve {d : ℕ} {p : ℝ → Mat d} {H : Mat d} {t : ℝ} (dt : HasDerivAt p H t) :
    HasDerivAt (fun r => pairing (p r) (p r)) (2*pairing (p t) H) t := by
  have per (i j : Fin d) := hasDerivAt_pi.mp (hasDerivAt_pi.mp dt i) j
  unfold pairing
  simp only [mul_sum]
  apply HasDerivAt.fun_sum;intro i _
  apply HasDerivAt.fun_sum;intro j _
  convert (per i j).mul (per i j) using 1 <;> ring

end CompletionEscape
end

section
namespace CompletionEscape
open Set Matrix Filter
open scoped Topology BigOperators Matrix.Norms.Elementwise

def frobenius {d : ℕ} (A : Mat d) := Real.sqrt (pairing A A)

theorem square_norm_nonneg {d : ℕ} (A : Mat d) : 0≤pairing A A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem frobenius_continuous (d : ℕ) : Continuous (frobenius (d:=d)) := by
  unfold frobenius pairing;fun_prop

/-- Classical solutions of the original depth-N free-energy flow. The positive
singular frames specify the fractional Gram powers pointwise, including at
repeated singular values. No time regularity of the chosen frames is required. -/
def IsReducedFlow {d : ℕ} (N : ℕ) (β : ℝ) (W : ℝ → Mat d) :=
  ContinuousOn W (Ici 0) ∧ ∀ t>0,∃ z : Datum d, ∃ G : Mat d,
    Orth z.1 ∧ Orth z.2.1 ∧ (∀ i,0<z.2.2 i) ∧ W t=endProduct N z ∧
    matrixGrad (freeEnergy N β) (W t) G ∧ HasDerivAt W (-reducedMetric N z G) t

def UnboundedOrbit {d : ℕ} (W : ℝ → Mat d) := ∀ R : ℝ,∃ t≥0,R<frobenius (W t)

theorem late_norm {d : ℕ} {W : ℝ → Mat d} (ct : ContinuousOn W (Ici 0)) (unb : UnboundedOrbit W) (T B : ℝ) :
    ∃ t≥T,B<frobenius (W t) := by
  have cont := (frobenius_continuous d).comp_continuousOn (ct.mono (show Icc (0:ℝ) T ⊆ Ici 0 from Icc_subset_Ici_self))
  obtain ⟨m,b⟩ := (isCompact_Icc.image_of_continuousOn cont).bddAbove
  obtain ⟨t,ht,g⟩ := unb (max m B)
  refine ⟨t,?_,(le_max_right _ _).trans_lt g⟩
  by_contra! early
  exact ((le_max_left _ _).trans_lt g).not_ge (b ⟨t,⟨ht,early.le⟩,rfl⟩)

theorem unbounded_orbit_escapes {d N : ℕ} (d2 : 2≤d) (n2 : 2<N) {β : ℝ} (bp : 0<β)
    (W : ℝ → Mat d) (flow : IsReducedFlow N β W) (unbounded : UnboundedOrbit W) :
    Tendsto (fun t => frobenius (W t)) atTop atTop := by
  let τ (t : ℝ) := max (1/2:ℝ) (t+1)
  have pos (t : ℝ) : 0<τ t := (by norm_num : (0:ℝ)<1/2).trans_le (le_max_left _ _)
  choose z G ou ov sp val grad vel using fun t : ℝ => flow.2 (τ t) (pos t)
  have tk {t : ℝ} (h : -(1/2:ℝ)<t) : τ t=t+1 := max_eq_right (by linarith)
  have eqE {t : ℝ} (h : -(1/2:ℝ)<t) : paramEnergy N β (z t)=freeEnergy N β (W (t+1)) := by
    rw [←tk h,val,energy_eval n2.le bp _ (ou t) (ov t) (sp t)]
  have eqR {t : ℝ} (h : -(1/2:ℝ)<t) : radius N (z t)=pairing (W (t+1)) (W (t+1)) := by
    rw [←tk h,val,norm_radius _ _ (ou t) (ov t)]
  have dt (t : ℝ) (h : 0≤t) :
      HasDerivAt (fun r => W (r+1)) (-reducedMetric N (z t) (G t)) t := by
    have dv := vel t
    rw [tk (by linarith : -(1/2:ℝ)<t)] at dv
    apply hasDerivAt_pi.mpr;intro i;apply hasDerivAt_pi.mpr;intro j
    have e := hasDerivAt_pi.mp (hasDerivAt_pi.mp dv i) j
    simpa only [Function.comp_apply,mul_one,id_eq,Function.comp_def] using e.comp t ((hasDerivAt_id t).add_const 1)
  have late : ∀ R T : ℝ,∃ t≥T,R<radius N (z t) := by
    intro R T
    obtain ⟨u,ut,ub⟩ := late_norm flow.1 unbounded (max (T+1) 1) (max R 1)
    have u1 : 1≤u := (le_max_right _ _).trans ut
    refine ⟨u-1,by linarith [le_max_left (T+1) (1:ℝ)],?_⟩
    rw [eqR (by linarith : -(1/2:ℝ)<u-1),sub_add_cancel]
    have sq := Real.sq_sqrt (square_norm_nonneg (W u))
    change max R 1<Real.sqrt (pairing (W u) (W u)) at ub
    nlinarith [le_max_left R (1:ℝ),le_max_right R (1:ℝ),
      sq_nonneg (Real.sqrt (pairing (W u) (W u))-1)]
  have esc : Tendsto (fun t => radius N (z t)) atTop atTop := by
    apply escape_from_identities d2 n2.le bp z (fun t _ => ou t) (fun t _ => ov t)
      (fun t _ => sp t) _ _ late
    · intro t ht
      have h : -(1/2:ℝ)<t := by linarith
      have ep := grad_curve (grad t) (dt t ht) (by rw [tk h])
      have g := grad t
      rw [val] at g
      rw [energy_identity n2.le bp (z t) (ou t) (ov t) (sp t) (G t) g] at ep
      exact ep.congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Ioi (-(1/2:ℝ)),Ioi_mem_nhds h,fun _ hu => eqE hu⟩)
    · intro t ht
      have h : -(1/2:ℝ)<t := by linarith
      have ep := norm_curve (dt t ht)
      have g := grad t
      rw [val] at g
      rw [←tk h,val,radius_identity n2.le bp (z t) (ou t) (ov t) (sp t) (G t) g] at ep
      exact ep.congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Ioi (-(1/2:ℝ)),Ioi_mem_nhds h,fun _ hu => eqR hu⟩)
  have shift : Tendsto (fun t : ℝ => t-1) atTop atTop := by simpa only [sub_eq_add_neg,id_eq] using tendsto_atTop_add_const_right atTop (-1:ℝ) tendsto_id
  have result := Real.tendsto_sqrt_atTop.comp (esc.comp shift)
  apply result.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  change Real.sqrt (radius N (z (t-1)))=_
  rw [eqR (by linarith : -(1/2:ℝ)<t-1),sub_add_cancel];rfl

/-- Applying the deterministic theorem to the global full-rank, almost
everywhere unbounded flow furnished by the cited prior result. -/
theorem ae_escape_of_ae_unbounded {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    {d N : ℕ} (d2 : 2≤d) (n2 : 2<N) {β : ℝ} (bp : 0<β) (W : α → ℝ → Mat d)
    (flows : ∀ᵐ x ∂μ, IsReducedFlow N β (W x)) (unbounded : ∀ᵐ x ∂μ,UnboundedOrbit (W x)) :
    ∀ᵐ x ∂μ,Tendsto (fun t => frobenius (W x t)) atTop atTop := by
  filter_upwards [flows,unbounded] with x h u using unbounded_orbit_escapes d2 n2 bp (W x) h u

end CompletionEscape
end

section
namespace CompletionEscape
open Finset
open scoped BigOperators

theorem difference_pow_le {z : ℝ} (nz : 0≤z) {n m : ℕ} (nm : n≤m) :
    |z^n-1|≤|z^m-1| := by
  rcases le_total z 1 with le|ge
  · have p := pow_le_pow_of_le_one nz le nm
    rw [abs_of_nonpos (sub_nonpos.mpr (pow_le_one₀ nz le)),
      abs_of_nonpos (sub_nonpos.mpr (pow_le_one₀ nz le))]
    linarith
  · have p := pow_le_pow_right₀ ge nm
    rw [abs_of_nonneg (sub_nonneg.mpr (one_le_pow₀ ge)),
      abs_of_nonneg (sub_nonneg.mpr (one_le_pow₀ ge))]
    linarith

theorem normalized_remainder {N : ℕ} (np : 0<N) {z : ℝ} (nz : 0≤z) :
    |z-1-(z^N-1)/N| ≤ (z^N-1)^2 := by
  let S := ∑ k∈range N,z^k
  have pN : 0<(N:ℝ) := by exact_mod_cast np
  have ds : S*(z-1)=z^N-1 := geom_sum_mul z N
  have err : |(N:ℝ)-S| ≤ (N:ℝ)*|z^N-1| := by
    have eq : (N:ℝ)-S=∑ k∈range N,(1-z^k) := by simp [S,sum_sub_distrib]
    rw [eq]
    calc
      _ ≤ ∑ k∈range N,|1-z^k| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k∈range N,|z^N-1| := by
        apply sum_le_sum;intro k hk
        rw [abs_sub_comm]
        exact difference_pow_le nz (mem_range.mp hk).le
      _ = _ := by simp
  have side : |z-1|≤|z^N-1| := by simpa using difference_pow_le nz (show 1≤N by omega)
  have eq : z-1-(z^N-1)/N = (z-1)*((N:ℝ)-S)/N := by
    rw [←ds];field_simp <;> ring
  rw [eq,abs_div,abs_of_pos pN,abs_mul]
  apply (div_le_iff₀ pN).2
  calc
    _ ≤ |z^N-1| *((N:ℝ)*|z^N-1|) := mul_le_mul side err (abs_nonneg _) (abs_nonneg _)
    _ = _ := by calc
      _ = (N:ℝ)*|z^N-1|^2 := by ring
      _ = _ := by rw [sq_abs];ring

theorem root_remainder {N : ℕ} (np : 0<N) {x y : ℝ} (xp : 0<x) (yp : 0≤y) :
    |y-x-(y^N-x^N)/(N*x^(N-1))| ≤ (x/(x^N)^2)*(y^N-x^N)^2 := by
  let z := y/x
  have zx : y=z*x := (div_mul_cancel₀ _ xp.ne').symm
  have pN : (N:ℝ)≠0 := by exact_mod_cast np.ne'
  have powN : x^N=x^(N-1)*x := by rw [←pow_succ,Nat.sub_add_cancel np]
  have e : y-x-(y^N-x^N)/(N*x^(N-1))=x*(z-1-(z^N-1)/N) := by
    rw [zx,mul_pow,powN];field_simp <;> ring
  rw [e,abs_mul,abs_of_pos xp]
  have bound := mul_le_mul_of_nonneg_left (normalized_remainder np (div_nonneg yp xp.le)) xp.le
  apply bound.trans_eq
  rw [div_pow];field_simp <;> ring

end CompletionEscape
end

section
namespace CompletionEscape
open Matrix Finset
open scoped BigOperators

theorem orthT {d : ℕ} {U : Mat d} (u : Orth U) : Orth U.transpose := by
  exact ⟨by simpa using u.2,by simpa using u.1⟩

theorem orth_mul {d : ℕ} {U V : Mat d} (u : Orth U) (v : Orth V) : Orth (U*V) := by
  rw [Orth,Matrix.transpose_mul]
  constructor
  · calc
      _ = V.transpose*(U.transpose*U)*V := by noncomm_ring
      _ = _ := by rw [u.1,mul_one,v.1]
  · calc
      _ = U*(V*V.transpose)*U.transpose := by noncomm_ring
      _ = _ := by rw [v.2,mul_one,u.2]

theorem orth_sum_row {d : ℕ} {Q : Mat d} (h : Orth Q) (i : Fin d) : (∑ j,(Q i j)^2)=1 := by
  have e := congrArg (fun A : Mat d => A i i) h.2
  simpa [Matrix.mul_apply,pow_two] using e

theorem orth_sum_col {d : ℕ} {Q : Mat d} (h : Orth Q) (j : Fin d) : (∑ i,(Q i j)^2)=1 :=
  orth_sum_row (orthT h) j

def gramRep {d : ℕ} (Q : Mat d) (x : Fin d → ℝ) (N : ℕ) := fromFrame Q (diagonal (fun i => x i^N)) Q

theorem spectral_remainder {d N : ℕ} (np : 0<N) (V V' : Mat d) (ov : Orth V) (ov' : Orth V')
    (x y : Fin d → ℝ) (xp : ∀ i,0<x i) (yp : ∀ j,0≤y j) :
    let D := gramRep V' y N-gramRep V x N
    |(∑ j,y j)-(∑ i,x i)-∑ i,(inFrame V D V i i)/(N*(x i)^(N-1))| ≤
      (∑ i,x i/(x i^N)^2)*pairing D D := by
  let D := gramRep V' y N-gramRep V x N
  let Q := V.transpose*V'
  let X := diagonal (fun i => x i^N)
  let Y := diagonal (fun j => y j^N)
  let C := inFrame V D V'
  let w (i j : Fin d) := (Q i j)^2
  let g (i j : Fin d) := y j^N-x i^N
  let c (i : Fin d) := x i/(x i^N)^2
  have oq := orth_mul (orthT ov) ov'
  have row (i : Fin d) : (∑ j,w i j)=1 := orth_sum_row oq i
  have col (j : Fin d) : (∑ i,w i j)=1 := orth_sum_col oq j
  have mix : C=Q*Y-X*Q := by
    change V.transpose*((V'*Y*V'.transpose)-(V*X*V.transpose))*V'=_
    calc
      _ = (V.transpose*V')*Y*(V'.transpose*V')-(V.transpose*V)*X*(V.transpose*V') := by noncomm_ring
      _ = _ := by rw [ov.1,ov'.1,mul_one,one_mul]
  have cij (i j : Fin d) : C i j=Q i j*g i j := by
    rw [mix];simp [Y,X,g,Matrix.mul_diagonal,Matrix.diagonal_mul];ring
  have ii (i : Fin d) : inFrame V D V i i=∑ j,w i j*g i j := by
    have id : inFrame V D V=C*Q.transpose := by
      change V.transpose*D*V=(V.transpose*D*V')*(V.transpose*V').transpose
      rw [Matrix.transpose_mul,Matrix.transpose_transpose]
      calc
        _ = V.transpose*D*(V'*V'.transpose)*V := by rw [ov'.2,mul_one]
        _ = _ := by noncomm_ring
    rw [id,Matrix.mul_apply]
    apply sum_congr rfl;intro j _
    rw [cij,Matrix.transpose_apply];unfold w;ring
  have frob : pairing D D=∑ i,∑ j,w i j*(g i j)^2 := by
    have e := pairing_from ov ov' C C
    rw [show fromFrame V C V'=D from frame_inverse' ov ov' D] at e
    rw [e];unfold pairing
    apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
    rw [cij];unfold w;ring
  have sumY : (∑ i,∑ j,w i j*y j)=∑ j,y j := by
    rw [sum_comm];apply sum_congr rfl;intro j _
    rw [←sum_mul,col,one_mul]
  have sumX : (∑ i,∑ j,w i j*x i)=∑ i,x i := by
    apply sum_congr rfl;intro i _
    rw [←sum_mul,row,one_mul]
  have total : ∑ i,∑ j,w i j*(y j-x i-g i j/(N*x i^(N-1)))=
      (∑ j,y j)-(∑ i,x i)-∑ i,inFrame V D V i i/(N*x i^(N-1)) := by
    simp_rw [mul_sub,mul_div_assoc',sum_sub_distrib,←sum_div]
    rw [sumY,sumX];simp_rw [ii]
  change |(∑ j,y j)-(∑ i,x i)-∑ i,inFrame V D V i i/(N*x i^(N-1))| ≤ (∑ i,c i)*pairing D D
  rw [←total,frob,mul_sum]
  calc
    _ ≤ ∑ i,∑ j,|w i j*(y j-x i-g i j/(N*x i^(N-1)))| := by
      apply (abs_sum_le_sum_abs _ _).trans
      exact sum_le_sum fun i _ => abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply sum_le_sum;intro i _;rw [mul_sum]
      apply sum_le_sum;intro j _
      have w0 : 0≤w i j := sq_nonneg _
      have bound := root_remainder np (xp i) (yp j)
      have ci : c i≤∑ l,c l := single_le_sum (f:=c) (fun l _ => div_nonneg (xp l).le (sq_nonneg (x l^N))) (mem_univ i)
      rw [abs_mul,abs_of_nonneg w0]
      calc
        _ ≤ w i j*(c i*g i j^2) := mul_le_mul_of_nonneg_left bound w0
        _ ≤ w i j*((∑ l,c l)*g i j^2) := by gcongr
        _ = _ := by ring

end CompletionEscape
end

section
namespace CompletionEscape
open Matrix Finset Filter
open scoped BigOperators Topology

theorem gram_curve {d : ℕ} {p : ℝ → Mat d} {H : Mat d} {t : ℝ} (h : HasDerivAt p H t) :
    HasDerivAt (fun r => (p r).transpose*p r) (H.transpose*p t+(p t).transpose*H) t := by
  have e (i j : Fin d) := hasDerivAt_pi.mp (hasDerivAt_pi.mp h i) j
  apply hasDerivAt_pi.mpr;intro i;apply hasDerivAt_pi.mpr;intro j
  simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.add_apply,sum_add_distrib,Pi.mul_apply] using
    HasDerivAt.fun_sum (u:=univ) (fun k _ => (e k i).mul (e k j))

theorem inc_frame_curve {d : ℕ} {A : ℝ → Mat d} {H : Mat d} {t : ℝ} (h : HasDerivAt A H t) (V : Mat d) :
    HasDerivAt (fun r => inFrame V (A r-A t) V) (inFrame V H V) t := by
  have e (i j : Fin d) := hasDerivAt_pi.mp (hasDerivAt_pi.mp h i) j
  apply hasDerivAt_pi.mpr;intro i;apply hasDerivAt_pi.mpr;intro j
  unfold inFrame
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.sub_apply]
  apply HasDerivAt.fun_sum;intro k _
  apply HasDerivAt.mul_const
  apply HasDerivAt.fun_sum;intro l _
  exact ((e l k).sub_const (A t l k)).const_mul (V l i)

theorem quadratic_squeeze {f a b : ℝ → ℝ} {v t : ℝ} (eq : f t=a t) (b0 : b t=0)
    (near : ∀ᶠ r in 𝓝 t,|f r-a r|≤b r) (da : HasDerivAt a v t) (db : HasDerivAt b 0 t) :
    HasDerivAt f v t := by
  have dz : HasDerivAt (fun r => f r-a r) 0 t := by
    rw [hasDerivAt_iff_tendsto]
    have bound := (hasDerivAt_iff_tendsto.mp db)
    simp only [Real.norm_eq_abs,smul_eq_mul,mul_zero,sub_zero,b0] at bound ⊢
    rw [eq,sub_self]
    simp only [sub_zero]
    apply squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) _ bound
    filter_upwards [near] with r hr
    exact mul_le_mul_of_nonneg_left (hr.trans (le_abs_self _)) (by positivity)
  have id : (fun r => f r-a r+a r)=f := by funext r;ring
  have e := dz.add da
  change HasDerivAt (fun r => f r-a r+a r) (0+v) t at e
  simpa only [id,zero_add] using e

theorem gram_trace_deriv {d N : ℕ} (np : 0<N) (A : ℝ → Mat d) (x : ℝ → Fin d → ℝ) (V : ℝ → Mat d)
    (t : ℝ) (H : Mat d) (dt : HasDerivAt A H t) (xp : ∀ i,0<x t i) (ov : Orth (V t))
    (atPt : A t=gramRep (V t) (x t) N)
    (near : ∀ᶠ r in 𝓝 t, (∀ j,0≤x r j) ∧ Orth (V r) ∧ A r=gramRep (V r) (x r) N) :
    HasDerivAt (fun r => ∑ i,x r i) (∑ i,inFrame (V t) H (V t) i i/(N*(x t i)^(N-1))) t := by
  let C := ∑ i,x t i/(x t i^N)^2
  let J (r : ℝ) := inFrame (V t) (A r-A t) (V t)
  let a (r : ℝ) := (∑ i,x t i)+∑ i,J r i i/(N*(x t i)^(N-1))
  let b (r : ℝ) := C*pairing (A r-A t) (A r-A t)
  have j0 : J t=0 := by simp [J,inFrame]
  apply quadratic_squeeze (a:=a) (b:=b)
  · simp [a,j0]
  · simp [b,pairing]
  · filter_upwards [near] with r hr
    have bound := spectral_remainder np (V t) (V r) ov hr.2.1 (x t) (x r) xp hr.1
    dsimp only at bound
    rw [←atPt,←hr.2.2] at bound
    calc
      _ = |(∑ i,x r i)-(∑ i,x t i)-∑ i,J r i i/(N*(x t i)^(N-1))| := by unfold a;congr 1;ring
      _ ≤ _ := bound
  · have jd := inc_frame_curve dt (V t)
    apply HasDerivAt.const_add;apply HasDerivAt.fun_sum;intro i _
    exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp jd i) i).div_const _
  · have e (i j : Fin d) := (hasDerivAt_pi.mp (hasDerivAt_pi.mp dt i) j).sub_const (A t i j)
    have per (i j : Fin d) : HasDerivAt (fun r => (A r i j-A t i j)*(A r i j-A t i j)) 0 t := by
      simpa [Pi.mul_def] using (e i j).mul (e i j)
    have deriv := (HasDerivAt.fun_sum (u:=univ) (fun i _ => HasDerivAt.fun_sum (u:=univ) (fun j _ => per i j))).const_mul C
    simpa only [b,pairing,Matrix.sub_apply,sum_const_zero,mul_zero] using deriv

end CompletionEscape
end

section
namespace CompletionEscape
open Matrix Finset
open scoped BigOperators

theorem gram_factor_frame {d N : ℕ} (z : Datum d) (ou : Orth z.1) :
    (endProduct N z).transpose*endProduct N z=gramRep z.2.1 (gramVals z) N := by
  rw [show (endProduct N z).transpose*endProduct N z=_ from orth_gram ou (fun i => z.2.2 i^N)]
  unfold gramRep fromFrame gramVals
  congr 2;congr 1;funext i;rw [←pow_mul,←pow_mul,Nat.mul_comm]

theorem diagonal_gram_velocity {d N : ℕ} (z : Datum d) (ou : Orth z.1) (ov : Orth z.2.1) (H : Mat d) (i : Fin d) :
    inFrame z.2.1 (H.transpose*endProduct N z+(endProduct N z).transpose*H) z.2.1 i i=
      2*(z.2.2 i^N)*inFrame z.1 H z.2.1 i i := by
  let U := z.1
  let V := z.2.1
  let C := inFrame U H V
  let J := diagonal (fun j => z.2.2 j^N)
  have eq : inFrame V (H.transpose*endProduct N z+(endProduct N z).transpose*H) V=C.transpose*J+J*C := by
    change V.transpose*(H.transpose*(U*J*V.transpose)+(U*J*V.transpose).transpose*H)*V=_
    simp only [Matrix.transpose_mul,Matrix.diagonal_transpose,Matrix.transpose_transpose]
    calc
      _ = (U.transpose*H*V).transpose*J*(V.transpose*V)+(V.transpose*V)*J*(U.transpose*H*V) := by
        simp only [Matrix.transpose_mul,Matrix.transpose_transpose];change _=_
        simp only [J,Matrix.diagonal_transpose];noncomm_ring
      _ = _ := by rw [ov.1,mul_one,one_mul];rfl
  change (inFrame V _ V) i i=_
  rw [eq];simp [J,Matrix.mul_diagonal,Matrix.diagonal_mul,C] <;> ring

theorem trace_rate_identity {d N : ℕ} (n2 : 2≤N) {β : ℝ} (bp : 0<β) (z : Datum d)
    (ou : Orth z.1) (ov : Orth z.2.1) (sp : ∀ i,0<z.2.2 i) (G : Mat d)
    (grad : matrixGrad (freeEnergy N β) (endProduct N z) G) :
    let W := endProduct N z
    let H := -reducedMetric N z G
    (∑ i,inFrame z.2.1 (H.transpose*W+W.transpose*H) z.2.1 i i /
      (N*(gramVals z i)^(N-1)))=2*((∑ i,W i i*(1-W i i))+depthConstant N d β) := by
  let s := z.2.2
  let W := endProduct N z
  let C := inFrame z.1 G z.2.1
  let D := frameResidual N z
  let h := coordSlope N (gramVals z)
  have np : (N:ℝ)≠0 := by exact_mod_cast (by omega : N≠0)
  have grams (i : Fin d) : (gramVals z i)^(N-1)=(s i^(N-1))^2 := by
    unfold gramVals;rw [←pow_mul,←pow_mul,Nat.mul_comm]
  have wt (k : Fin N) (i : Fin d) : weight N k s i i=s i^(N-1) := by
    unfold weight;rw [←pow_add];congr 1;have := k.isLt;omega
  let M := reducedMetric N z G
  have per (i : Fin d) : inFrame z.2.1 ((-M).transpose*W+W.transpose*(-M)) z.2.1 i i /
      (N*(gramVals z i)^(N-1)) = -2*((s i)^N*C i i) := by
    rw [diagonal_gram_velocity z ou ov]
    have neg : inFrame z.1 (-M) z.2.1= -inFrame z.1 M z.2.1 := by simp [inFrame]
    rw [neg,metric_frame z ou ov G,grams]
    change 2*s i^N*(-∑ k : Fin N,(weight N k s i i)^2*C i i)/(N*(s i^(N-1))^2)=_
    simp only [wt,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    apply (div_eq_iff (mul_ne_zero np (pow_ne_zero 2 (pow_ne_zero _ (show s i≠0 from (sp i).ne'))))).2;ring
  have gJ : represents (matrixEntropy N) (endProduct N z) (β • (residual (endProduct N z)-G)) := entropy_from_energy bp grad
  have dtrace (i : Fin d) : s i^N*D i i-s i^N*C i i=gramVals z i*h i/(N*β) := by
    have eq := grad_diagonal n2 ou ov s sp gJ i
    rw [frame_smul,frame_sub,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul] at eq
    apply (eq_div_iff (mul_ne_zero np bp.ne')).2
    change _=s i^2*coordSlope N (fun j => s j^2) i
    change (N:ℝ)*s i^N*(β*(D i i-C i i))=_ at eq
    nlinarith only [eq]
  have positive : 0<entropyPoly N (gramVals z) := (entropy_pos n2 (fun i => sq_nonneg _)).2
    (fun i _ _ => .inl (sq_pos_of_pos (sp i)))
  have eq := congrArg (fun f : Fin d → ℝ => ∑ i,f i) (funext dtrace)
  change (∑ i,(s i^N*D i i-s i^N*C i i))=∑ i,(gramVals z i*h i)/(N*β) at eq
  rw [sum_sub_distrib,←sum_div,slope_degree _ positive.ne'] at eq
  have pd := frame_adjoint ou ov (residual W) (diagonal (fun i => s i^N))
  have dx : pairing D (diagonal (fun i => s i^N))=∑ i,s i^N*D i i := by
    unfold pairing;apply sum_congr rfl;intro i _
    rw [sum_eq_single i]
    · simp [mul_comm]
    · intro j _ ne;simp [Matrix.diagonal_apply_ne _ ne.symm]
    · simp
  change pairing (residual W) W=pairing D (diagonal (fun i => s i^N)) at pd
  rw [residual_pair,dx] at pd
  change (∑ i,inFrame _ ((-M).transpose*W+W.transpose*(-M)) _ i i / _)=2*((∑ i,W i i*(1-W i i))+depthConstant N d β)
  simp_rw [per]
  rw [←mul_sum]
  have sign (i : Fin d) : W i i*(1-W i i)= -((W i i-1)*W i i) := by ring
  simp_rw [sign,sum_neg_distrib]
  change _=2*(-(∑ i,(W i i-1)*W i i)+depthConstant N d β)
  unfold depthConstant
  linarith

end CompletionEscape
end

section
namespace CompletionEscape
open Set Matrix Finset Filter
open scoped BigOperators Topology

theorem power_sum_le {d N : ℕ} (np : 0<N) (a : Fin d → ℝ) (nn : ∀ i,0≤a i) :
    (∑ i,(a i)^N)≤(∑ i,a i)^N := by
  have p : N-1+1=N := Nat.sub_add_cancel np
  let A := ∑ i,a i
  calc
    _ = ∑ i,a i*a i^(N-1) := by
      apply sum_congr rfl;intro i _
      rw [←pow_succ',p]
    _ ≤ ∑ i,a i*A^(N-1) := by
      apply sum_le_sum;intro i _
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nn i) (single_le_sum (fun j _ => nn j) (mem_univ i)) _) (nn i)
    _ = _ := by rw [←sum_mul];change A*A^(N-1)=_;rw [←pow_succ',p]

theorem growth_bound {d N : ℕ} (n2 : 2<N) {β : ℝ} (bp : 0<β) (W : ℝ → Mat d) (flow : IsReducedFlow N β W) :
    ∃ C : ℝ,0<C ∧ ∀ t≥1,frobenius (W t)≤C*(1+t)^((N:ℝ)/2) := by
  let τ (t : ℝ) := max (1/2:ℝ) t
  have pos (t : ℝ) : 0<τ t := (by norm_num : (0:ℝ)<1/2).trans_le (le_max_left _ _)
  choose z G ou ov sp val grad vel using fun t : ℝ => flow.2 (τ t) (pos t)
  let A (t : ℝ) := (W t).transpose*W t
  let R (t : ℝ) := ∑ i,gramVals (z t) i
  let f (t : ℝ) := 2*((∑ i,W t i i*(1-W t i i))+depthConstant N d β)
  let B := 2*((d:ℝ)/4+depthConstant N d β)
  have tk (t : ℝ) (h : (1/2:ℝ)≤t) : τ t=t := max_eq_right h
  have gram (t : ℝ) (h : (1/2:ℝ)≤t) : A t=gramRep (z t).2.1 (gramVals (z t)) N := by
    have wt := val t
    rw [tk t h] at wt
    unfold A;rw [wt,gram_factor_frame _ (ou t)]
  have deriv (t : ℝ) (h : 1≤t) : HasDerivAt R (f t) t := by
    have half : (1/2:ℝ)<t := by linarith
    have v := vel t
    rw [tk t half.le] at v
    have gd := gram_curve v
    have dt := gram_trace_deriv (by omega : 0<N) A (fun r => gramVals (z r)) (fun r => (z r).2.1) t _
      gd (fun i => sq_pos_of_pos (sp t i)) (ov t) (gram t half.le) (by
        filter_upwards [Ioi_mem_nhds half] with r hr
        exact ⟨fun j => sq_nonneg _,ov r,gram r hr.le⟩)
    have g := grad t
    rw [val] at g
    have rate := trace_rate_identity n2.le bp (z t) (ou t) (ov t) (sp t) (G t) g
    dsimp only at rate
    have wt : W t=endProduct N (z t) := by simpa only [tk t half.le] using val t
    change HasDerivAt R _ t at dt
    change HasDerivAt R (2*((∑ i,W t i i*(1-W t i i))+depthConstant N d β)) t
    rw [wt] at dt ⊢
    rwa [rate] at dt
  have cap (t : ℝ) : f t≤B := by
    have q : ∑ i,W t i i*(1-W t i i)≤∑ _i : Fin d,(1/4:ℝ) := by
      apply sum_le_sum;intro i _;nlinarith [sq_nonneg (W t i i-1/2)]
    simp at q;unfold f B;linarith
  have linear : AntitoneOn (fun t => R t-B*t) (Set.Ici (1:ℝ)) := by
    have D (t : ℝ) (h : 1≤t) := (deriv t h).sub (hasDerivAt_const_mul B (x:=t))
    exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 1)
      (fun t h => (D t h).continuousAt.continuousWithinAt)
      (fun t h => (D t (interior_subset h)).hasDerivWithinAt)
      (fun t _ => sub_nonpos.mpr (cap t))
  let K := |R 1|+|B|+1
  have kp : 0<K := by dsimp [K];positivity
  refine ⟨K^((N:ℝ)/2),Real.rpow_pos_of_pos kp _,?_⟩
  intro t ht
  have base := linear (show (1:ℝ)∈Set.Ici 1 from le_rfl) ht ht
  have lin : R t≤K*(1+t) := by
    have t0 : 0≤t := by linarith
    change R t-B*t≤R 1-B*1 at base
    rw [mul_one] at base
    dsimp [K]
    nlinarith [le_abs_self (R 1),le_abs_self B,neg_le_abs B,abs_nonneg B,abs_nonneg (R 1),
      mul_le_mul_of_nonneg_right (le_abs_self B) t0,mul_nonneg (abs_nonneg (R 1)) t0]
  have r0 : 0≤R t := sum_nonneg fun i _ => sq_nonneg _
  have bound := power_sum_le (by omega : 0<N) (gramVals (z t)) (fun _ => sq_nonneg _)
  have q : pairing (W t) (W t)≤(K*(1+t))^N := by
    have ht' : (1/2:ℝ)≤t := by linarith
    have wt := val t
    rw [tk _ ht'] at wt
    rw [wt,norm_radius _ _ (ou t) (ov t)]
    apply le_trans _ (pow_le_pow_left₀ r0 lin N)
    convert bound using 1
    unfold radius gramVals;apply sum_congr rfl;intro i _;rw [←pow_mul,←pow_mul,Nat.mul_comm]
  have k0 : 0≤1+t := by linarith
  have sq := Real.sqrt_le_sqrt q
  unfold frobenius
  apply sq.trans_eq
  rw [Real.sqrt_eq_rpow,←Real.rpow_natCast,←Real.rpow_mul (mul_nonneg kp.le k0),Real.mul_rpow kp.le k0]
  congr 1 <;> congr 1 <;> ring

end CompletionEscape
end

section
namespace CompletionEscape
open Matrix Finset
open scoped BigOperators

theorem change_spectral_frame {d : ℕ} (U V : Mat d) (ou : Orth U) (ov : Orth V) (x y : Fin d → ℝ)
    (eq : fromFrame U (diagonal x) U=fromFrame V (diagonal y) V) (f : ℝ → ℝ) :
    fromFrame U (diagonal (f ∘ x)) U=fromFrame V (diagonal (f ∘ y)) V := by
  let Q := U.transpose*V
  have left (v : Fin d → ℝ) : inFrame U (fromFrame U (diagonal v) U) V=diagonal v*Q := by
    unfold inFrame fromFrame
    calc
      _ = (U.transpose*U)*diagonal v*(U.transpose*V) := by noncomm_ring
      _ = _ := by rw [ou.1,one_mul]
  have right (v : Fin d → ℝ) : inFrame U (fromFrame V (diagonal v) V) V=Q*diagonal v := by
    unfold inFrame fromFrame
    calc
      _ = (U.transpose*V)*diagonal v*(V.transpose*V) := by noncomm_ring
      _ = _ := by rw [ov.1,mul_one]
  have intertwine := congrArg (fun A : Mat d => inFrame U A V) eq
  change inFrame U (fromFrame U (diagonal x) U) V=inFrame U (fromFrame V (diagonal y) V) V at intertwine
  rw [left,right] at intertwine
  have inj : Function.Injective (fun A : Mat d => inFrame U A V) :=
    (show Function.LeftInverse (fun C => fromFrame U C V) (fun A : Mat d => inFrame U A V) from
      fun Z => frame_inverse' ou ov Z).injective
  apply inj
  change inFrame U (fromFrame U (diagonal (f ∘ x)) U) V=inFrame U (fromFrame V (diagonal (f ∘ y)) V) V
  rw [left,right]
  ext i j
  have e := congrArg (fun A : Mat d => A i j) intertwine
  change (diagonal x*Q) i j=(Q*diagonal y) i j at e
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal] at e ⊢
  by_cases xy : x i=y j
  · simp [Function.comp_apply,xy,mul_comm]
  · have zero : Q i j=0 := (mul_eq_zero.mp (show Q i j*(x i-y j)=0 by linarith)).resolve_right (sub_ne_zero.mpr xy)
    rw [zero,mul_zero,zero_mul]

theorem functional_frame {d : ℕ} (A U : Mat d) (ou : Orth U) (x : Fin d → ℝ)
    (h : A.IsHermitian) (eq : A=fromFrame U (diagonal x) U) (f : ℝ → ℝ) :
    cfc f A=fromFrame U (diagonal (f ∘ x)) U := by
  let Q : Mat d := h.eigenvectorUnitary
  have left : Q.transpose*Q=1 := by
    simpa only [Q,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self h.eigenvectorUnitary
  have spec : A=fromFrame Q (diagonal h.eigenvalues) Q := by
    simpa [Q,fromFrame,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using h.spectral_theorem
  rw [h.cfc_eq]
  have c : h.cfc f=fromFrame Q (diagonal (f ∘ h.eigenvalues)) Q := by
    simp [Matrix.IsHermitian.cfc,Q,fromFrame,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [c]
  exact change_spectral_frame Q U ⟨left,mul_eq_one_comm.mp left⟩ ou _ x (spec.symm.trans eq) f

/-- The operator in the source equation, with matrix powers given by Mathlib's
continuous functional calculus on the positive Gram matrices. -/
def mobility {d : ℕ} (N : ℕ) (W G : Mat d) :=
  ∑ k : Fin N,cfc (fun x : ℝ => x^((k:ℝ)/N)) (W*W.transpose)*G*
    cfc (fun x : ℝ => x^(((N-1-k.val:ℕ):ℝ)/N)) (W.transpose*W)

theorem mobility_eq {d N : ℕ} (np : 0<N) (z : Datum d) (ou : Orth z.1) (ov : Orth z.2.1)
    (sp : ∀ i,0≤z.2.2 i) (G : Mat d) : mobility N (endProduct N z) G=reducedMetric N z G := by
  let U := z.1
  let V := z.2.1
  let s := z.2.2
  let W := endProduct N z
  let v (i : Fin d) := (s i^N)^2
  have right : W.transpose*W=fromFrame V (diagonal v) V := orth_gram ou _
  have wt : W.transpose=fromFrame V (diagonal (fun i => s i^N)) U := by
    unfold W endProduct fromFrame; simp [Matrix.transpose_mul,Matrix.mul_assoc,U,V,s]
  have left : W*W.transpose=fromFrame U (diagonal v) U := by
    have e := orth_gram (V:=U) ov (fun i => s i^N)
    rw [←wt,Matrix.transpose_transpose] at e;exact e
  have hr : (W.transpose*W).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.isHermitian_conjTranspose_mul_self W
  have hl : (W*W.transpose).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.isHermitian_mul_conjTranspose_self W
  have calcP (k : ℕ) (i : Fin d) : (v i)^((k:ℝ)/N)=(s i^k)^2 := by
    change ((s i^N)^2)^((k:ℝ)/N)=(s i^k)^2
    have pN : (N:ℝ)≠0 := by exact_mod_cast np.ne'
    rw [show (s i^N)^2=(s i^2)^N by rw [←pow_mul,←pow_mul,Nat.mul_comm],
      ←Real.rpow_natCast_mul (sq_nonneg _),show (N:ℝ)*(k/N)=(k:ℝ) by field_simp,Real.rpow_natCast]
    rw [←pow_mul,←pow_mul,Nat.mul_comm]
  unfold mobility reducedMetric
  apply sum_congr rfl;intro k _
  change cfc _ (W*W.transpose)*G*cfc _ (W.transpose*W)=_
  rw [functional_frame _ _ ou v hl left, functional_frame _ _ ov v hr right]
  unfold gramPower
  simp only [Function.comp_def,calcP];rfl

end CompletionEscape
end

section
namespace CompletionEscape
open Set Filter
open scoped Topology

/-- A global solution on invertible real square matrices of
W' = -A(N,W) grad_Frob (E - S_N / β). At time zero only continuity is needed. -/
def GlobalSolution {d : ℕ} (N : ℕ) (β : ℝ) (W : ℝ → Mat d) :=
  ContinuousOn W (Ici 0) ∧ (∀ t≥0,(W t).det≠0) ∧ ∀ t>0,∃ G : Mat d,
    matrixGrad (freeEnergy N β) (W t) G ∧ HasDerivAt W (-mobility N (W t) G) t

theorem spectral_reduction {d N : ℕ} (np : 0<N) {β : ℝ} {W : ℝ → Mat d}
    (global : GlobalSolution N β W) : IsReducedFlow N β W := by
  refine ⟨global.1,?_⟩
  intro t ht
  obtain ⟨U,V,s,ou,ov,sp,eq⟩ := singular_frames np (W t) (global.2.1 t ht.le)
  obtain ⟨G,g,dt⟩ := global.2.2 t ht
  let z : Datum d := (U,V,s)
  have wz : W t=endProduct N z := eq
  refine ⟨z,G,ou,ov,sp,wz,g,?_⟩
  rwa [wz,mobility_eq np z ou ov (fun i => (sp i).le)] at dt

theorem proper_escape {d N : ℕ} (d2 : 2≤d) (n2 : 2<N) {β : ℝ} (bp : 0<β)
    (W : ℝ → Mat d) (global : GlobalSolution N β W) (unbounded : UnboundedOrbit W) :
    Tendsto (fun t => frobenius (W t)) atTop atTop :=
  unbounded_orbit_escapes d2 n2 bp W (spectral_reduction (by omega) global) unbounded

theorem almost_everywhere_escape {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    {d N : ℕ} (d2 : 2≤d) (n2 : 2<N) {β : ℝ} (bp : 0<β) (W : α → ℝ → Mat d)
    (global : ∀ᵐ x ∂μ, GlobalSolution N β (W x)) (unbounded : ∀ᵐ x ∂μ,UnboundedOrbit (W x)) :
    ∀ᵐ x ∂μ,Tendsto (fun t => frobenius (W x t)) atTop atTop := by
  filter_upwards [global,unbounded] with x h u using proper_escape d2 n2 bp (W x) h u

end CompletionEscape
end

section
namespace CompletionEscape

theorem polynomial_growth {d N : ℕ} (n2 : 2<N) {β : ℝ} (bp : 0<β) (W : ℝ → Mat d)
    (global : GlobalSolution N β W) :
    ∃ C : ℝ,0<C ∧ ∀ t≥1,frobenius (W t)≤C*(1+t)^((N:ℝ)/2) :=
  growth_bound n2 bp W (spectral_reduction (by omega) global)

end CompletionEscape
end
