module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Algebra.MvPolynomial.Polynomial
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.FunProp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Tactic.Positivity
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section
noncomputable section

namespace GaussianAttention.PolynomialMeasure
open MvPolynomial MeasureTheory Filter Set
abbrev Poly (T : Type) := MvPolynomial T ℝ

theorem some_nonzero {T : Type} {p : Poly T} (h : p≠0) : ∃x,eval x p≠0 := by
  by_contra! h'; exact h (MvPolynomial.funext (by simpa using h'))

theorem ae_poly_fin (n : ℕ) (p : Poly (Fin n)) (hp : p≠0) :
    ∀ᵐ x : Fin n→ℝ, eval x p≠0 := by
  classical
  induction n with
  | zero =>
    obtain ⟨y,hy⟩ := some_nonzero hp
    exact Eventually.of_forall (fun x => (Subsingleton.elim x y) ▸ hy)
  | succ n ih =>
    let Q := finSuccEquiv ℝ n p
    have qne : Q≠0 := (map_ne_zero_iff _ (finSuccEquiv ℝ n).injective).mpr hp
    have finite : {t : ℝ | Q.eval (C t)=0}.Finite :=
      (Polynomial.finite_setOfPred_isRoot qne).preimage (C_injective (Fin n) ℝ).injOn
    have hscalar : ∀ᵐ t : ℝ, Q.eval (C t)≠0 := by
      rw [ae_iff]; simpa using finite.measure_zero (volume : Measure ℝ)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
    have mp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
    rw [← mp.map_eq, e.symm.measurableEmbedding.ae_map_iff]
    apply (Measure.ae_prod_iff_ae_ae ?_).mpr
    · filter_upwards [hscalar] with t ht
      filter_upwards [ih _ ht] with x hx
      have eq := eval_polynomial_eval_finSuccEquiv (x:=x) p (C t)
      change eval x (Polynomial.eval (C t) ((finSuccEquiv ℝ n) p))≠0 at hx
      rw [eq,eval_C] at hx
      have insert : e.symm (t,x)=Fin.cons t x := by
        simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNth_zero',Fin.consEquiv]
      rw [insert]; exact hx
    · exact (isOpen_ne_fun (MvPolynomial.continuous_eval p) continuous_const).measurableSet.preimage e.symm.measurable

theorem ae_poly {T : Type} [Fintype T] (p : Poly T) (hp : p≠0) :
    ∀ᵐ x : T→ℝ, eval x p≠0 := by
  classical
  let e := Fintype.equivFin T
  let q := rename e p
  have hq : q≠0 := (map_ne_zero_iff _ (rename_injective (R:=ℝ) e e.injective)).mpr hp
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card T) => ℝ) e
  have m := volume_measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card T) => ℝ) e
  have all := m.quasiMeasurePreserving.ae (ae_poly_fin _ q hq)
  filter_upwards [all] with x hx
  change eval (E x) (rename e p)≠0 at hx
  rw [eval_rename] at hx
  have back : E x ∘ e=x := by
    funext t
    exact MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ => ℝ) e x t
  rwa [back] at hx

end GaussianAttention.PolynomialMeasure

section
open Set Filter Topology Matrix
open scoped Matrix.Norms.Frobenius
namespace GaussianAttention
set_option backward.isDefEq.respectTransparency false

abbrev Mat (n : Type) := Matrix n n ℝ
variable {n : Type} [Fintype n] [DecidableEq n]

theorem differentiable_det : Differentiable ℝ (Matrix.det : Mat n → ℝ) := by
  simp only [funext (fun M : Mat n => Matrix.det_apply' M)]
  fun_prop

def slope (X : Mat n) := fderiv ℝ (Matrix.det : Mat n → ℝ) X

theorem det_slope (X A B : Mat n) :
    slope X (A*X + X*B) = (slope 1 A + slope 1 B) * X.det := by
  let line (C : Mat n) (h : ℝ) := 1 + h • C
  have hd (C : Mat n) : HasDerivAt (line C) C 0 := by
    have d := (hasDerivAt_const (0:ℝ) (1 : Mat n)).add ((hasDerivAt_id (0:ℝ)).smul_const C)
    change HasDerivAt (line C) (0 + (1:ℝ) • C) 0 at d
    simpa only [zero_add,one_smul] using d
  have dh (C : Mat n) : HasDerivAt (fun h => (line C h).det) (slope 1 C) 0 := by
    simpa only [Function.comp_def,slope,line,zero_smul,add_zero] using (differentiable_det (line C 0)).hasFDerivAt.comp_hasDerivAt 0 (hd C)
  have hp := ((hd A).mul_const X).mul (hd B)
  have hp' : HasDerivAt (fun h => line A h * X * line B h) (A*X+X*B) 0 := by
    change HasDerivAt (fun h => line A h * X * line B h) (A*X*line B 0 + (line A 0*X)*B) 0 at hp
    simpa only [line,zero_smul,add_zero,mul_one,one_mul] using hp
  have d := (differentiable_det (line A 0 * X * line B 0)).hasFDerivAt.comp_hasDerivAt 0 hp'
  have alt := ((dh A).mul_const X.det).mul (dh B)
  have same (h : ℝ) : (line A h * X * line B h).det = (line A h).det * X.det * (line B h).det := by simp
  simp only [Function.comp_def, same] at d
  have eq := d.unique alt
  simp only [line,zero_smul,add_zero,mul_one,one_mul,det_one] at eq
  change (fderiv ℝ det X) _ = _
  rw [eq]
  ring

/-- Congruence evolution preserves nonsingularity on every finite forward interval.
The determinant has a scalar linear differential equation, including at singular matrices. -/
theorem nonsingular_flow (S A B : ℝ → Mat n)
    (sc : ContinuousOn S (Ici 0)) (ac : ContinuousOn A (Ici 0)) (bc : ContinuousOn B (Ici 0))
    (ode : ∀ t > 0, HasDerivAt S (A t*S t + S t*B t) t)
    (start : (S 0).det ≠ 0) (T : ℝ) (hT : 0 ≤ T) : (S T).det ≠ 0 := by
  intro zero
  let c (t : ℝ) := slope (1 : Mat n) (A t) + slope (1 : Mat n) (B t)
  have cc : ContinuousOn c (Icc 0 T) :=
    (((slope (1 : Mat n)).continuous.comp_continuousOn ac).add
      ((slope (1 : Mat n)).continuous.comp_continuousOn bc)).mono Icc_subset_Ici_self
  obtain ⟨K,bound⟩ := isCompact_Icc.exists_bound_of_continuousOn cc
  let f (s : ℝ) := (S (T-s)).det
  have rev : Continuous (fun s : ℝ => T-s) := continuous_const.sub continuous_id
  have fc : ContinuousOn f (Icc 0 T) := differentiable_det.continuous.comp_continuousOn
    (sc.comp rev.continuousOn (by intro s hs; exact sub_nonneg.mpr hs.2))
  have der (s : ℝ) (hs : s ∈ Ico 0 T) : HasDerivAt f (-(c (T-s) * f s)) s := by
    have d := (differentiable_det (S (T-s))).hasFDerivAt.comp_hasDerivAt (T-s)
      (ode _ (sub_pos.mpr hs.2))
    change HasDerivAt (fun z => (S z).det) (slope _ _) _ at d
    rw [det_slope] at d
    simpa [f,c,Function.comp_def] using d.comp s ((hasDerivAt_id s).const_sub T)
  have allzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right fc
    (fun s hs => (der s hs).hasDerivWithinAt) (by simpa [f] using zero)
    (K := K) (by
      intro s hs
      rw [norm_neg,norm_mul]
      exact mul_le_mul_of_nonneg_right (bound _ ⟨sub_nonneg.mpr hs.2.le,sub_le_self _ hs.1⟩) (norm_nonneg _))
  exact start (by simpa [f] using allzero T ⟨hT,le_rfl⟩)

end GaussianAttention
end

section
open Set Filter Topology Matrix
open scoped Matrix.Norms.Frobenius
namespace GaussianAttention
set_option backward.isDefEq.respectTransparency false
variable {n : Type} [Fintype n] [DecidableEq n]

def quadratic (u : n → ℝ) : Mat n →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun M => u ⬝ᵥ M *ᵥ u
    map_add' := by intro a b; simp [Matrix.add_mulVec,dotProduct_add]
    map_smul' := by intro a b; simp [Matrix.smul_mulVec,dotProduct_smul] }

theorem inverse_derivative {S : ℝ → Mat n} {A B : Mat n} {t : ℝ}
    (unit : IsUnit (S t).det) (h : HasDerivAt S (A * S t + S t * B) t) :
    HasDerivAt (fun z => (S z)⁻¹) (-((S t)⁻¹*A+B*(S t)⁻¹)) t := by
  let hu := (Matrix.isUnit_iff_isUnit_det (S t)).2 unit
  have hd := (hasFDerivAt_ringInverse (𝕜 := ℝ) hu.unit).comp_hasDerivAt t h
  have inv : (↑hu.unit⁻¹ : Mat n) = (S t)⁻¹ := by
    simpa only [Matrix.nonsing_inv_eq_ringInverse,IsUnit.unit_spec] using (Ring.inverse_unit hu.unit).symm
  change HasDerivAt (fun z => Ring.inverse (S z)) _ t at hd
  simp only [ContinuousLinearMap.neg_apply,ContinuousLinearMap.mulLeftRight_apply,inv] at hd
  simp only [← Matrix.nonsing_inv_eq_ringInverse] at hd
  refine hd.congr_deriv ?_
  have r := Matrix.mul_nonsing_inv (S t) unit
  have l := Matrix.nonsing_inv_mul (S t) unit
  simp only [mul_add,add_mul,neg_inj]
  rw [mul_assoc _ (A * S t),mul_assoc A, r,mul_one,← mul_assoc _ (S t) B,l,one_mul]

theorem quadratic_precision_constant (S A : ℝ → Mat n)
    (sc : ContinuousOn S (Ici 0)) (ac : ContinuousOn A (Ici 0))
    (ode : ∀ t > 0, HasDerivAt S (A t*S t + S t*(A t)ᵀ) t)
    (start : (S 0).det ≠ 0) (u : n → ℝ) (fixed : ∀ t > 0, A t *ᵥ u = 0)
    (T : ℝ) (hT : 0 ≤ T) :
    quadratic u (S T)⁻¹ = quadratic u (S 0)⁻¹ := by
  rcases hT.eq_or_lt with hT | hT
  · rw [← hT]
  have bc : ContinuousOn (fun t => (A t)ᵀ) (Ici 0) := continuous_id.matrix_transpose.comp_continuousOn ac
  have unit (t : ℝ) (ht : 0 ≤ t) : IsUnit (S t).det :=
    isUnit_iff_ne_zero.mpr (nonsingular_flow S A _ sc ac bc ode start _ ht)
  let q (t : ℝ) := quadratic u (S t)⁻¹
  have cont : ContinuousOn q (Icc 0 T) := by
    intro t ht
    have ct := (continuousAt_matrix_inv (S t) (NormedRing.inverse_continuousAt (unit t ht.1).unit)).comp_continuousWithinAt (sc t ht.1)
    exact (quadratic u).continuous.continuousAt.comp_continuousWithinAt (ct.mono Icc_subset_Ici_self)
  have deriv (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt q 0 t := by
    have d := (quadratic u).hasFDerivAt.comp_hasDerivAt t
      (inverse_derivative (unit t ht.1.le) (ode t ht.1))
    refine d.congr_deriv ?_
    simp only [map_neg,map_add]
    change -(u ⬝ᵥ ((S t)⁻¹*A t) *ᵥ u + u ⬝ᵥ ((A t)ᵀ*(S t)⁻¹) *ᵥ u) = 0
    rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_transpose_mulVec, fixed t ht.1]
    simp
  obtain ⟨x,hx,h⟩ := exists_hasDerivAt_eq_slope q _ hT cont deriv
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp h.symm).resolve_right (sub_ne_zero.mpr hT.ne'))

end GaussianAttention
end

section
open Set Filter Topology Matrix
open scoped Matrix.Norms.Frobenius
namespace GaussianAttention
set_option backward.isDefEq.respectTransparency false
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

theorem uncertainty (S : Mat n) (h : S.PosDef) (u : n → ℝ) :
    (u ⬝ᵥ u) * (u ⬝ᵥ u) ≤ quadratic u S * quadratic u S⁻¹ := by
  have cs := Matrix.PosDef.star_dotProduct_mulVec_mul_le h u (S⁻¹ *ᵥ u)
  have cancel : S *ᵥ (S⁻¹ *ᵥ u) = u := by
    rw [mulVec_mulVec,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit),one_mulVec]
  simp only [star_trivial,cancel] at cs
  change (u ⬝ᵥ u) * (u ⬝ᵥ u) ≤ (u ⬝ᵥ S *ᵥ u) * (u ⬝ᵥ S⁻¹ *ᵥ u)
  rwa [dotProduct_comm (S⁻¹ *ᵥ u) u] at cs

/-- The forward congruence equation preserves precision on the key kernel.
Consequently even an arbitrary accumulation point has rank at least its dimension. -/
theorem kernel_rank (R : Matrix m n ℝ) (S A : ℝ → Mat n) (L : Mat n)
    (sc : ContinuousOn S (Ici 0)) (ac : ContinuousOn A (Ici 0))
    (ode : ∀ t > 0, HasDerivAt S (A t*S t + S t*(A t)ᵀ) t)
    (start : (S 0).PosDef) (cov : ∀ t ≥ 0, (S t).PosSemidef)
    (invisible : ∀ t > 0, ∀ u, R *ᵥ u = 0 → A t *ᵥ u = 0)
    (l : Filter ℝ) [l.NeBot] (forward : ∀ᶠ t in l, 0 ≤ t) (lim : Tendsto S l (𝓝 L)) :
    Fintype.card n - R.rank ≤ L.rank := by
  have initial := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp start.isUnit)
  have bc : ContinuousOn (fun t => (A t)ᵀ) (Ici 0) :=
    continuous_id.matrix_transpose.comp_continuousOn ac
  have pos (t : ℝ) (ht : 0 ≤ t) := (cov t ht).posDef_iff_det_ne_zero.mpr
    (nonsingular_flow S A _ sc ac bc ode initial t ht)
  have joint (u : n → ℝ) (ru : R *ᵥ u = 0) (lu : L *ᵥ u = 0) : u = 0 := by
    have h := ((quadratic u).continuous.continuousAt.tendsto.comp lim).mul_const (quadratic u (S 0)⁻¹)
    have bound (t : ℝ) (ht : 0 ≤ t) : (u ⬝ᵥ u) * (u ⬝ᵥ u) ≤ quadratic u (S t) * quadratic u (S 0)⁻¹ := by
      rw [← quadratic_precision_constant S A sc ac ode initial u (fun t ht => invisible t ht u ru) t ht]
      exact uncertainty _ (pos t ht) _
    have endBound := ge_of_tendsto h (forward.mono fun t ht => bound t ht)
    change (u ⬝ᵥ u) * (u ⬝ᵥ u) ≤ (u ⬝ᵥ L *ᵥ u) * _ at endBound
    rw [lu,dotProduct_zero,zero_mul] at endBound
    by_contra hn
    have positive := Matrix.PosDef.dotProduct_mulVec_pos (Matrix.PosDef.one (n:=n) (R:=ℝ)) hn
    simp only [star_trivial,one_mulVec] at positive
    exact (not_lt_of_ge endBound) (mul_pos positive positive)
  let T := R.mulVecLin.ker
  let f : T →ₗ[ℝ] LinearMap.range L.mulVecLin := L.mulVecLin.rangeRestrict.comp T.subtype
  have inj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro u h
    have lu := congrArg Subtype.val h
    exact Subtype.ext (joint u.val u.property lu)
  have dim := f.finrank_le_finrank_of_injective inj
  have total := R.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at total
  change Module.finrank ℝ R.mulVecLin.ker ≤ Module.finrank ℝ L.mulVecLin.range at dim
  change Fintype.card n - Module.finrank ℝ R.mulVecLin.range ≤ Module.finrank ℝ L.mulVecLin.range
  omega

end GaussianAttention
end

section
open Set Filter Topology Matrix
namespace GaussianAttention
variable {i j k : Type} [Fintype j] {X : Type} {s : Filter X}

theorem matrix_product_limit {f : X → Matrix i j ℝ} {g : X → Matrix j k ℝ}
    {a : Matrix i j ℝ} {b : Matrix j k ℝ}
    (hf : Tendsto f s (𝓝 a)) (hg : Tendsto g s (𝓝 b)) :
    Tendsto (fun t => f t * g t) s (𝓝 (a*b)) := by
  have c : Continuous (fun p : Matrix i j ℝ × Matrix j k ℝ => p.1 * p.2) :=
    Continuous.matrix_mul (A:=Prod.fst) (B:=Prod.snd) continuous_fst continuous_snd
  exact (c.tendsto (a,b)).comp (hf.prodMk_nhds hg)

end GaussianAttention
end

section
open Set Filter Topology Matrix
open scoped Matrix.Norms.Frobenius
namespace GaussianAttention
set_option backward.isDefEq.respectTransparency false
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

inductive Head | softmax | squaredDistance

def visible (R : Matrix m n ℝ) (S : Mat n) : Mat m := R * S * Rᵀ

def weight (R : Matrix m n ℝ) (S : Mat n) : Head → Mat m
  | .softmax => 1
  | .squaredDistance => (2 : ℝ) • (1 + (2 : ℝ) • visible R S)⁻¹

def noise (H : Head) (R : Matrix m n ℝ) (S : Mat n) : Mat n :=
  (S * Rᵀ) * weight R S H * (S * Rᵀ)ᵀ

def velocity (H : Head) (R : Matrix m n ℝ) (V S : Mat n) : Mat n :=
  -(V * noise H R S + noise H R S * Vᵀ)

/-- Both Gaussian covariance equations, with positive definite initial covariance. -/
structure Trajectory (H : Head) (R : Matrix m n ℝ) (V : Mat n) (S : ℝ → Mat n) : Prop where
  continuous : ContinuousOn S (Ici 0)
  initial : (S 0).PosDef
  covariance : ∀ t ≥ 0, (S t).PosSemidef
  equation : ∀ t > 0, HasDerivAt S (velocity H R V (S t)) t

theorem positive_block (R : Matrix m n ℝ) {S : Mat n} (h : S.PosSemidef) :
    (1 + (2 : ℝ) • visible R S).PosDef := by
  apply Matrix.PosDef.one.add_posSemidef
  apply Matrix.PosSemidef.smul _ (by norm_num : (0:ℝ) ≤ 2)
  simpa [visible,Matrix.conjTranspose_eq_transpose_of_trivial] using h.mul_mul_conjTranspose_same R

theorem positive_weight (H : Head) (R : Matrix m n ℝ) {S : Mat n} (h : S.PosSemidef) :
    (weight R S H).PosDef := by
  cases H with
  | softmax => exact Matrix.PosDef.one
  | squaredDistance => exact (positive_block R h).inv.smul (by norm_num : (0:ℝ) < 2)

theorem weight_continuous (H : Head) (R : Matrix m n ℝ) {S : Mat n} (h : S.PosSemidef) :
    ContinuousAt (fun X => weight R X H) S := by
  cases H with
  | softmax => exact continuousAt_const
  | squaredDistance =>
    let b (X : Mat n) : Mat m := 1 + (2:ℝ) • visible R X
    have bc : Continuous b := by dsimp [b,visible]; fun_prop
    have unit := (Matrix.isUnit_iff_isUnit_det _).mp (positive_block R h).isUnit
    have inv := (continuousAt_matrix_inv (b S) (NormedRing.inverse_continuousAt unit.unit)).comp bc.continuousAt
    exact (continuousAt_const : ContinuousAt (fun _ : Mat n => (2:ℝ)) S).smul inv

theorem transpose_eq {S : Mat n} (h : S.PosSemidef) : Sᵀ = S := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h.isHermitian.eq

def transport (H : Head) (R : Matrix m n ℝ) (V S : Mat n) : Mat n :=
  -(V * (S * Rᵀ) * weight R S H * R)

theorem congruence (H : Head) (R : Matrix m n ℝ) (V S : Mat n) (h : S.PosSemidef) :
    velocity H R V S = transport H R V S * S + S * (transport H R V S)ᵀ := by
  simp only [velocity,transport,noise,transpose_mul,transpose_transpose,transpose_neg,
    transpose_eq h,transpose_eq (positive_weight H R h).posSemidef,neg_mul,mul_neg,
    ← neg_add,Matrix.mul_assoc]

theorem finite_limit_lower {H : Head} {R : Matrix m n ℝ} {V L : Mat n} {S : ℝ → Mat n}
    (traj : Trajectory H R V S) (l : Filter ℝ) [l.NeBot] (forward : ∀ᶠ t in l, 0 ≤ t)
    (lim : Tendsto S l (𝓝 L)) : Fintype.card n - R.rank ≤ L.rank := by
  refine kernel_rank R S (fun t => transport H R V (S t)) L traj.continuous ?_ ?_ traj.initial traj.covariance ?_ l forward lim
  · intro t ht
    have st := traj.continuous t ht
    have wt := (weight_continuous H R (traj.covariance t ht)).tendsto.comp st
    have m1 := matrix_product_limit st (tendsto_const_nhds (x := Rᵀ))
    have m2 := matrix_product_limit (tendsto_const_nhds (x := V)) m1
    have m3 := matrix_product_limit m2 wt
    exact (matrix_product_limit m3 (tendsto_const_nhds (x := R))).neg
  · intro t ht
    rw [← congruence _ _ _ _ (traj.covariance t ht.le)]
    exact traj.equation t ht
  · intro t ht u hu
    simp only [transport, Matrix.neg_mulVec,← Matrix.mulVec_mulVec,hu,Matrix.mulVec_zero,neg_zero]

end GaussianAttention
end

section
open Matrix MeasureTheory MvPolynomial
namespace GaussianAttention
variable {n : Type} [Fintype n] [DecidableEq n]

/-- The coefficient matrix for B ↦ VB + BVᵀ, using ordered pairs of indices. -/
def lyapunov {K : Type} [CommRing K] (V : Matrix n n K) : Matrix (n × n) (n × n) K :=
  fun a b => (if a.2 = b.2 then V a.1 b.1 else 0) +
    (if a.1 = b.1 then V a.2 b.2 else 0)

theorem lyapunov_mulVec (V B : Matrix n n ℝ) (a : n × n) :
    (lyapunov V *ᵥ (fun p => B p.1 p.2)) a = (V*B+B*Vᵀ) a.1 a.2 := by
  rw [Matrix.mulVec, dotProduct]
  simp only [Fintype.sum_prod_type,lyapunov, add_mul, Finset.sum_add_distrib,
    Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,ite_mul,zero_mul]
  simp [mul_comm]

theorem lyapunov_one : lyapunov (1 : Matrix n n ℝ) = (2:ℝ) • (1 : Matrix (n × n) (n × n) ℝ) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  by_cases x : i = k <;> by_cases y : j = l <;> simp [lyapunov,Matrix.one_apply, x,y] <;> norm_num

theorem generic_lyapunov :
    ∀ᵐ v : (n × n) → ℝ, ∀ B : Matrix n n ℝ,
      (show Matrix n n ℝ from fun i j => v (i,j)) * B + B * (show Matrix n n ℝ from fun i j => v (i,j))ᵀ = 0 → B = 0 := by
  let P : Matrix n n (MvPolynomial (n × n) ℝ) := fun i j => X (i,j)
  let p := (lyapunov P).det
  have evaldet (v : n × n → ℝ) :
      eval v p = (lyapunov (fun i j => v (i,j))).det := by
    change eval v (lyapunov P).det = _
    rw [RingHom.map_det]
    congr 1
    ext ⟨i,j⟩ ⟨k,l⟩
    by_cases h : i=k <;> by_cases h' : j=l <;> simp [Matrix.map_apply,lyapunov,P,h,h']
  have nz : p ≠ 0 := by
    intro no
    let v : n × n → ℝ := fun a => (1 : Matrix n n ℝ) a.1 a.2
    have h := evaldet v
    rw [no,map_zero] at h
    change 0 = (lyapunov (1 : Matrix n n ℝ)).det at h
    rw [lyapunov_one,Matrix.det_smul,Matrix.det_one,mul_one] at h
    exact (pow_ne_zero _ (by norm_num : (2:ℝ) ≠ 0)) h.symm
  filter_upwards [GaussianAttention.PolynomialMeasure.ae_poly p nz] with v good
  intro B bad
  rw [evaldet] at good
  have inj := Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr good))
  have flat : (fun a : n × n => B a.1 a.2) = 0 := by
    apply inj
    rw [Matrix.mulVec_zero]
    funext a
    exact (lyapunov_mulVec (fun i j => v (i,j)) B a).trans (congrFun (congrFun bad a.1) a.2)
  ext i j
  exact congrFun flat (i,j)

end GaussianAttention
end

section
open Set Filter Topology Matrix MeasureTheory
open scoped Matrix.Norms.Frobenius
namespace GaussianAttention
set_option backward.isDefEq.respectTransparency false
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Apply the mean value theorem on successive unit intervals. If a function and
its derivative have finite limits at positive infinity, the derivative tends to zero. -/
theorem derivative_limit {f g : ℝ → ℝ} {a b : ℝ} (fc : ContinuousOn f (Ici 0))
    (df : ∀ t > 0, HasDerivAt f (g t) t) (hf : Tendsto f atTop (𝓝 a))
    (hg : Tendsto g atTop (𝓝 b)) : b = 0 := by
  have step (k : ℕ) : ∃ t ∈ Ioo (k:ℝ) (k+1), g t = f (k+1)-f k := by
    obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope f g (show (k:ℝ) < k+1 by linarith)
      (fc.mono (fun z hz => (Nat.cast_nonneg k).trans hz.1))
      (fun z hz => df z ((Nat.cast_nonneg k).trans_lt hz.1))
    exact ⟨t,ht,by simpa using e⟩
  choose t inside eq using step
  have tt : Tendsto t atTop atTop := tendsto_atTop_mono (fun k => (inside k).1.le) tendsto_natCast_atTop_atTop
  have shifted : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact tendsto_nhds_unique (hg.comp tt)
    (by simpa only [Function.comp_def,eq,sub_self] using
      ((hf.comp shifted).sub (hf.comp tendsto_natCast_atTop_atTop)))

theorem limit_covariance {S : ℝ → Mat n} {L : Mat n}
    (cov : ∀ t ≥ 0, (S t).PosSemidef) (lim : Tendsto S atTop (𝓝 L)) : L.PosSemidef := by
  have herm : Lᵀ = L := tendsto_nhds_unique (continuous_id.matrix_transpose.continuousAt.tendsto.comp lim)
    (lim.congr' ((eventually_ge_atTop (0:ℝ)).mono fun t ht => (transpose_eq (cov t ht)).symm))
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using herm
  · intro u
    simp only [star_trivial]
    exact ge_of_tendsto ((quadratic u).continuous.continuousAt.tendsto.comp lim)
      ((eventually_ge_atTop (0:ℝ)).mono fun t ht => by
        change 0 ≤ u ⬝ᵥ S t *ᵥ u
        simpa only [star_trivial] using (cov t ht).dotProduct_mulVec_nonneg u)

theorem stationary {H : Head} {R : Matrix m n ℝ} {V L : Mat n} {S : ℝ → Mat n}
    (traj : Trajectory H R V S) (lim : Tendsto S atTop (𝓝 L)) :
    velocity H R V L = 0 := by
  have wc := weight_continuous H R (limit_covariance traj.covariance lim)
  have idL : Tendsto (fun X : Mat n => X) (𝓝 L) (𝓝 L) := tendsto_id
  have cm := matrix_product_limit idL (tendsto_const_nhds (x := Rᵀ))
  have ct := continuous_id.matrix_transpose.continuousAt.tendsto.comp cm
  have cb := matrix_product_limit (matrix_product_limit cm wc.tendsto) ct
  have vc : ContinuousAt (velocity H R V) L :=
    ((matrix_product_limit (tendsto_const_nhds (x := V)) cb).add
      (matrix_product_limit cb (tendsto_const_nhds (x := Vᵀ)))).neg
  ext i j
  let entry : Mat n →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun X => X i j, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  exact derivative_limit (entry.continuous.comp_continuousOn traj.continuous)
    (fun t ht => entry.hasFDerivAt.comp_hasDerivAt t (traj.equation t ht))
    (entry.continuous.continuousAt.tendsto.comp lim)
    (entry.continuous.continuousAt.tendsto.comp (vc.tendsto.comp lim))

theorem noise_zero {H : Head} {R : Matrix m n ℝ} {L : Mat n}
    (pos : L.PosSemidef) (zero : noise H R L = 0) : L*Rᵀ = 0 := by
  let M := L*Rᵀ
  let E := weight R L H
  have hE := positive_weight H R pos
  have row (i : n) : M i = 0 := by
    by_contra nonzero
    have posrow := hE.dotProduct_mulVec_pos nonzero
    simp only [star_trivial] at posrow
    have diag := congrFun (congrFun zero i) i
    change ((M * E) * Mᵀ) i i = 0 at diag
    change M i ⬝ᵥ E *ᵥ M i > 0 at posrow
    rw [Matrix.dotProduct_mulVec] at posrow
    exact posrow.ne' diag
  exact funext row

theorem rank_of_nonresonance {H : Head} {R : Matrix m n ℝ} {V L : Mat n} {S : ℝ → Mat n}
    (regular : ∀ B : Mat n, V*B+B*Vᵀ=0 → B=0)
    (traj : Trajectory H R V S) (lim : Tendsto S atTop (𝓝 L)) :
    LinearMap.range L.mulVecLin = LinearMap.ker R.mulVecLin ∧ L.rank = Fintype.card n - R.rank := by
  have eq := stationary traj lim
  have zero : noise H R L = 0 := regular _ (neg_eq_zero.mp eq)
  have ps := limit_covariance traj.covariance lim
  have mr := noise_zero ps zero
  have rm : R*L=0 := by simpa [Matrix.transpose_mul,transpose_eq ps] using congrArg Matrix.transpose mr
  have lo := finite_limit_lower traj atTop (eventually_ge_atTop 0) lim
  have hi := Matrix.rank_add_rank_le_card_of_mul_eq_zero rm
  have rankEq : L.rank = Fintype.card n - R.rank := by omega
  refine ⟨?_,rankEq⟩
  apply Submodule.eq_of_le_of_finrank_le
  · intro v hv
    obtain ⟨x,rfl⟩ := hv
    change R *ᵥ (L *ᵥ x) = 0
    simp [mulVec_mulVec,rm]
  · have h := R.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_pi] at h
    change Module.finrank ℝ R.mulVecLin.ker ≤ L.rank
    change R.rank + _ = _ at h
    omega

/-- One full-Lebesgue-measure set of value matrices works for both heads,
all key projections, all initial positive definite covariances and all convergent runs. -/
theorem almost_every_value :
    ∀ᵐ v : (n × n) → ℝ, ∀ (H : Head) (R : Matrix m n ℝ) (S : ℝ → Mat n) (L : Mat n),
      Trajectory H R (fun i j => v (i,j)) S → Tendsto S atTop (𝓝 L) →
      LinearMap.range L.mulVecLin = LinearMap.ker R.mulVecLin ∧ L.rank = Fintype.card n - R.rank := by
  filter_upwards [generic_lyapunov (n:=n)] with v reg
  intro H R S L h lim
  exact rank_of_nonresonance reg h lim

/-- The numerical rank prediction for a value matrix with any density and a
key of rank floor(d/2). The same full-measure event works for both heads. -/
theorem half_rank_with_density (μ : Measure ((n × n) → ℝ)) (dom : μ ≪ volume) :
    ∀ᵐ v ∂μ, ∀ (H : Head) (R : Matrix m n ℝ) (S : ℝ → Mat n) (L : Mat n),
      R.rank = Fintype.card n / 2 → Trajectory H R (fun i j => v (i,j)) S →
      Tendsto S atTop (𝓝 L) → L.rank = (Fintype.card n + 1) / 2 := by
  filter_upwards [dom.ae_le (almost_every_value (n:=n) (m:=m))] with v good
  intro H R S L half traj lim
  have dim := (good H R S L traj lim).2
  omega

end GaussianAttention
end
