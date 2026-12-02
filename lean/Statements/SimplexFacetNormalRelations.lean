module

public import Mathlib.Order.Hom.Set
public import Mathlib.Order.Fin.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.MvPolynomial.Polynomial
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace SparseGeneric
noncomputable section
open MvPolynomial MeasureTheory Filter Set

abbrev Poly (T : Type) := MvPolynomial T ℝ

theorem some_nonzero {T : Type} {p : Poly T} (h : p≠0) : ∃x,eval x p≠0 := by
  by_contra! h'; exact h (MvPolynomial.funext (by simpa using h'))

/-- A nonzero real polynomial vanishes on a Lebesgue-null set. Splitting off
the first coordinate reduces this to finitely many scalar roots and Fubini. -/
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

end
end SparseGeneric

noncomputable section
namespace SimplexFacetNormal
open Finset Matrix MeasureTheory

abbrev Face (n k : ℕ) := Fin k ↪o Fin n

noncomputable local instance faceFintype (n k : ℕ) : Fintype (Face n k) :=
  Fintype.ofInjective (fun f : Face n k => (f : Fin k → Fin n)) DFunLike.coe_injective

noncomputable local instance faceDecEq (n k : ℕ) : DecidableEq (Face n k) := Classical.decEq _

def delete {k n : ℕ} (f : Face n (k+1)) (j : Fin (k+1)) : Face n k :=
  (Fin.succAboveOrderEmb j).trans f

/-- The oriented simplicial boundary coefficient at each codimension-one face. -/
def boundary {k n : ℕ} (c : Face n (k+1) → ℝ) (g : Face n k) : ℝ := by
  classical
  exact ∑ f, ∑ j, if delete f j = g then c f * (-1)^j.val else 0

def minor {R : Type*} [CommRing R] {k n : ℕ}
    (x : Fin n × Fin (k+1) → R) (g : Face n k) (a : Fin (k+1)) : R :=
  (Matrix.of (fun i j : Fin k => x (g i, a.succAbove j))).det

/-- The signed affine cofactor, formed from the column of ones and all
coordinate columns except the indicated one. -/
def normal {R : Type*} [CommRing R] {k n : ℕ}
    (x : Fin n × Fin (k+1) → R) (f : Face n (k+1)) (a : Fin (k+1)) : R :=
  (-1)^a.val * (Matrix.of (fun i : Fin (k+1) => Fin.cons 1 (fun j => x (f i, a.succAbove j)))).det

def relation {k n : ℕ} (c : Face n (k+1) → ℝ) (x : Fin n × Fin (k+1) → ℝ) :
    Fin (k+1) → ℝ := fun a => ∑ f, c f * normal x f a

private theorem expand {R : Type*} [CommRing R] {k n : ℕ}
    (x : Fin n × Fin (k+1) → R) (f : Face n (k+1)) (a : Fin (k+1)) :
    normal x f a = (-1)^a.val * ∑ j, (-1)^j.val * minor x (delete f j) a := by
  unfold normal
  rw [Matrix.det_succ_column_zero]
  simp only [Matrix.of_apply, Fin.cons_zero, mul_one]
  rfl

private theorem regroup {k n : ℕ} (c : Face n (k+1) → ℝ) (x : Fin n × Fin (k+1) → ℝ)
    (a : Fin (k+1)) :
    relation c x a = (-1)^a.val * ∑ g, boundary c g * minor x g a := by
  classical
  unfold relation
  simp_rw [expand, ←mul_assoc, mul_comm (c _) ((-1 : ℝ)^a.val), mul_assoc, ←mul_sum]
  congr 1
  unfold boundary
  simp_rw [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro j _
  simp [mul_assoc]

private def probe {k n : ℕ} (f : Face n k) (z : Fin n × Fin (k+1)) : ℝ := by
  classical
  exact if ∃ i, z.1 = f i ∧ z.2 = i.succ then 1 else 0

private theorem probe_minor {k n : ℕ} (f g : Face n k) :
    minor (probe f) g 0 = if g = f then 1 else 0 := by
  classical
  by_cases h : g = f
  · subst g
    have eqn : Matrix.of (fun i j : Fin k => probe f (f i, (0 : Fin (k+1)).succAbove j)) = (1 : Matrix (Fin k) (Fin k) ℝ) := by
      ext i j
      simp [probe, Matrix.one_apply, f.injective.eq_iff, eq_comm]
    rw [minor, eqn, Matrix.det_one]
    simp
  · have missing : ∃ i, g i ∉ Set.range f := by
      by_contra! all
      apply h
      apply OrderEmbedding.range_inj_of_wellFoundedLT.mp
      apply Set.eq_of_subset_of_card_le
      · rintro _ ⟨i,rfl⟩
        exact all i
      · rw [Set.card_range_of_injective f.injective, Set.card_range_of_injective g.injective]
    obtain ⟨i, hi⟩ := missing
    simp only [h, ite_false, minor]
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    have hn : g i ≠ f j := fun eqn => hi ⟨j, eqn.symm⟩
    simp [probe, hn]

theorem universal_iff_cycle {k n : ℕ} (c : Face n (k+1) → ℝ) :
    (∀ x, relation c x = 0) ↔ boundary c = 0 := by
  classical
  constructor
  · intro all
    funext g
    have h := congrFun (all (probe g)) 0
    rw [regroup] at h
    simpa [probe_minor, mul_ite] using h
  · intro h x
    funext a
    simp [regroup, h]

private theorem eval_minor {k n : ℕ} (x : Fin n × Fin (k+1) → ℝ) (g : Face n k) (a : Fin (k+1)) :
    MvPolynomial.eval x (minor (fun z => MvPolynomial.X z) g a) = minor x g a := by
  unfold minor
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp

/-- Joint absolute continuity suffices, with no independence assumption. -/
theorem noncycle_ae {k n : ℕ} (c : Face n (k+1) → ℝ) (nc : boundary c ≠ 0)
    (μ : Measure (Fin n × Fin (k+1) → ℝ)) (ac : μ ≪ volume) :
    ∀ᵐ x ∂μ, relation c x ≠ 0 := by
  classical
  let p : MvPolynomial (Fin n × Fin (k+1)) ℝ :=
    ∑ g, MvPolynomial.C (boundary c g) * minor (fun z => MvPolynomial.X z) g 0
  have val (x : Fin n × Fin (k+1) → ℝ) : MvPolynomial.eval x p = relation c x 0 := by
    simp [p, regroup, eval_minor]
  have pn : p ≠ 0 := by
    intro eqp
    apply nc
    funext g
    have := val (probe g)
    rw [eqp, map_zero, regroup] at this
    simpa [probe_minor, mul_ite] using this.symm
  filter_upwards [ac.ae_le (SparseGeneric.ae_poly _ pn)] with x hx
  intro eqr
  apply hx
  rw [val, eqr]
  rfl



def omittedNormal {k : ℕ} (x : Fin (k+2) × Fin (k+1) → ℝ) (i : Fin (k+2)) :
    Fin (k+1) → ℝ := normal x (Fin.succAboveOrderEmb i)

private theorem equilibrium {k : ℕ} (x : Fin (k+2) × Fin (k+1) → ℝ) (a : Fin (k+1)) :
    ∑ i : Fin (k+2), (-1 : ℝ)^i.val * omittedNormal x i a = 0 := by
  let A : Matrix (Fin (k+2)) (Fin (k+2)) ℝ :=
    Matrix.of (fun i => Fin.cons 1 (Fin.cons 1 (fun j => x (i,a.succAbove j))))
  have zero : A.det = 0 := Matrix.det_zero_of_column_eq (i := 0) (j := (0 : Fin (k+1)).succ)
    (by simp) (by intro i; rfl)
  rw [Matrix.det_succ_column_zero] at zero
  have eqn (i : Fin (k+2)) : omittedNormal x i a =
      (-1)^a.val * (A.submatrix i.succAbove Fin.succ).det := rfl
  simp_rw [eqn, ←mul_assoc, mul_comm ((-1 : ℝ)^(_ : Fin (k+2)).val) ((-1 : ℝ)^a.val), mul_assoc,
    ←mul_sum]
  simpa [A] using congrArg (fun z => (-1 : ℝ)^a.val * z) zero

private theorem balanced {k : ℕ} (x : Fin (k+2) × Fin (k+1) → ℝ) :
    let s := univ.filter (fun i : Fin (k+2) => Even i.val)
    ∑ i ∈ s, omittedNormal x i = ∑ i ∈ sᶜ, omittedNormal x i := by
  intro s
  funext a
  simp only [Finset.sum_apply]
  have eqn := equilibrium x a
  rw [←s.sum_add_sum_compl] at eqn
  have evenSum : (∑ i ∈ s, (-1 : ℝ)^i.val * omittedNormal x i a) = ∑ i ∈ s, omittedNormal x i a := by
    apply sum_congr rfl
    intro i hi
    have parity : Even i.val := (mem_filter.mp hi).2
    rw [parity.neg_one_pow, one_mul]
  have oddSum : (∑ i ∈ sᶜ, (-1 : ℝ)^i.val * omittedNormal x i a) = -(∑ i ∈ sᶜ, omittedNormal x i a) := by
    rw [←sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    have parity : Odd i.val := Nat.not_even_iff_odd.mp (by simpa [s] using hi)
    rw [parity.neg_one_pow, neg_one_mul]
  rw [evenSum,oddSum] at eqn
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using eqn)

/-- A fixed proper span contains the sum of all normals outside its index set
for every sample in every dimension at least two. -/
theorem fixed_span_counterexample (k : ℕ) (hk : 1 ≤ k) :
    ∃ s : Finset (Fin (k+2)), s.card < k+1 ∧
      ∀ x : Fin (k+2) × Fin (k+1) → ℝ,
        let W := Submodule.span ℝ (omittedNormal x '' (s : Set (Fin (k+2))))
        W < ⊤ ∧ (∑ i ∈ sᶜ, omittedNormal x i) ∈ W := by
  classical
  let e := univ.filter (fun i : Fin (k+2) => Even i.val)
  have chooseSmall : ∃ s : Finset (Fin (k+2)), s.card < k+1 ∧ ∀ x, ∑ i ∈ s, omittedNormal x i =
      ∑ i ∈ sᶜ, omittedNormal x i := by
    by_cases h : e.card < k+1
    · exact ⟨e, h, balanced⟩
    · refine ⟨eᶜ, ?_, fun x => by simpa [e] using (balanced x).symm⟩
      rw [card_compl, Fintype.card_fin]
      omega
  obtain ⟨s, hs, eqn⟩ := chooseSmall
  refine ⟨s, hs, fun x => ?_⟩
  constructor
  · apply span_lt_top_of_ncard_lt_finrank ((s.finite_toSet).image _)
    apply lt_of_le_of_lt (Set.ncard_image_le s.finite_toSet)
    simpa using hs
  · rw [←eqn x]
    apply Submodule.sum_mem
    intro i hi
    exact Submodule.subset_span ⟨i,hi,rfl⟩

end SimplexFacetNormal
