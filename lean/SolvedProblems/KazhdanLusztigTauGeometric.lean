/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Adapted for Lean 4.35 from TauCetiProject/TauCeti at
fe5e81a62d72e47efd485db35d0a5585ad7b7407 (TauCeti/GroupTheory/Coxeter).
Only the results needed for the mask comparison are included.
See lean/LICENSE-TauCeti for the license.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.Coxeter.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RepresentationTheory.Basic

public section

theorem TauCeti.sin_pi_div_pos {x : ℝ} (hx : 1 < x) : 0 < Real.sin (Real.pi / x) := by
  have hp : 0 < x := by linarith
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self Real.pi_pos hx)

open Real

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B)

/-! ### The canonical bilinear form -/

/-- **The canonical bilinear form of a Coxeter matrix** on the free real vector space on the
index set: the symmetric form whose Gram matrix in the basis of simple roots has entries
`-cos (π / M i i')`. The diagonal entries are `-cos π = 1`, and a pair of indices with no
relation between them (`M i i' = 0`, read as `∞`) contributes `-cos 0 = -1`. -/
noncomputable def geometricForm : LinearMap.BilinForm ℝ (B →₀ ℝ) :=
  Finsupp.linearCombination ℝ fun i ↦
    Finsupp.linearCombination ℝ fun i' ↦ -cos (π / M i i')

/-- **The Gram matrix of the canonical form** in the basis of simple roots. -/
@[simp]
theorem geometricForm_single_single (i i' : B) (a b : ℝ) :
    M.geometricForm (Finsupp.single i a) (Finsupp.single i' b) =
      a * b * -cos (π / M i i') := by
  simp only [geometricForm, Finsupp.linearCombination_single, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- The diagonal entries of the canonical form are `1`, the Coxeter matrix having `1` on its
diagonal and `-cos π` being `1`. -/
theorem geometricForm_single_self (i : B) :
    M.geometricForm (Finsupp.single i 1) (Finsupp.single i 1) = 1 := by
  simp

/-- **The canonical form is symmetric**, the Coxeter matrix being symmetric. -/
theorem geometricForm_comm (u v : B →₀ ℝ) : M.geometricForm u v = M.geometricForm v u := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u₁ u₂ h₁ h₂ => simp [h₁, h₂]
  | single i a =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v₁ v₂ h₁ h₂ => simp [h₁, h₂]
    | single i' b =>
      rw [geometricForm_single_single, geometricForm_single_single, M.symmetric i i']
      ring

/-! ### The simple reflections -/

/-- **The simple reflection of the geometric representation** attached to an index `i`: the
reflection `v ↦ v - 2 B(αᵢ, v) αᵢ` of the free real vector space on the index set in the
hyperplane orthogonal to the `i`-th simple root `αᵢ`, for the canonical form `B`. -/
noncomputable def geometricReflection (i : B) : Module.End ℝ (B →₀ ℝ) :=
  LinearMap.id -
    (LinearMap.toSpanSingleton ℝ (B →₀ ℝ) (Finsupp.single i 1)).comp
      ((2 : ℝ) • M.geometricForm (Finsupp.single i 1))

/-- **The reflection formula** `v ↦ v - 2 B(αᵢ, v) αᵢ`. -/
@[simp]
theorem geometricReflection_apply (i : B) (v : B →₀ ℝ) :
    M.geometricReflection i v =
      v - (2 * M.geometricForm (Finsupp.single i 1) v) • Finsupp.single i 1 := by
  simp [geometricReflection, LinearMap.toSpanSingleton_apply]

/-- **The `i`-th simple reflection negates the `i`-th simple root.** -/
theorem geometricReflection_apply_single_self (i : B) :
    M.geometricReflection i (Finsupp.single i 1) = -Finsupp.single i (1 : ℝ) := by
  rw [geometricReflection_apply, geometricForm_single_self]
  module

/-- A simple reflection on the plane of two simple roots, in their specified order. -/
theorem geometricReflection_apply_pair (i j : B) (a b : ℝ) :
    M.geometricReflection i (a • Finsupp.single i 1 + b • Finsupp.single j 1) =
      (2 * cos (π / M i j) * b - a) • Finsupp.single i 1 + b • Finsupp.single j 1 := by
  simp only [geometricReflection_apply, map_add, map_smul, geometricForm_single_single,
    diagonal, Nat.cast_one, div_one, cos_pi]
  module

/-- **A simple reflection changes only the coefficient of its own simple root.** -/
theorem geometricReflection_apply_apply_of_ne {i j : B} (h : j ≠ i) (v : B →₀ ℝ) :
    M.geometricReflection i v j = v j := by
  simp [h.symm]

/-- A vector orthogonal to the `i`-th simple root is fixed by the `i`-th simple reflection. -/
theorem geometricReflection_apply_of_eq_zero {i : B} {v : B →₀ ℝ}
    (h : M.geometricForm (Finsupp.single i 1) v = 0) : M.geometricReflection i v = v := by
  simp [h]

/-- **The simple reflections are involutions.** -/
theorem geometricReflection_mul_self (i : B) :
    M.geometricReflection i * M.geometricReflection i = 1 := by
  refine LinearMap.ext fun v ↦ ?_
  simp only [Module.End.mul_apply, Module.End.one_apply, geometricReflection_apply, map_sub,
    map_smul, geometricForm_single_self]
  module

/-- **The simple reflections preserve the canonical form**, so the geometric representation is
orthogonal for it. -/
theorem geometricForm_geometricReflection (i : B) (u v : B →₀ ℝ) :
    M.geometricForm (M.geometricReflection i u) (M.geometricReflection i v) =
      M.geometricForm u v := by
  simp only [geometricReflection_apply, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, geometricForm_single_self,
    M.geometricForm_comm (Finsupp.single i 1) u]
  ring

/-! ### The rank-two computation -/

section RankTwo

variable (i i' : B)

/-- **One step of the rotation.** On the plane spanned by the two simple roots `αᵢ` and `αᵢ'`,
the composite of the two simple reflections acts by the matrix
`!![4 c ^ 2 - 1, -(2 c); 2 c, -1]` of determinant one, where `c = cos (π / M i i')`. For the
degenerate instance `i = i'` the two coordinates coincide and the formula still holds, both
sides then being the identity. -/
private theorem geometricReflection_mul_apply (x y : ℝ) :
    (M.geometricReflection i * M.geometricReflection i')
        (x • Finsupp.single i (1 : ℝ) + y • Finsupp.single i' (1 : ℝ)) =
      ((4 * cos (π / M i i') ^ 2 - 1) * x - 2 * cos (π / M i i') * y) •
          Finsupp.single i (1 : ℝ) +
        (2 * cos (π / M i i') * x - y) • Finsupp.single i' (1 : ℝ) := by
  rw [Module.End.mul_apply, add_comm (x • _), M.geometricReflection_apply_pair i' i,
    add_comm (_ • Finsupp.single i' 1), M.geometricReflection_apply_pair, M.symmetric i' i]
  module

/-- The composite of the two simple reflections in the other order is its inverse. -/
private theorem geometricReflection_mul_mul_geometricReflection_mul :
    (M.geometricReflection i * M.geometricReflection i') *
        (M.geometricReflection i' * M.geometricReflection i) = 1 := by
  rw [mul_assoc, ← mul_assoc (M.geometricReflection i'), M.geometricReflection_mul_self i',
    one_mul, M.geometricReflection_mul_self i]

/-- A vector orthogonal to both simple roots is fixed by every power of the rotation. -/
private theorem pow_geometricReflection_mul_apply_eq_self {v : B →₀ ℝ}
    (h : M.geometricForm (Finsupp.single i 1) v = 0)
    (h' : M.geometricForm (Finsupp.single i' 1) v = 0) (k : ℕ) :
    ((M.geometricReflection i * M.geometricReflection i') ^ k) v = v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, Module.End.mul_apply,
      M.geometricReflection_apply_of_eq_zero h', M.geometricReflection_apply_of_eq_zero h]

/-- The `cos` half of the induction step of `pow_geometricReflection_mul_apply_single`, as an
identity of real numbers: the Pythagorean relation between `s` and `c` is what makes it hold. -/
private theorem cos_rotation_step {u w c s : ℝ} (hs : s ≠ 0) (hsc : s ^ 2 = 1 - c ^ 2) :
    (4 * c ^ 2 - 1) * (u + c * (w / s)) - 2 * c * (w / s) =
      u * (2 * c ^ 2 - 1) - w * (2 * s * c) +
        c * ((w * (2 * c ^ 2 - 1) + u * (2 * s * c)) / s) := by
  field_simp
  linear_combination (2 * c * w) * hsc

/-- The `sin` half of the induction step of `pow_geometricReflection_mul_apply_single`. -/
private theorem sin_rotation_step {u w c s : ℝ} (hs : s ≠ 0) :
    2 * c * (u + c * (w / s)) - w / s = (w * (2 * c ^ 2 - 1) + u * (2 * s * c)) / s := by
  field_simp
  ring

/-- **The rotation formula.** Writing `θ = π / M i i'`, the `k`-th power of the composite of the
two simple reflections acts on the first simple root as the rotation through the angle `2 k θ`
of the plane the two simple roots span, the plane being Euclidean for the canonical form as soon
as `sin θ ≠ 0`. -/
private theorem pow_geometricReflection_mul_apply_single
    (hs : sin (π / M i i') ≠ 0) (k : ℕ) :
    ((M.geometricReflection i * M.geometricReflection i') ^ k) (Finsupp.single i 1) =
      (cos (2 * k * (π / M i i')) +
            cos (π / M i i') * (sin (2 * k * (π / M i i')) / sin (π / M i i'))) •
          Finsupp.single i (1 : ℝ) +
        (sin (2 * k * (π / M i i')) / sin (π / M i i')) • Finsupp.single i' (1 : ℝ) := by
  have hsc := Real.sin_sq (π / M i i')
  induction k with
  | zero => simp
  | succ k ih =>
    have hangle : 2 * ((k : ℝ) + 1) * (π / M i i') =
        2 * k * (π / M i i') + 2 * (π / M i i') := by ring
    rw [pow_succ', Module.End.mul_apply, ih, M.geometricReflection_mul_apply i i']
    push_cast
    rw [hangle, Real.cos_add, Real.sin_add, Real.cos_two_mul, Real.sin_two_mul,
      cos_rotation_step hs hsc, sin_rotation_step hs]

/-- At `k = M i i'` the angle `2 k θ` is `2 π`, so the rotation returns the first simple root. -/
private theorem pow_geometricReflection_mul_apply_single_left
    (hs : sin (π / M i i') ≠ 0) (hm : (M i i' : ℝ) ≠ 0) :
    ((M.geometricReflection i * M.geometricReflection i') ^ M i i') (Finsupp.single i 1) =
      Finsupp.single i (1 : ℝ) := by
  have hangle : 2 * (M i i' : ℝ) * (π / M i i') = 2 * π := by field_simp
  rw [M.pow_geometricReflection_mul_apply_single i i' hs, hangle, Real.cos_two_pi,
    Real.sin_two_pi]
  simp

/-- The same for the second simple root, by the inverse rotation with the indices exchanged. -/
private theorem pow_geometricReflection_mul_apply_single_right
    (hs : sin (π / M i i') ≠ 0) (hm : (M i i' : ℝ) ≠ 0) :
    ((M.geometricReflection i * M.geometricReflection i') ^ M i i') (Finsupp.single i' 1) =
      Finsupp.single i' (1 : ℝ) := by
  have hsym : M i' i = M i i' := M.symmetric i' i
  have hswap := M.pow_geometricReflection_mul_apply_single_left i' i (by rwa [hsym]) (by rwa [hsym])
  rw [hsym] at hswap
  have hinv := LinearMap.congr_fun (pow_mul_pow_eq_one (M i i')
    (M.geometricReflection_mul_mul_geometricReflection_mul i i')) (Finsupp.single i' 1)
  rwa [Module.End.mul_apply, hswap, Module.End.one_apply] at hinv

/-- **The braid relation in the geometric representation**, for a finite Coxeter-matrix entry at
least two: the rotation through `2 π / M i i'` has order dividing `M i i'`. The plane spanned by
the two simple roots is Euclidean, so it splits off its orthogonal complement, on which the
rotation is the identity. -/
private theorem geometricReflection_mul_pow_eq_one (hm : 2 ≤ M i i') :
    (M.geometricReflection i * M.geometricReflection i') ^ M i i' = 1 := by
  have hm0 : (M i i' : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hs : sin (π / M i i') ≠ 0 :=
    (TauCeti.sin_pi_div_pos (by exact_mod_cast hm : (1 : ℝ) < M i i')).ne'
  have hden : (1 : ℝ) - cos (π / M i i') ^ 2 ≠ 0 := by
    rw [← Real.sin_sq]
    exact pow_ne_zero 2 hs
  refine LinearMap.ext fun v ↦ ?_
  rw [Module.End.one_apply]
  -- split `v` into a vector of the plane of the two simple roots and one orthogonal to both
  obtain ⟨x, y, hx, hy⟩ :
      ∃ x y : ℝ,
        M.geometricForm (Finsupp.single i 1)
            (v - (x • Finsupp.single i (1 : ℝ) + y • Finsupp.single i' (1 : ℝ))) = 0 ∧
        M.geometricForm (Finsupp.single i' 1)
            (v - (x • Finsupp.single i (1 : ℝ) + y • Finsupp.single i' (1 : ℝ))) = 0 := by
    refine ⟨(M.geometricForm (Finsupp.single i 1) v +
        cos (π / M i i') * M.geometricForm (Finsupp.single i' 1) v) /
          (1 - cos (π / M i i') ^ 2),
      (M.geometricForm (Finsupp.single i' 1) v +
        cos (π / M i i') * M.geometricForm (Finsupp.single i 1) v) /
          (1 - cos (π / M i i') ^ 2), ?_, ?_⟩ <;>
    · simp only [map_sub, map_add, map_smul, smul_eq_mul, geometricForm_single_single,
        CoxeterMatrix.diagonal, Nat.cast_one, div_one, Real.cos_pi, M.symmetric i' i]
      field_simp
      ring
  -- the orthogonal part is fixed by every power, the planar part by the `M i i'`-th one
  rw [← sub_add_cancel v (x • Finsupp.single i (1 : ℝ) + y • Finsupp.single i' (1 : ℝ)),
    map_add, M.pow_geometricReflection_mul_apply_eq_self i i' hx hy, map_add, map_smul, map_smul,
    M.pow_geometricReflection_mul_apply_single_left i i' hs hm0,
    M.pow_geometricReflection_mul_apply_single_right i i' hs hm0]


end RankTwo

/-- It suffices to establish the defining relations, including the
vacuous relation for an infinite entry. -/
theorem isLiftable_geometricReflection : M.IsLiftable M.geometricReflection := by
  intro i j
  by_cases he : i = j
  · subst j
    rw [M.diagonal,pow_one,M.geometricReflection_mul_self]
  by_cases h0 : M i j = 0
  · rw [h0,pow_zero]
  have := M.off_diagonal i j he
  exact M.geometricReflection_mul_pow_eq_one i j (by omega)

end CoxeterMatrix

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- **The standard geometric representation of a Coxeter system**: the representation of `W` on
the free real vector space on the index set in which the `i`-th simple reflection acts as the
reflection `v ↦ v - 2 B(αᵢ, v) αᵢ` in the hyperplane orthogonal to the `i`-th simple root, for
the canonical bilinear form `B = CoxeterMatrix.geometricForm M`.

The Coxeter relations hold, but for three different reasons. At `i = i'` the entry is `1` and the
relation says that a reflection is an involution. For `i ≠ i'` with `M i i'` nonzero, hence at least
two (an off-diagonal entry is never `1`), the plane spanned by the two simple roots is Euclidean and
the two reflections compose to the rotation through `2 π / M i i'`, whose `M i i'`-th power is the
identity. For `i ≠ i'` with `M i i' = 0`, read as `∞`, that plane is instead degenerate and the
composite is a shear, of infinite order; there the relation to be checked is the vacuous
`(σᵢ σᵢ')^0 = 1`. -/
noncomputable def geometricRepresentation : Representation ℝ W (B →₀ ℝ) :=
  cs.lift ⟨M.geometricReflection, M.isLiftable_geometricReflection⟩

/-- **Each simple reflection of a Coxeter system acts by its geometric reflection**, the
reflection in the hyperplane orthogonal to the corresponding simple root. -/
@[simp]
theorem geometricRepresentation_simple (i : B) :
    cs.geometricRepresentation (cs.simple i) = M.geometricReflection i :=
  cs.lift_apply_simple M.isLiftable_geometricReflection i

/-- The image of `αᵢ` under `w * s i` is the negative of its image under `w`. -/
theorem geometricRepresentation_mul_simple_single (w : W) (i : B) :
    cs.geometricRepresentation (w * cs.simple i) (Finsupp.single i 1) =
      -cs.geometricRepresentation w (Finsupp.single i 1) := by
  rw [map_mul, Module.End.mul_apply, geometricRepresentation_simple,
    M.geometricReflection_apply_single_self, map_neg]

end CoxeterSystem
