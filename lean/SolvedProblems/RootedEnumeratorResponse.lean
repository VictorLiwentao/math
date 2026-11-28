module

public import SolvedProblems.RootedEnumeratorDifference

@[expose] public section

namespace RootedEnumerator

open Polynomial

/-- The ordered alphabet of consecutive powers beginning at position `start`. -/
noncomputable def block (ζ : ℂ) (start : ℕ) : ℕ → List ℂ
  | 0 => []
  | m+1 => ζ^start :: block ζ (start+1) m

namespace Tree

noncomputable def leading (ζ : ℂ) (x : Tree) : ℂ :=
  x.rec (motive := fun _ => ℂ) (fun k s t child =>
    (∏ j, child j * (ζ^(s j).toNat)^(t j).size) / (1-ζ^(node k s t).size))

noncomputable def numerator (ζ : ℂ) (x : Tree) : ℂ :=
  x.casesOn (fun _ s t => ∏ j, (t j).leading ζ * (ζ^(s j).toNat)^(t j).size)

theorem leading_eq (t : Tree) (ζ : ℂ) : t.leading ζ = t.numerator ζ / (1-ζ^t.size) := by cases t; rfl

theorem leading_ne {ζ : ℂ} {n : ℕ} (hz : IsPrimitiveRoot ζ n) (t : Tree)
    (ht : t.size < n) : t.leading ζ ≠ 0 := by
  induction t with
  | node k s t ih =>
    have hn := (size_pos (node k s t)).trans ht
    apply div_ne_zero
    · apply Finset.prod_ne_zero_iff.mpr
      intro j _
      exact mul_ne_zero (ih j ((child_lt k s t j).trans ht)) (pow_ne_zero _ (pow_ne_zero _ (hz.ne_zero hn.ne')))
    · exact sub_ne_zero.mpr (hz.pow_ne_one_of_pos_of_lt (size_pos _).ne' ht).symm

theorem numerator_ne {ζ : ℂ} {n : ℕ} (hz : IsPrimitiveRoot ζ n) (t : Tree)
    (ht : t.size ≤ n) : t.numerator ζ ≠ 0 := by
  cases t with
  | node k s t =>
    have hn := (size_pos (node k s t)).trans_le ht
    exact Finset.prod_ne_zero_iff.mpr fun j _ =>
      mul_ne_zero (leading_ne hz _ ((child_lt k s t j).trans_le ht)) (pow_ne_zero _ (pow_ne_zero _ (hz.ne_zero hn.ne')))

end Tree

/-- The root weight and the child polynomials, shifted by one geometric step
on the strict edges, give the contribution of a fixed root position. -/
noncomputable def rootPoly {k : ℕ} (ζ : ℂ) (s : Fin k → Bool) (p : Fin k → ℂ[X]) : ℂ[X] :=
  X * ∏ j, (p j).comp (C (ζ^(s j).toNat) * X)

theorem rootPoly_eval {k : ℕ} (ζ : ℂ) (s : Fin k → Bool) (p : Fin k → ℂ[X]) (u : ℂ) :
    (rootPoly ζ s p).eval u = u * ∏ j, (p j).eval (ζ^(s j).toNat * u) := by
  simp [rootPoly,eval_prod,eval_comp]

theorem rootPoly_zero {k : ℕ} (ζ : ℂ) (s : Fin k → Bool) (p : Fin k → ℂ[X]) :
    (rootPoly ζ s p).coeff 0 = 0 := by simp [rootPoly]

theorem rootPoly_top {k : ℕ} (ζ : ℂ) (hz : ζ ≠ 0) (s : Fin k → Bool) (t : Fin k → Tree)
    (p : Fin k → ℂ[X]) (hd : ∀ j, (p j).natDegree = (t j).size)
    (hl : ∀ j, (p j).leadingCoeff = (t j).leading ζ) :
    (rootPoly ζ s p).natDegree = (Tree.node k s t).size ∧
      (rootPoly ζ s p).leadingCoeff = (Tree.node k s t).numerator ζ := by
  let B (j : Fin k) := (p j).comp (C (ζ^(s j).toNat) * X)
  have deg (j) : (B j).natDegree = (t j).size := by
    change ((p j).comp _).natDegree = _
    rw [natDegree_comp,natDegree_C_mul_X _ (pow_ne_zero _ hz),mul_one,hd]
  have nz (j) : B j ≠ 0 := ne_zero_of_natDegree_gt ((deg j).symm ▸ (t j).size_pos)
  have top (j) : (B j).leadingCoeff = (t j).leading ζ * (ζ^(s j).toNat)^(t j).size := by
    have hdeg := natDegree_C_mul_X _ (pow_ne_zero (s j).toNat hz)
    change ((p j).comp _).leadingCoeff = _
    rw [leadingCoeff_comp (hdeg.trans_ne one_ne_zero),leadingCoeff_C_mul_X,hl,hd]
  change ((X * ∏ j, B j).natDegree = _) ∧ ((X * ∏ j, B j).leadingCoeff = _)
  constructor
  · rw [natDegree_mul X_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => nz j),natDegree_X,natDegree_prod Finset.univ B (fun j _ => nz j)]
    simp [deg,Tree.size,add_comm]
  · simp [leadingCoeff_mul,leadingCoeff_prod,top,Tree.numerator]

end RootedEnumerator
