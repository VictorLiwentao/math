import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Tactic.Ring

/-! Rigorous Kronecker substitution over natural coefficients. The bounds
are on sums of nonnegative coefficients at each stage. There is no
probabilistic polynomial identity testing. -/
namespace DMM.Packing
open Polynomial
noncomputable section

variable {R : Type*} [CommSemiring R]
def place (f : R →+* ℕ) (b : ℕ) := eval₂RingHom f b

lemma split (f : R →+* ℕ) (b : ℕ) (p : R[X]) :
    place f b p = b * place f b p.divX + f (p.coeff 0) := by
  conv_lhs => rw [← X_mul_divX_add p]
  rw [map_add,map_mul]
  unfold place
  simp only [coe_eval₂RingHom,eval₂_X,eval₂_C]

lemma strip (f : R →+* ℕ) (p : R[X]) : place f 1 p.divX ≤ place f 1 p := by
  rw [split f 1 p,one_mul]
  omega

lemma bounded (f : R →+* ℕ) (p : R[X]) (i : ℕ) : f (p.coeff i) ≤ place f 1 p := by
  induction i generalizing p with
  | zero =>
    rw [split f 1 p]
    omega
  | succ i ih =>
    rw [← coeff_divX]
    exact (ih _).trans (strip f p)

theorem recover (f : R →+* ℕ) {p q : R[X]} {b : ℕ}
    (hp : place f 1 p < b) (hq : place f 1 q < b) (e : place f b p = place f b q)
    (i : ℕ) : f (p.coeff i) = f (q.coeff i) := by
  induction i generalizing p q with
  | _ =>
    have hb : 0 < b := Nat.zero_lt_of_lt hp
    have hp' := lt_of_le_of_lt (bounded f p 0) hp
    have hq' := lt_of_le_of_lt (bounded f q 0) hq
    rw [split f b p,split f b q] at e
    have e₀ := congrArg (· % b) e
    simp only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hp',Nat.mod_eq_of_lt hq'] at e₀
    first
    | exact e₀
    | rename_i j ih
      rw [← coeff_divX,← coeff_divX]
      apply ih ((strip f p).trans_lt hp) ((strip f q).trans_lt hq)
      rw [e₀] at e
      exact Nat.eq_of_mul_eq_mul_left hb (Nat.add_right_cancel e)

abbrev Poly := Polynomial (Polynomial (Polynomial ℕ))
def read (x y z : ℕ) := place (place (place (RingHom.id ℕ) z) y) x

def Fits (x y z : ℕ) (p : Poly) :=
  read 1 y z p < x ∧ read 1 1 z p < y ∧ read 1 1 1 p < z

theorem injective_at {p q : Poly} {x y z : ℕ} (hp : Fits x y z p) (hq : Fits x y z q)
    (e : read x y z p = read x y z q) : p = q := by
  ext i j k
  have e₁ := recover _ hp.1 hq.1 e i
  have e₂ := recover _ ((bounded _ p i).trans_lt hp.2.1) ((bounded _ q i).trans_lt hq.2.1) e₁ j
  exact recover _ ((bounded _ _ j).trans_lt ((bounded _ p i).trans_lt hp.2.2))
    ((bounded _ _ j).trans_lt ((bounded _ q i).trans_lt hq.2.2)) e₂ k
end
end DMM.Packing
