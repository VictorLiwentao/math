module
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public section
noncomputable section
namespace JackLaxAugmented
open MvPolynomial
variable {R : Type*} [CommRing R] {σ : Type*} [DecidableEq σ]
abbrev PowerVariables := MvPolynomial ℕ ℤ
def powers (x : σ → R) (s : Finset σ) (j : ℕ) : R := ∑ i ∈ s, x i^j
/-- Assign each labelled part to a distinct variable. -/
def distinctSum (x : σ → R) : List ℕ → Finset σ → R
  | [], _ => 1
  | a::p, s => ∑ i ∈ s, x i^a * distinctSum x p (s.erase i)
def shift (f : PowerVariables) : Polynomial PowerVariables :=
  aeval (fun j : ℕ => Polynomial.C (X j : PowerVariables) - Polynomial.X^j) f
def insertPart (a : ℕ) (f : PowerVariables) : PowerVariables :=
  ∑ d ∈ (shift f).support, (shift f).coeff d * X (a+d)
def expansion : List ℕ → PowerVariables
  | [] => 1
  | a::p => insertPart a (expansion p)
private lemma shift_eval (P : ℕ→R) (u : R) (f : PowerVariables) :
    Polynomial.eval₂ (aeval P).toRingHom u (shift f) = aeval (fun j => P j-u^j) f := by
  induction f using MvPolynomial.induction_on with
  | C n =>
    simp [shift]
    exact map_intCast (Polynomial.eval₂RingHom (aeval P).toRingHom u) n
  | add p q hp hq => simpa only [shift,map_add,Polynomial.eval₂_add] using congrArg₂ (·+·) hp hq
  | mul_X p j hp =>
    unfold shift at hp ⊢
    simp [Polynomial.eval₂_mul]
    exact congrArg (fun z : R => z*(P j-u^j)) hp
private lemma erase_power (x : σ → R) (s : Finset σ) {i : σ} (hi : i∈s) (j : ℕ) :
    powers x (s.erase i) j = powers x s j - (x i)^j := by
  apply eq_sub_of_add_eq
  exact Finset.sum_erase_add _ _ hi
theorem expansion_evaluates (p : List ℕ) (x : σ → R) (s : Finset σ) :
    aeval (powers x s) (expansion p) = distinctSum x p s := by
  induction p generalizing s with
  | nil => simp [expansion,distinctSum]
  | cons a p ih =>
    let f := expansion p
    let P := powers x s
    have term (i : σ) (hi : i∈s) :
        distinctSum x p (s.erase i) =
          ∑ d ∈ (shift f).support, aeval P ((shift f).coeff d) * (x i)^d := by
      rw [←ih]
      have he : powers x (s.erase i) = fun j => P j-(x i)^j := funext (erase_power x s hi)
      rw [he,←shift_eval]
      exact Polynomial.eval₂_eq_sum ..
    simp only [expansion,distinctSum,insertPart,map_sum,map_mul,aeval_X]
    change (∑ d ∈ (shift f).support, aeval P ((shift f).coeff d) * powers x s (a+d)) = _
    calc
      _ = ∑ d ∈ (shift f).support, ∑ i ∈ s,
          x i^a * (aeval P ((shift f).coeff d) * x i^d) := by
        apply Finset.sum_congr rfl
        intro d _
        rw [powers,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [pow_add]
        ring
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i hi
        rw [term i hi,Finset.mul_sum]
end JackLaxAugmented

