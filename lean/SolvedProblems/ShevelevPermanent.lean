module

public import SolvedProblems.ShevelevPermanentMarks
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.Abel

@[expose] public section
namespace Shevelev.Permanent
open Finset Matrix Polynomial
noncomputable section

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

def translated (M : Matrix ι ι R) (t : R) : Matrix ι ι R := fun i j => M i j+t

private theorem marked_sum (M : Matrix ι ι R) (t : R) (s : Finset ι) (h : s.Nonempty) :
    ∑ r : ι, marked M t s r = ∑ p : Equiv.Perm ι, t^(s.card-1)*remaining M p s := by
  classical
  simp only [marked,dite_eq_left h]
  rw [Finset.sum_comm]
  simp

private theorem expansion (M : Matrix ι ι R) (t : R) :
    (translated M t).permanent = M.permanent + t * ∑ r, markedTotal M t r := by
  classical
  have cols (p : Equiv.Perm ι) : (∏ j, translated M t (p j) j) =
      ∑ s : Finset ι, t^s.card * remaining M p s := by
    simpa [translated,remaining,add_comm] using
      (Fintype.prod_add (fun _ : ι => t) (fun j => M (p j) j))
  have level (s : Finset ι) : (∑ p : Equiv.Perm ι, t^s.card * remaining M p s) =
      (if s=∅ then M.permanent else 0) + t*∑ r, marked M t s r := by
    by_cases h : s.Nonempty
    · rw [marked_sum M t s h,ite_eq_right h.ne_empty,zero_add,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [←mul_assoc,←pow_succ',Nat.sub_add_cancel (card_pos.mpr h)]
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp h
      simp [marked,remaining,Matrix.permanent]
  calc
    (translated M t).permanent = ∑ p : Equiv.Perm ι, ∑ s : Finset ι, t^s.card * remaining M p s :=
      Finset.sum_congr rfl fun p _ => cols p
    _ = ∑ s : Finset ι, ((if s=∅ then M.permanent else 0) + t*∑ r, marked M t s r) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ => level s
    _ = _ := by
      rw [sum_add_distrib,←mul_sum]
      simp only [sum_ite_eq',mem_univ,ite_true,markedTotal]
      rw [Finset.sum_comm (f := fun s r => marked M t s r)]

/-- Common translation of every entry changes a row-transitive permanent
by a multiple of (number of rows) times the translation, over any commutative ring. -/
theorem translated_permanent_dvd (M : Matrix ι ι R) (h : RowTransitive M) (t : R) :
    (Fintype.card ι : R) * t ∣ (translated M t).permanent - M.permanent := by
  classical
  rw [expansion,add_sub_cancel_left]
  cases isEmpty_or_nonempty ι with
  | inl e => simp
  | inr ne =>
    let x : ι := ne.some
    refine ⟨markedTotal M t x,?_⟩
    rw [Finset.sum_congr rfl (fun r (_ : r∈(univ : Finset ι)) => marked_constant h t r x),
      Finset.sum_const,card_univ,nsmul_eq_mul]
    ring

/-- In ℤ[X], n X divides the whole difference of permanents, so each
positive-degree coefficient is divisible by n. -/
theorem polynomial_translation (M : Matrix ι ι ℤ) (h : RowTransitive M) :
    (Fintype.card ι : ℤ[X])*X ∣
    (translated (M.map (C : ℤ →+* ℤ[X])) X).permanent - C M.permanent := by
  have inv : RowTransitive (M.map (C : ℤ →+* ℤ[X])) := by
    intro a b
    obtain ⟨ρ,κ,e,p⟩ := h a b
    exact ⟨ρ,κ,e,fun i j => congrArg C (p i j)⟩
  have original : (M.map (C : ℤ →+* ℤ[X])).permanent = C M.permanent := by
    simp [Matrix.permanent]
  rw [←original]
  exact translated_permanent_dvd _ inv _

/-- Simultaneous translations preserve every integer circulant. -/
theorem circulant_transitive (n : ℕ) [NeZero n] (v : Fin n → ℤ) :
    RowTransitive (Matrix.circulant v) := by
  intro a b
  let τ := Equiv.addRight (b-a)
  refine ⟨τ,τ,?_,fun i j => ?_⟩
  · change a+(b-a)=b
    abel
  · change v ((i+(b-a))-(j+(b-a)))=v (i-j)
    congr 1
    abel

/-- Shevelev's signed integer congruence holds at every positive order and
every integer shift, including composite orders and negative entry values. -/
theorem circulant_congruence (n : ℕ) [NeZero n] (v : Fin n → ℤ) (m : ℤ) :
    (Matrix.circulant v).permanent ≡ (-1:ℤ)^n *
      Matrix.permanent (fun i j => m - Matrix.circulant v i j) [ZMOD n] := by
  let M := Matrix.circulant v
  have h := translated_permanent_dvd M (circulant_transitive n v) (-m)
  have factor : ((fun i j => m-M i j) : Matrix (Fin n) (Fin n) ℤ) = (-1:ℤ) • translated M (-m) := by
    ext i j
    simp [translated,sub_eq_add_neg]
  rw [factor,Matrix.permanent_smul,Fintype.card_fin]
  have sign : (-1:ℤ)^n * (-1)^n = 1 := by rw [←mul_pow]; simp
  rw [←mul_assoc,sign,one_mul,Int.modEq_iff_dvd]
  exact dvd_trans (dvd_mul_right _ _) (by simpa using h)

end
end Shevelev.Permanent
