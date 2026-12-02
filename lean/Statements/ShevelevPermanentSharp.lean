module

public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Data.Finset.Image
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.Abel
public import Mathlib.GroupTheory.Perm.Support
public import Mathlib.Algebra.Polynomial.Coeff

@[expose] public section

section
namespace Shevelev.Permanent
open Finset Matrix
noncomputable section

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Rows can be carried to each other by paired row and column permutations
which preserve each matrix entry. -/
def RowTransitive (M : Matrix ι ι R) : Prop :=
  ∀ x y : ι, ∃ ρ κ : Equiv.Perm ι, ρ x=y ∧ ∀ a b, M (ρ a) (κ b)=M a b

def remaining (M : Matrix ι ι R) (p : Equiv.Perm ι) (s : Finset ι) : R :=
  ∏ j ∈ sᶜ, M (p j) j

/-- One translated column in a nonempty chosen set is distinguished. Its row
is recorded. The exponent drops by one to factor out the common t. -/
def marked (M : Matrix ι ι R) (t : R) (s : Finset ι) (r : ι) : R :=
  if h : s.Nonempty then ∑ p : Equiv.Perm ι,
    if p h.choose=r then t^(s.card-1) * remaining M p s else 0 else 0

def markedTotal (M : Matrix ι ι R) (t : R) (r : ι) : R :=
  ∑ s : Finset ι, marked M t s r

/-- A relabelling carries all unused columns to unused columns. A swap
within that set sends its old distinguished column to its new distinguished
column while keeping every original matrix factor fixed. -/
theorem marked_map (M : Matrix ι ι R) (t : R) (s : Finset ι) (r : ι)
    (ρ κ : Equiv.Perm ι) (inv : ∀ a b, M (ρ a) (κ b)=M a b) :
    marked M t (s.map κ.toEmbedding) (ρ r) = marked M t s r := by
  classical
  by_cases h : s.Nonempty
  · let u := s.map κ.toEmbedding
    let j := h.choose
    have jmem : j∈s := h.choose_spec
    have hu : u.Nonempty := h.map
    let k := hu.choose
    have kmem : k∈u := hu.choose_spec
    let δ := κ.trans (Equiv.swap (κ j) k)
    have distinguished : δ j=k := Equiv.swap_apply_left ..
    have fixed (x) (hx : x∉s) : δ x = κ x := by
      apply Equiv.swap_apply_of_ne_of_ne
      · exact κ.injective.ne (fun e => hx (e ▸ jmem))
      · intro eq
        apply hx
        have mem : κ x∈u := eq ▸ kmem
        simpa [u] using mem
    have complements : uᶜ=sᶜ.map κ.toEmbedding := by
      ext x
      obtain ⟨y,rfl⟩ := κ.surjective x
      simp [u]
    let change := δ.equivCongr ρ
    have w (p : Equiv.Perm ι) : remaining M (change p) u = remaining M p s := by
      rw [remaining,remaining,complements,Finset.prod_map]
      apply Finset.prod_congr rfl
      intro x hx
      have eq : δ.symm (κ x)=x := δ.symm_apply_eq.mpr (fixed x (Finset.mem_compl.mp hx)).symm
      change M (ρ (p (δ.symm (κ x)))) (κ x) = _
      rw [eq,inv]
    change marked M t u (ρ r) = _
    simp only [marked,dite_eq_left hu,dite_eq_left h]
    rw [←Equiv.sum_comp change]
    apply Finset.sum_congr rfl
    intro p _
    have eq : change p k = ρ (p j) := by
      change ρ (p (δ.symm k))=_
      rw [← distinguished,δ.symm_apply_apply]
    change (if change p k=ρ r then _ else _) = (if p j=r then _ else _)
    rw [eq]
    simp only [ρ.injective.eq_iff,w,show u.card=s.card from card_map _]
  · have zero : s=∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp [zero,marked]

theorem marked_constant {M : Matrix ι ι R} (h : RowTransitive M) (t : R) (x y : ι) :
    markedTotal M t x = markedTotal M t y := by
  obtain ⟨ρ,κ,e,inv⟩ := h x y
  rw [←e]
  unfold markedTotal
  rw [←Equiv.sum_comp (Equiv.finsetCongr κ) (fun s => marked M t s (ρ x))]
  exact Finset.sum_congr rfl fun s _ => (marked_map M t s x ρ κ inv).symm

end
end Shevelev.Permanent
end

section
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
end

section
namespace Shevelev.Permanent
open Finset Matrix Polynomial
noncomputable section

/-- At the identity matrix the linear coefficient is exactly n, so the
polynomial divisibility modulus is sharp for every positive order. -/
theorem identity_linear_coefficient (n : ℕ) :
    ((translated (1 : Matrix (Fin n) (Fin n) ℤ[X]) X).permanent).coeff 1 = n := by
  classical
  let M := translated (1 : Matrix (Fin n) (Fin n) ℤ[X]) X
  change M.permanent.coeff 1 = n
  rw [Matrix.permanent,Polynomial.finsetSum_coeff,Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · have eq : (∏ i : Fin n, M ((1 : Equiv.Perm (Fin n)) i) i) = (1+X)^n := by simp [M,translated]
    rw [eq,coeff_one_add_X_pow,Nat.choose_one_right]
  · intro σ _ hn
    have hsize := Equiv.Perm.two_le_card_support_of_ne_one hn
    have factor := Finset.prod_mul_prod_compl σ.support (fun j => M (σ j) j)
    have off : (∏ j ∈ σ.support, M (σ j) j) = (X:ℤ[X])^σ.support.card := by
      calc
        _ = ∏ j ∈ σ.support, (X : ℤ[X]) := by
          apply Finset.prod_congr rfl
          intro j hj
          simp [M,translated,Equiv.Perm.mem_support.mp hj]
        _ = _ := by simp
    rw [←factor,off,coeff_X_pow_mul',ite_eq_right (by omega)]
  · simp

end
end Shevelev.Permanent
end
