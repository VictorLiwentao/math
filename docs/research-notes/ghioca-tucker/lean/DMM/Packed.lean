import DMM.Modular
import DMM.Packing

/-! Transport signed three-variable identities from exact radix
encodings to the residue field using the coefficient recovery lemma. -/
namespace DMM.Packing
open Polynomial DMM.Bezout
set_option synthInstance.maxSize 10000
section
variable {R : Type*} {S : Type*} [Semiring R] [Semiring S]

def row {A : Type} (f : A → R) (x : R) : Row A → R
  | .nil => 0
  | .cons a r => f a + x * row f x r

def grid (x y z : R) (r : Grid) := row (row (row Nat.cast z) y) x r

def terms (x y z : R) : List Term → R
  | [] => 0
  | t::l => t.c * x^t.i * y^t.j * z^t.k + terms x y z l

def side (x y z : R) (p : Pair) :=
  terms x y z p.pos * grid x y z p.up + terms x y z p.neg * grid x y z p.down

def other (x y z : R) (p : Pair) :=
  terms x y z p.neg * grid x y z p.up + terms x y z p.pos * grid x y z p.down

def sum (x y z : R) : List Pair → R
  | [] => 0
  | p :: l => side x y z p + sum x y z l

def sum' (x y z : R) : List Pair → R
  | [] => 1
  | p :: l => other x y z p + sum' x y z l

lemma map_row {A : Type} (f : A → R) (g : A → S) (φ : R →+* S)
    (e : ∀ a, φ (f a) = g a) (x : R) (r : Row A) :
    φ (row f x r) = row g (φ x) r := by
  induction r with
  | nil => rw [row,row,map_zero]
  | cons a r ih => rw [row,row,map_add,map_mul,e,ih]

lemma map_grid (φ : R →+* S) (x y z : R) (r : Grid) :
    φ (grid x y z r) = grid (φ x) (φ y) (φ z) r :=
  map_row _ _ φ (map_row _ _ φ (map_row _ _ φ (map_natCast φ) _) _) _ r

lemma map_terms (φ : R →+* S) (x y z : R) (l : List Term) :
    φ (terms x y z l) = terms (φ x) (φ y) (φ z) l := by
  induction l with
  | nil => rw [terms,terms,map_zero]
  | cons t l ih => simp only [terms,map_add,map_mul,map_pow,map_natCast,ih]

lemma map_sums (φ : R →+* S) (x y z : R) (l : List Pair) :
    φ (sum x y z l) = sum (φ x) (φ y) (φ z) l ∧
    φ (sum' x y z l) = sum' (φ x) (φ y) (φ z) l := by
  induction l with
  | nil => simp [sum,sum']
  | cons p l ih =>
    simp only [sum,sum',side,other,map_add,map_mul,map_terms,map_grid,ih.1,ih.2,and_self]

end
noncomputable section
variable {R : Type*} [CommSemiring R]
def subst (x y z : R) : Poly →+* R :=
  eval₂RingHom (eval₂RingHom (eval₂RingHom (Nat.castRingHom R) z) y) x

def X₁ : Poly := X
def X₂ : Poly := C X
def X₃ : Poly := C (C X)

lemma specialize (x y z : R) (l : List Pair) :
    subst x y z (sum X₁ X₂ X₃ l) = sum x y z l ∧
    subst x y z (sum' X₁ X₂ X₃ l) = sum' x y z l := by
  have h := map_sums (subst x y z) X₁ X₂ X₃ l
  simpa only [subst,X₁,X₂,X₃,coe_eval₂RingHom,eval₂_X,eval₂_C] using h

lemma eval_read (x y z : ℕ) (l : List Pair) :
    read x y z (sum X₁ X₂ X₃ l) = sum x y z l ∧
    read x y z (sum' X₁ X₂ X₃ l) = sum' x y z l := by
  have h := map_sums (read x y z) X₁ X₂ X₃ l
  simpa only [read,place,X₁,X₂,X₃,coe_eval₂RingHom,eval₂_X,eval₂_C] using h

def Packed (a b c : ℕ) (l : List Pair) :=
  sum 1 b c l < a ∧ sum 1 1 c l < b ∧ sum 1 1 1 l < c ∧
  sum' 1 b c l < a ∧ sum' 1 1 c l < b ∧ sum' 1 1 1 l < c ∧
  sum a b c l = sum' a b c l

theorem unpack {a b c : ℕ} {l : List Pair} (h : Packed a b c l) (x y z : R) :
    sum x y z l = sum' x y z l := by
  obtain ⟨u,v,w,s,t,r,e⟩ := h
  have hv : Fits a b c (sum X₁ X₂ X₃ l) := by
    unfold Fits
    rw [(eval_read 1 b c l).1,(eval_read 1 1 c l).1,(eval_read 1 1 1 l).1]
    exact ⟨u,v,w⟩
  have hw : Fits a b c (sum' X₁ X₂ X₃ l) := by
    unfold Fits
    rw [(eval_read 1 b c l).2,(eval_read 1 1 c l).2,(eval_read 1 1 1 l).2]
    exact ⟨s,t,r⟩
  have eq := injective_at hv hw (((eval_read a b c l).1.trans e).trans
    (eval_read a b c l).2.symm)
  rw [← (specialize x y z l).1,eq,(specialize x y z l).2]
end

variable {K : Type*} [Field K] (x y z : K)

lemma term_form (l : List Term) : terms x y z l = form x y z l := by
  induction l with
  | nil => rfl
  | cons t l ih => rw [form,terms,ih]

lemma zero_pair (p : Pair) (hp : atPoint x y z p = 0) :
    side x y z p = other x y z p := by
  unfold side other
  rw [term_form,term_form,sub_eq_zero.mp hp]

lemma sums_differ (l : List Pair) (zero : ∀ a ∈ l, atPoint x y z a = 0) :
    sum' x y z l = sum x y z l + 1 := by
  induction l with
  | nil => simp [sum,sum']
  | cons a t ih =>
    rw [sum',sum,zero_pair x y z a (zero a (by simp)),add_assoc,ih
      (fun b hb => zero b (by simp [hb]))]

theorem packed_impossible {a b c : ℕ} {l : List Pair}
    (cert : Packed a b c l) (zero : ∀ p ∈ l, atPoint x y z p = 0) : False := by
  have e := unpack cert x y z
  rw [sums_differ _ _ _ _ zero] at e
  exact zero_ne_one (add_left_cancel ((add_zero _).trans e))
end DMM.Packing
