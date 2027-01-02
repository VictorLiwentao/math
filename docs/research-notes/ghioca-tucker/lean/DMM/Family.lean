import DMM.Quintic
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Identities on the affine cone for the entire parameter family. -/
namespace DMM
variable {K : Type*} [CommRing K]
open Function

/-- The product formula appearing before the divisor comparison. -/
theorem normal_iterate (t : K) (p : Point K) (n : ℕ) :
    q ((F t)^[n] p) = q p * ∏ i ∈ Finset.range n, B t ((F t)^[i] p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', normal, ih, Finset.prod_range_succ, mul_assoc]

theorem stays (t : K) {p : Point K} (hp : q p = 0) (n : ℕ) :
    q ((F t)^[n] p) = 0 := by rw [normal_iterate,hp,zero_mul]

theorem same_iterate (t : K) {p : Point K} (hp : q p = 0) (n : ℕ) :
    (F t)^[n] p = (F 0)^[n] p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply',ih,on_quadric t 0 (stays 0 hp n)]

def diagonalMap (K : Type*) [CommRing K] (n : ℕ) (p : {x : Point K // onDiagonal x}) :=
  (F (0:K))^[n] p.val

def firstImage (t : K) (p : Point K) (h : onCurve t p) :
    {x : Point K // onDiagonal x} := ⟨F t p, into_diagonal t h⟩

/-- Every positive iterate on the total family factors through *one fixed*
diagonal, with parameter-independent second factor. -/
theorem factor_family (n : ℕ) (t : K) (p : Point K) (h : onCurve t p) :
    (F t)^[n+1] p = diagonalMap K n (firstImage t p h) := by
  rw [iterate_succ_apply]
  exact same_iterate t (into_diagonal t h).1 n

theorem surface_to_quadric (t : K) {p : Point K} (h : B t p = 0) :
    ∀ n : ℕ, q ((F t)^[n+1] p) = 0 := by
  intro n
  rw [iterate_succ_apply]
  exact stays t (by rw [normal,h,mul_zero]) n

/-- Finitely many possible multipliers cannot accommodate infinitely many
parameters. The surrounding geometric argument uses the conjugacy invariance
of the finite fixed-point spectrum. -/
theorem spectrum_escape {S : Set K} (h : S.Infinite) {E : Set K} (he : E.Finite) :
    ∃ t ∈ S, B t (pole K) ∉ E := by
  by_contra! hn
  exact h (Set.Finite.of_injOn (f := fun t => B t (pole K)) hn (varying K).injOn he)

/-- The perturbed normal derivative in the affine chart. This form works over
dual numbers, for any normal displacement w and infinitesimal e. -/
theorem normal_first_order (t e w : K) (he : e^2 = 0) :
    fw (⟨1,0,0,e*w⟩ : Point K) + t * (e*w) = (26+t) * (e*w) := by
  have hew : (e*w)^2 = 0 := by rw [mul_pow,he,zero_mul]
  have hpow (k : ℕ) : (e*w)^(2+k) = 0 := by rw [pow_add,hew,zero_mul]
  simp only [fw, hpow 3, hpow 2, hpow 1]
  ring

end DMM
