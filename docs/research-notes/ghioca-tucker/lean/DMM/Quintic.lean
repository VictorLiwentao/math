import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Basic.Complex.Basic

/-! The integer polynomials of (6.2), with the perturbation in Theorem 7.1.
The coordinates below are affine-cone coordinates in X,Y,Z,W order.
The coefficient list is also reproduced in equations.txt. -/
namespace DMM
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000

structure Point (K : Type*) where
  x : K
  y : K
  z : K
  w : K

variable {K : Type*} [CommRing K]

def q (p : Point K) : K := p.x * p.w - p.y^2 - p.z^2

def fx (p : Point K) : K :=
  let ⟨X,Y,Z,W⟩ := p
  24*W^4*X + W^3*Y^2 + W^3*Z^2 + 20*W^2*X^3 - 20*W^2*X*Y^2 + 80*W^2*X*Y*Z + 20*W^2*X*Z^2 +
  W*X^4 + W*X*Z^3 + X^5 - 5*X^3*Y^2 + 16*X^3*Y*Z + 3*X^3*Z^2 - 6*X*Y^4 - 32*X*Y^3*Z +
  36*X*Y^2*Z^2 + 32*X*Y*Z^3 - 6*X*Z^4 - Y^2*Z^3 - Z^5

def fy (p : Point K) : K :=
  let ⟨X,Y,Z,W⟩ := p
  3*W^4*Y - 4*W^4*Z + 10*W^3*X*Y - 20*W^3*X*Z - 20*W^2*X^2*Y + 2*W^2*Y^3 + 12*W^2*Y^2*Z -
  6*W^2*Y*Z^2 - 4*W^2*Z^3 + W*X^4 + 10*W*X^3*Y + 20*W*X^3*Z - 24*W*X*Y^3 + 75*W*X*Y*Z^2 -
  W*X*Z^3 + 3*X^4*Y + 4*X^4*Z - X^3*Y^2 - X^3*Z^2 + 2*X^2*Y^3 - 12*X^2*Y^2*Z - 6*X^2*Y*Z^2
  + 4*X^2*Z^3 - 2*Y^5 + 9*Y^3*Z^2 + Y^2*Z^3 - 5*Y*Z^4 + Z^5

def fz (p : Point K) : K :=
  let ⟨X,Y,Z,W⟩ := p
  W^4*X + 4*W^4*Y + 3*W^4*Z - 20*W^3*X*Y - 10*W^3*X*Z - W^3*Y^2 - W^3*Z^2 - 20*W^2*X^2*Z -
  4*W^2*Y^3 + 6*W^2*Y^2*Z + 12*W^2*Y*Z^2 - 2*W^2*Z^3 + 20*W*X^3*Y - 10*W*X^3*Z + W*X*Y^3 +
  75*W*X*Y^2*Z - 24*W*X*Z^3 - 4*X^4*Y + 3*X^4*Z + 4*X^2*Y^3 + 6*X^2*Y^2*Z - 12*X^2*Y*Z^2 -
  2*X^2*Z^3 - Y^5 - 5*Y^4*Z - Y^3*Z^2 + 9*Y^2*Z^3 - 2*Z^5

def fw (p : Point K) : K :=
  let ⟨X,Y,Z,W⟩ := p
  W^5 + W^4*X + 20*W^3*X^2 - 5*W^3*Y^2 - 16*W^3*Y*Z + 3*W^3*Z^2 + 26*W*X^4 - 20*W*X^2*Y^2 -
  80*W*X^2*Y*Z + 20*W*X^2*Z^2 - W*X*Y^3 - 6*W*Y^4 + 32*W*Y^3*Z + 36*W*Y^2*Z^2 - 32*W*Y*Z^3
  - 6*W*Z^4 - X^3*Y^2 - X^3*Z^2 + Y^5 + Y^3*Z^2

def b0 (p : Point K) : K :=
  let ⟨X,Y,Z,W⟩ := p
  24*W^8 + 23*W^7*X - 8*W^7*Y - 6*W^7*Z + 500*W^6*X^2 + 40*W^6*X*Y + 20*W^6*X*Z - 14*W^6*Y^2
  + 96*W^6*Y*Z + 18*W^6*Z^2 + 21*W^5*X^3 + 40*W^5*X^2*Z + 120*W^5*X*Y^2 + 80*W^5*X*Y*Z +
  160*W^5*X*Z^2 + 8*W^5*Y^3 - 12*W^5*Y^2*Z - 24*W^5*Y*Z^2 + 5*W^5*Z^3 + 1026*W^4*X^4 -
  46*W^4*X^3*Y + 28*W^4*X^3*Z - 784*W^4*X^2*Y^2 - 2304*W^4*X^2*Y*Z + 784*W^4*X^2*Z^2 -
  26*W^4*X*Y^3 - 150*W^4*X*Y^2*Z + 49*W^4*X*Z^3 + 6*W^4*Y^4 - 62*W^4*Y^3*Z +
  40*W^4*Y^2*Z^2 + 62*W^4*Y*Z^3 + 6*W^4*Z^4 + 21*W^3*X^5 - 12*W^3*X^4*Y + 34*W^3*X^4*Z +
  1232*W^3*X^3*Y^2 + 1248*W^3*X^3*Z^2 - 8*W^3*X^2*Y^3 - 12*W^3*X^2*Y^2*Z +
  24*W^3*X^2*Y*Z^2 + 24*W^3*X^2*Z^3 - 254*W^3*X*Y^4 - 20*W^3*X*Y^3*Z + 36*W^3*X*Y^2*Z^2 +
  44*W^3*X*Y*Z^3 + 242*W^3*X*Z^4 + W^3*Y^5 + 10*W^3*Y^4*Z + W^3*Y^3*Z^2 - 23*W^3*Y^2*Z^3 -
  16*W^3*Y*Z^4 + 7*W^3*Z^5 + 540*W^2*X^6 + 40*W^2*X^5*Y - 824*W^2*X^4*Y^2 +
  2464*W^2*X^4*Y*Z + 824*W^2*X^4*Z^2 - 24*W^2*X^3*Y^3 - 24*W^2*X^3*Y^2*Z +
  12*W^2*X^3*Y*Z^2 + 8*W^2*X^3*Z^3 + 696*W^2*X^2*Y^4 + 40*W^2*X^2*Y^3*Z +
  992*W^2*X^2*Y^2*Z^2 - 40*W^2*X^2*Y*Z^3 + 696*W^2*X^2*Z^4 + 20*W^2*X*Y^5 - 80*W^2*X*Y^4*Z
  - 20*W^2*X*Y^3*Z^2 - 20*W^2*Y^5*Z - 16*W^2*Y^4*Z^2 + 56*W^2*Y^3*Z^3 + 16*W^2*Y^2*Z^4 -
  20*W^2*Y*Z^5 + 25*W*X^7 - 20*W*X^6*Y - 40*W*X^6*Z + 120*W*X^5*Y^2 - 80*W*X^5*Y*Z +
  160*W*X^5*Z^2 + 47*W*X^4*Y^3 - 150*W*X^4*Y*Z^2 + 28*W*X^4*Z^3 - 334*W*X^3*Y^4 +
  60*W*X^3*Y^3*Z + 36*W*X^3*Y^2*Z^2 - 4*W*X^3*Y*Z^3 + 322*W*X^3*Z^4 - 20*W*X^2*Y^2*Z^3 -
  80*W*X^2*Y*Z^4 + 20*W*X^2*Z^5 + 63*W*X*Y^6 - 150*W*X*Y^5*Z - 105*W*X*Y^4*Z^2 -
  W*X*Y^3*Z^3 - 105*W*X*Y^2*Z^4 + 150*W*X*Y*Z^5 + 63*W*X*Z^6 - 6*W*Y^4*Z^3 + 32*W*Y^3*Z^4
  + 36*W*Y^2*Z^5 - 32*W*Y*Z^6 - 6*W*Z^7 + 26*X^8 - 6*X^7*Y - 8*X^7*Z - 24*X^6*Y^2 -
  64*X^6*Y*Z + 24*X^6*Z^2 - 5*X^5*Y^3 + 24*X^5*Y^2*Z + 12*X^5*Y*Z^2 - 8*X^5*Z^3 +
  10*X^4*Y^4 - 14*X^4*Y^3*Z + 112*X^4*Y^2*Z^2 + 14*X^4*Y*Z^3 + 10*X^4*Z^4 + 9*X^3*Y^5 -
  16*X^3*Y^4*Z - 21*X^3*Y^3*Z^2 - 3*X^3*Y^2*Z^3 + 10*X^3*Y*Z^4 - 3*X^3*Z^5 - 16*X^2*Y^6 -
  4*X^2*Y^5*Z + 32*X^2*Y^4*Z^2 - 40*X^2*Y^3*Z^3 - 32*X^2*Y^2*Z^4 - 4*X^2*Y*Z^5 +
  16*X^2*Z^6 + 6*X*Y^7 + 32*X*Y^6*Z - 36*X*Y^5*Z^2 - 32*X*Y^4*Z^3 + 6*X*Y^3*Z^4 + 5*Y^8 +
  10*Y^7*Z - 14*Y^6*Z^2 - 21*Y^5*Z^3 + 26*Y^4*Z^4 + 23*Y^3*Z^5 - 14*Y^2*Z^6 - 10*Y*Z^7 +
  5*Z^8

def F (t : K) (p : Point K) : Point K :=
  ⟨fx p, fy p, fz p, fw p + t * q p * p.x^3⟩

def B (t : K) (p : Point K) := b0 p + t * p.x^3 * fx p

def onCurve (t : K) (p : Point K) := B t p = 0 ∧ fz p = 0
def onDiagonal (p : Point K) := q p = 0 ∧ p.z = 0

theorem normal_zero (p : Point K) :
    fx p * fw p - fy p ^ 2 - fz p ^ 2 = q p * b0 p := by
  cases p
  simp only [fx, fy, fz, fw, q, b0]
  ring

theorem normal (t : K) (p : Point K) : q (F t p) = q p * B t p := by
  change fx p * (fw p + t * q p * p.x ^ 3) - fy p ^ 2 - fz p ^ 2 = _
  unfold B
  linear_combination normal_zero p

theorem on_quadric (s t : K) {p : Point K} (h : q p = 0) : F s p = F t p := by
  simp only [F, h, mul_zero, zero_mul]

theorem into_diagonal (t : K) {p : Point K} (h : onCurve t p) :
    onDiagonal (F t p) := by
  exact ⟨by rw [normal, h.1, mul_zero], h.2⟩

def pole (K : Type*) [CommRing K] : Point K := ⟨1,0,0,0⟩

theorem fixed (t : K) : F t (pole K) = pole K := by
  simp [pole, F, fx, fy, fz, fw, q]

theorem multiplier (t : K) : B t (pole K) = 26 + t := by
  simp [B, pole, b0, fx]

theorem varying (K : Type*) [CommRing K] :
    Function.Injective (fun t : K => B t (pole K)) := by
  intro s t eq
  simpa only [multiplier, add_right_inj] using eq

end DMM
