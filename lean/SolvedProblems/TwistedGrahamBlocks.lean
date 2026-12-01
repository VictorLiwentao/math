module

public import SolvedProblems.TwistedGrahamThree
public import Mathlib.Algebra.GroupWithZero.Units.Basic

@[expose] public section
namespace TwistedGraham
namespace Uniform
variable (p : ℕ) [Fact p.Prime] (t : ℕ)

/-- A block which can be added any number of times. -/
def Block (w : ℕ) : Prop :=
  ∃ s : List ℕ, (∀ k ∈ s, 0 < k) ∧ weight t s = w ∧ mass p s = 0

theorem block_add {A B} (a : Block p t A) (b : Block p t B) : Block p t (A+B) := by
  obtain ⟨s,hs,h,j⟩ := a
  obtain ⟨r,hr,h',j'⟩ := b
  refine ⟨s++r,fun k hk => (List.mem_append.mp hk).elim (hs k) (hr k), ?_, ?_⟩
  · simpa only [weight,List.map_append,List.sum_append] using congrArg₂ (·+·) h h'
  · simpa only [mass,List.map_append,List.sum_append,add_zero] using congrArg₂ (·+·) j j'

theorem block_mul {w : ℕ} (b : Block p t w) (r : ℕ) : Block p t (r*w) := by
  induction r with
  | zero => exact ⟨[],by simp, by simp [weight], rfl⟩
  | succ r ih => simpa [Nat.succ_mul] using block_add p t ih b

theorem use_block {w : ℕ} (b : Block p t w) : Represents p t (1+w) := by
  obtain ⟨s,h,j,e⟩ := b
  refine ⟨1::s,by simpa using h,?_,?_⟩
  · simpa [weight,polygon] using j
  · simpa [mass] using e

theorem zero_index (k : ℕ) (hk : 0 < k) (d : p ∣ k) : Block p t (polygon t k) := by
  have hz := (ZMod.natCast_eq_zero_iff k p).2 d
  have l := (legendreSym.eq_zero_iff p k).2 (by simpa using hz)
  exact ⟨[k],by simpa using hk,by simp [weight],by simp [mass,l]⟩

def A (t x : ℕ) := x * polygon t x

theorem pair (x y : ℕ) (hx : 0 < x) (hy : 0 < y)
    (sx : legendreSym p x = 1) (sy : legendreSym p y = -1) : Block p t (A t x+A t y) := by
  let X := List.replicate x x
  let Y := List.replicate y y
  refine ⟨X++Y, ?_, ?_, ?_⟩
  · intro k hk
    rcases List.mem_append.mp hk with h|h
    · exact (List.eq_of_mem_replicate h) ▸ hx
    · exact (List.eq_of_mem_replicate h) ▸ hy
  · simp [weight,X,Y,A]
  · simp [mass,X,Y,sx,sy,neg_div,show (x:ℚ) ≠ 0 by positivity,show (y:ℚ) ≠ 0 by positivity]

theorem double_choose (k : ℕ) : 2*k.choose 2 + k = k*k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.choose_succ_succ,Nat.choose_one_right]; nlinarith

theorem two_poly (k : ℕ) : 2*polygon t k + t*k = 2*k+t*(k*k) := by
  have h := congrArg (t*·) (double_choose k)
  dsimp [polygon]; nlinarith

theorem gcd_period (odd : Odd p) : (polygon t p).gcd (polygon t (2*p)) ∣ p^2 := by
  obtain ⟨l,hl⟩ := odd
  let u := polygon t p
  let v := polygon t (2*p)
  have e : (p + 2*l)*u = l*v+p^2 := by
    have h := two_poly t p
    have j := two_poly t (2*p)
    change (p+2*l)*polygon t p = l*polygon t (2*p)+p^2
    rw [hl] at *
    nlinarith only [congrArg ((2*l+1+2*l)*·) h, congrArg (l*·) j]
  have d := Nat.dvd_sub
    (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_left u v) (p+2*l))
    (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right u v) l)
  rwa [e,Nat.add_sub_cancel_left] at d

theorem poly_bound (k : ℕ) : polygon t k ≤ (t+2)*k^2 := by
  have hk := double_choose k
  have e : k.choose 2 ≤ k^2 := by nlinarith
  have h := Nat.mul_le_mul_left t e
  unfold polygon; nlinarith [Nat.mul_self_le_mul_self (Nat.zero_le k)]

theorem pair_bound {x y : ℕ} (hx : x ≤ 2*p) (hy : y ≤ 2*p) :
    A t x + A t y ≤ 16*(t+2)*p^3 := by
  have bound (v : ℕ) (hv : v ≤ 2*p) : A t v ≤ (2*p)*((t+2)*(2*p)^2) :=
    Nat.mul_le_mul hv ((poly_bound t v).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv 2)))
  nlinarith only [bound x hx,bound y hy]

/-- Two single-part blocks supply the remainder once a bounded correction
has chosen the target residue modulo p². -/
theorem finish (odd : Odd p) (n w : ℕ) (pw : Block p t w)
    (res : (1+w : ℕ) ≡ n [MOD p^2]) (hw : w ≤ 16*(t+2)*p^5)
    (bound : 1+16*(t+2)^2*p^5 ≤ n) : Represents p t n := by
  let u := polygon t p
  let v := polygon t (2*p)
  have hp := (Fact.out : p.Prime).two_le
  have H : 1+w+u*v ≤ n := by
    have uv := Nat.mul_le_mul (poly_bound t p) (poly_bound t (2*p))
    change u*v ≤ _ at uv
    have cmp : 4*(t+2)^2*p^4 + 16*(t+2)*p^5 ≤ 16*(t+2)^2*p^5 := by
      have step : p^4 ≤ p^5 := Nat.pow_le_pow_right (by omega) (by decide)
      nlinarith only [Nat.mul_le_mul_left (4*(t+2)^2) step,
        Nat.zero_le (p^5), Nat.zero_le (t*p^5), Nat.zero_le (t^2*p^5)]
    nlinarith only [uv,cmp,hw,bound]
  let N := n-(1+w)
  have sum : 1+w+N=n := by omega
  have per : p^2 ∣ N := (Nat.modEq_zero_iff_dvd).1 (by
    rw [←sum] at res
    simpa using (Nat.ModEq.add_left_cancel' (1+w) (a:=0) (b:=N) (by simpa using res)).symm)
  have enough : u.pred*v.pred ≤ N :=
    (Nat.mul_le_mul (Nat.pred_le u) (Nat.pred_le v)).trans (by omega)
  obtain ⟨a,b,e⟩ := Nat.exists_add_mul_eq_of_gcd_dvd_of_mul_pred_le u v N
    ((gcd_period p t odd).trans per) enough
  have q := block_add p t (block_mul p t (zero_index p t p (by omega) dvd_rfl) a)
    (block_mul p t (zero_index p t (2*p) (by omega) (Nat.dvd_mul_left p 2)) b)
  change Block p t (a*u+b*v) at q
  simpa [←add_assoc,e,sum] using use_block p t (block_add p t pw q)

end Uniform
end TwistedGraham
