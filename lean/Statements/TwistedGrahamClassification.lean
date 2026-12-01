module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.GroupWithZero.Units.Basic

@[expose] public section

namespace TwistedGraham

/-- Write m=t+2. The t+2-gonal number with index k. -/
def polygon (t k : ℕ) := k + t * k.choose 2

def weight (t : ℕ) (s : List ℕ) := (s.map (polygon t)).sum

noncomputable def mass (p : ℕ) [Fact p.Prime] (s : List ℕ) : ℚ :=
  (s.map fun k : ℕ => (legendreSym p k : ℚ) / k).sum

def Represents (p t n : ℕ) [Fact p.Prime] : Prop :=
  ∃ s : List ℕ, (∀ k ∈ s, 0 < k) ∧ weight t s = n ∧ mass p s = 1

/-- The obstruction for the prime three, indexed by polygon size minus two. -/
def modulus (t : ℕ) : ℕ := if t % 9 = 2 then 9 else if t % 3 = 2 then 3 else 1

def multiplier (t : ZMod 9) : ZMod 9 :=
  if t.val = 2 then 1 else if t.val % 3 = 2 then 3 else 0

def residuePolygon (t k : ZMod 9) := k + t * 5 * k * (k-1)

def signThree (k : ZMod 9) : ℤ :=
  if k.val % 3 = 0 then 0 else if k.val % 3 = 1 then 1 else -1

theorem sign_correct (k : ℕ) : legendreSym 3 (k : ℤ) = signThree k := by
  rw [legendreSym.mod]
  have e : (k % 9) % 3 = k % 3 := Nat.mod_mod_of_dvd _ (by decide)
  simp only [signThree, ZMod.val_natCast, e]
  have q : (k : ℤ) % 3 = ↑(k % 3) := by omega
  norm_num only [Nat.cast_ofNat] at *
  rw [q]
  have h := Nat.mod_lt k (by decide : 0 < 3)
  rcases (show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega) with h | h | h <;>
    simp [h] <;> norm_num

theorem choose_residue (k : ℕ) : (k.choose 2 : ZMod 9) = 5 * k * (k - 1 : ZMod 9) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.cast_add, Nat.choose_one_right, ih, Nat.cast_succ]
    have e : (10 : ZMod 9) = 1 := by decide
    linear_combination -(k : ZMod 9) * e

theorem polygon_residue (t k : ℕ) : (polygon t k : ZMod 9) = residuePolygon t k := by
  simp only [polygon,Nat.cast_add,Nat.cast_mul,choose_residue,residuePolygon]; ring

theorem single_residue : ∀ t k : ZMod 9,
    (k.val % 3 = 0 → multiplier t * residuePolygon t k = 0) ∧
    multiplier t * residuePolygon t k * k = multiplier t * (signThree k : ZMod 9) := by decide

/-- Clear all nonzero reciprocal denominators by a unit modulo nine. -/
theorem clear_mass (t : ℕ) (s : List ℕ) :
    ∃ b : ℕ, IsUnit (b : ZMod 9) ∧ ∃ a : ℤ,
      mass 3 s * (b:ℚ) = (a:ℚ) ∧
      multiplier t * (weight t s : ZMod 9) * b = multiplier t * a := by
  let c := multiplier (t : ZMod 9)
  induction s with
  | nil => exact ⟨1, by simp, 0, by simp [mass], by simp [weight]⟩
  | cons k s ih =>
    obtain ⟨b,bu,a,ha,eq⟩ := ih
    have one : ∃ j : ℕ, IsUnit (j : ZMod 9) ∧ ∃ v : ℤ,
        ((legendreSym 3 k : ℚ) / k) * j = v ∧
        c * (polygon t k : ZMod 9) * j = c * v := by
      by_cases h : k % 3 = 0
      · have hz : (k : ZMod 9).val % 3 = 0 := by
          simpa [ZMod.val_natCast,Nat.mod_mod_of_dvd k (show 3 ∣ 9 by decide)] using h
        refine ⟨1, by simp, 0, ?_, ?_⟩
        · simp [sign_correct,signThree,h]
        · simpa [c,polygon_residue] using (single_residue t k).1 hz
      · have nz : k ≠ 0 := by omega
        have cp : k.Coprime 3 := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).2
          (by simpa [Nat.dvd_iff_mod_eq_zero] using h) |>.symm
        refine ⟨k, (ZMod.isUnit_iff_coprime _ _).2 (cp.pow_right 2), legendreSym 3 k, ?_, ?_⟩
        · exact div_mul_cancel₀ _ (by exact_mod_cast nz)
        · simpa [c,sign_correct,polygon_residue] using (single_residue t k).2
    obtain ⟨j,ju,v,hv,ev⟩ := one
    refine ⟨j*b,by simpa using ju.mul bu, v*b+a*j, ?_, ?_⟩
    · simp only [mass,List.map_cons,List.sum_cons,Nat.cast_mul,Int.cast_add,Int.cast_mul,Int.cast_natCast]
      change (_ + mass 3 s) * _ = _
      linear_combination (b:ℚ)*hv + (j:ℚ)*ha
    · simp only [weight,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul,Int.cast_add,Int.cast_mul,Int.cast_natCast]
      change c * ((polygon t k : ZMod 9) + (weight t s : ZMod 9)) * _ = _
      change c * (weight t s : ZMod 9) * _ = _ at eq
      linear_combination (b:ZMod 9)*ev + (j:ZMod 9)*eq

theorem multiplier_test : ∀ t n : ZMod 9, multiplier t * n = multiplier t ↔
    n.val % modulus t.val = 1 % modulus t.val := by decide

theorem divisor_nine (t : ℕ) : modulus t ∣ 9 := by unfold modulus; split <;> first | decide | split <;> decide

theorem mod_period (t : ℕ) : modulus (t%9) = modulus t := by
  simp [modulus,Nat.mod_mod_of_dvd t (show 3 ∣ 9 by decide)]

theorem necessary (t n : ℕ) (h : Represents 3 t n) : n ≡ 1 [MOD modulus t] := by
  obtain ⟨s,_,hw,hm⟩ := h
  obtain ⟨b,bu,a,ha,eq⟩ := clear_mass t s
  rw [hm,one_mul] at ha
  have e : (b:ℤ)=a := by exact_mod_cast ha
  subst a
  rw [hw,Int.cast_natCast] at eq
  have z := bu.mul_right_cancel eq
  have h := (multiplier_test t n).1 z
  simpa only [ZMod.val_natCast,mod_period,Nat.mod_mod_of_dvd n (divisor_nine t),Nat.ModEq] using h

/-- Zero-mass blocks of indices [3], [6] and [1,2,2]. -/
theorem combine (t a b r : ℕ) :
    Represents 3 t (1 + a*(3+3*t) + b*(6+15*t) + r*(5+2*t)) := by
  have chars : legendreSym 3 2 = -1 := by norm_num
  let build (w : ℕ) := ∃ s : List ℕ, (∀ k ∈ s, 0 < k) ∧ weight t s = w ∧ mass 3 s = 1
  have append (w : ℕ) (s : List ℕ) (pos : ∀ k ∈ s, 0 < k) (m : mass 3 s = 0)
      (h : build w) : build (w + weight t s) := by
    obtain ⟨l,hl,e,v⟩ := h
    refine ⟨l++s,?_,?_,?_⟩
    · intro k hk
      exact (List.mem_append.mp hk).elim (hl k) (pos k)
    · simpa only [weight,List.map_append,List.sum_append] using congrArg (· + weight t s) e
    · have := congrArg₂ (·+·) v m
      simpa only [mass,List.map_append,List.sum_append,add_zero] using this
  have extend (w d : ℕ) (s : List ℕ) (pos : ∀ k ∈ s, 0 < k) (m : mass 3 s = 0)
      (e : weight t s = d) (h : build w) (u : ℕ) : build (w+u*d) := by
    induction u with
    | zero => simpa using h
    | succ u ih => simpa [Nat.succ_mul, ←add_assoc,e] using append _ s pos m ih
  have one : build 1 := ⟨[1],by simp,by simp [weight,polygon],by simp [mass]⟩
  have first := extend 1 (3+3*t) [3] (by simp)
    (by norm_num [mass]) (by norm_num [weight,polygon,Nat.choose_two_right]; ring) one a
  have second := extend _ (6+15*t) [6] (by simp)
    (by norm_num [mass]) (by norm_num [weight,polygon,Nat.choose_two_right]; ring) first b
  exact extend _ (5+2*t) [1,2,2] (by simp)
    (by norm_num [mass,chars]) (by norm_num [weight,polygon,Nat.choose_two_right]; ring) second r

/-- A bounded residue calculation chooses at most eight of each auxiliary block. -/
theorem residues : ∀ t n : ZMod 9, multiplier t * n = multiplier t →
    ∃ a b : Fin 9, n = 1 + (a.val : ZMod 9)*(3+3*t) + (b.val : ZMod 9)*(5+2*t) := by decide

theorem sufficient (t n : ℕ) (bound : 1 + 16*(t+2)^2*3^5 ≤ n)
    (allowed : n ≡ 1 [MOD modulus t]) : Represents 3 t n := by
  have z := (multiplier_test t n).2 (by
    simpa only [ZMod.val_natCast,mod_period,Nat.mod_mod_of_dvd n (divisor_nine t),Nat.ModEq] using allowed)
  obtain ⟨a,r,eq⟩ := residues t n z
  let p := 3+3*t
  let q := 6+15*t
  let h := 5+2*t
  let s := 1+a.val*p+r.val*h
  have cut : s + p*q ≤ n := by
    have ha : a.val ≤ 8 := by omega
    have hr : r.val ≤ 8 := by omega
    have ea := Nat.mul_le_mul_right p ha
    have er := Nat.mul_le_mul_right h hr
    dsimp [s,p,q,h] at *
    nlinarith
  let N := n-s
  have total : s+N=n := by dsimp [N]; omega
  have ncast : (s : ZMod 9) = n := by simpa [s,p,h] using eq.symm
  have nine : 9 ∣ N := (ZMod.natCast_eq_zero_iff _ _).1 (by
    have eq' := congrArg (fun x : ℕ => (x : ZMod 9)) total
    push_cast at eq'
    rw [ncast] at eq'; exact add_eq_left.mp eq')
  have g : p.gcd q ∣ 9 := by
    have := Nat.dvd_sub (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_left p q) 5) (Nat.gcd_dvd_right p q)
    rwa [show 5*p-q=9 by dsimp [p,q]; omega] at this
  have enough : p.pred*q.pred ≤ N := by
    apply (Nat.mul_le_mul (Nat.pred_le p) (Nat.pred_le q)).trans
    omega
  obtain ⟨u,v,uv⟩ := Nat.exists_add_mul_eq_of_gcd_dvd_of_mul_pred_le p q N (g.trans nine) enough
  have e : 1+(u+a.val)*p+v*q+r.val*h=n := by
    dsimp [s] at total
    rw [Nat.add_mul]
    omega
  rw [←e]; exact combine t _ _ _

/-- The original obstruction and effective classification for all polygon sizes at prime 3. -/
theorem classification_three (m n : ℕ) (hm : 3 ≤ m)
    (hn : 1+16*m^2*3^5 ≤ n) : Represents 3 (m-2) n ↔ n ≡ 1 [MOD modulus (m-2)] := by
  refine ⟨necessary _ _, sufficient _ _ ?_⟩
  rwa [show m-2+2=m by omega]

/-- Eight of nine residue classes are excluded for the 13-gonal numbers, at every size. -/
theorem thirteen_obstruction (n : ℕ) (h : Represents 3 11 n) : n ≡ 1 [MOD 9] := necessary _ _ h

theorem counterexample : ¬ ∃ B : ℕ, ∀ n ≥ B, Represents 3 (13 - 2) n := by
  rintro ⟨B,h⟩
  have := thirteen_obstruction (9*(B+1)) (h _ (by omega))
  change _ % 9 = 1 % 9 at this
  omega

end TwistedGraham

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

namespace TwistedGraham.Uniform
variable (p : ℕ) [Fact p.Prime] (t : ℕ)

theorem witness_nonresidue (hp : 2 < p) : ∃ v : ℕ, 0<v ∧ v<p ∧ legendreSym p v = -1 := by
  obtain ⟨z,hz⟩ := quadraticChar_exists_neg_one (F:=ZMod p)
    (by rw [ZMod.ringChar_zmod_n]; omega)
  have e : legendreSym p (z.val : ℤ) = -1 := by
    change quadraticChar (ZMod p) (z.val : ℤ) = -
      1
    simpa using hz
  refine ⟨z.val,?_,z.val_lt,e⟩
  by_contra! bad
  rw [Nat.eq_zero_of_le_zero bad] at e
  norm_num at e

/-- It suffices to test indices 1,2,4 and one negative index.
The latter can be any quadratic nonresidue below p. -/
theorem primitive_pair (hp : 7 < p) :
    ∃ x y : ℕ, 0<x ∧ x≤2*p ∧ 0<y ∧ y≤2*p ∧ legendreSym p x=1 ∧
    legendreSym p y = -1 ∧ ¬p ∣ A t x+A t y := by
  by_contra! fail
  obtain ⟨v,hv,lt,neg⟩ := witness_nonresidue p (by omega)
  have vanish {x y : ℕ} (hx : 0<x) (bx : x≤2*p) (hy : 0<y) (by' : y≤2*p)
      (sx : legendreSym p x=1) (sy : legendreSym p y = -1) :
      (A t x : ZMod p) + (A t y : ZMod p) = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ p).2 (fail x y hx bx hy by' sx sy)
  have two : ((2 : ℤ) : ZMod p) ≠ 0 := by
    norm_cast
    exact (ZMod.natCast_eq_zero_iff 2 p).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have four : legendreSym p (4:ℤ)=1 := by
    simpa using legendreSym.sq_one' p (a:=2) two
  have vneg := vanish (x:=1) (y:=v) (by decide) (by omega) hv (by omega) (by simp) neg
  have e4 := vanish (x:=4) (y:=v) (by decide) (by omega) hv (by omega) four neg
  have e1 : (A t 1 : ZMod p) = 1 := by simp [A,polygon]
  have s2 : (A t 2 : ZMod p) = 4+2*t := by norm_num [A,polygon,Nat.choose_two_right]; ring
  have s4 : (A t 4 : ZMod p) = 16+24*t := by norm_num [A,polygon,Nat.choose_two_right]; ring
  rw [e1] at vneg
  rw [s4] at e4
  obtain h | h := legendreSym.eq_one_or_neg_one p two
  · have e2 := vanish (x:=2) (y:=v) (by decide) (by omega) hv (by omega) h neg
    rw [s2] at e2
    have z : (21:ZMod p)=0 := by linear_combination 12*e2-e4-11*vneg
    have d : p ∣ 3*7 := (ZMod.natCast_eq_zero_iff 21 p).1 z
    rcases (Fact.out : p.Prime).dvd_mul.mp d with d|d <;> have := Nat.le_of_dvd (by decide) d <;> omega
  · have e2 := vanish (x:=1) (y:=2) (by decide) (by omega) (by decide) (by omega) (by simp) h
    rw [e1,s2] at e2
    have z : (45:ZMod p)=0 := by linear_combination 12*e2-e4+vneg
    have d : p ∣ 5*3^2 := (ZMod.natCast_eq_zero_iff 45 p).1 z
    rcases (Fact.out : p.Prime).dvd_mul.mp d with d|d
    · have := Nat.le_of_dvd (by decide) d; omega
    · have := Nat.le_of_dvd (by decide : 0<3) ((Fact.out : p.Prime).dvd_of_dvd_pow d); omega

theorem unrestricted_large (hp : 7 < p) (n : ℕ) (hn : 1+16*(t+2)^2*p^5 ≤ n) :
    Represents p t n := by
  obtain ⟨x,y,hx,bx,hy,by',sx,sy,prim⟩ := primitive_pair p t hp
  let c := A t x+A t y
  have unit : IsUnit (c : ZMod (p^2)) := (ZMod.isUnit_natCast_iff_not_dvd_pow Fact.out (by decide)).2 prim
  obtain ⟨inv,hi⟩ := unit.exists_right_inv
  let r := (((n:ZMod (p^2))-1)*inv).val
  have rlt : r < p^2 := ZMod.val_lt _
  have want : (1+r*c : ℕ) ≡ n [MOD p^2] := (ZMod.natCast_eq_natCast_iff ..).1 (by
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,r,ZMod.natCast_zmod_val]
    linear_combination ((n:ZMod (p^2))-1)*hi)
  have H := (Nat.mul_le_mul rlt.le (pair_bound p t bx by'))
  have sz : r*c ≤ 16*(t+2)*p^5 := by dsimp [c]; nlinarith only [H]
  exact finish p t ((Fact.out : p.Prime).odd_of_ne_two (by omega)) n _
    (block_mul p t (pair p t x y hx hy sx sy) r) want sz hn

end TwistedGraham.Uniform

namespace TwistedGraham.Uniform
variable (p : ℕ) [Fact p.Prime] (t : ℕ)

theorem clear_prime
    (van : ∀ k : ℕ, (k : ZMod p) = 0 → (polygon t k : ZMod p) = 0)
    (rel : ∀ k : ℕ, (polygon t k : ZMod p)*k = (legendreSym p k : ZMod p))
    (s : List ℕ) : ∃ b : ℕ, (b : ZMod p) ≠ 0 ∧ ∃ a : ℤ,
      mass p s * (b : ℚ) = (a:ℚ) ∧ (weight t s : ZMod p)*b = a := by
  induction s with
  | nil => exact ⟨1,by simp,0,by simp [mass],by simp [weight]⟩
  | cons k s ih =>
    obtain ⟨b,bu,a,ha,eq⟩ := ih
    have atom : ∃ j : ℕ, (j : ZMod p) ≠ 0 ∧ ∃ z : ℤ,
        ((legendreSym p k : ℚ)/k)*j=z ∧ (polygon t k : ZMod p)*j=z := by
      by_cases e : (k : ZMod p)=0
      · refine ⟨1,by simp,0,?_,by simp [van k e]⟩
        have := (legendreSym.eq_zero_iff p k).2 (by simpa using e)
        simp [this]
      · have nz : k≠0 := fun h => e (by simp [h])
        exact ⟨k,e,legendreSym p k,div_mul_cancel₀ _ (by exact_mod_cast nz),rel k⟩
    obtain ⟨j,ju,v,hv,ev⟩ := atom
    refine ⟨j*b,by simpa using mul_ne_zero ju bu, v*b+a*j, ?_, ?_⟩
    · change (_ + mass p s) * _ = _
      push_cast
      linear_combination (b:ℚ)*hv+(j:ℚ)*ha
    · simp only [weight,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul,Int.cast_add,Int.cast_mul,Int.cast_natCast]
      change ((polygon t k : ZMod p)+(weight t s : ZMod p))*_ = _
      linear_combination (b:ZMod p)*ev + (j:ZMod p)*eq

theorem prime_necessity {n : ℕ} (h : Represents p t n)
    (van : ∀ k : ℕ, (k : ZMod p) = 0 → (polygon t k : ZMod p) = 0)
    (rel : ∀ k : ℕ, (polygon t k : ZMod p)*k = (legendreSym p k : ZMod p)) :
    n ≡ 1 [MOD p] := by
  obtain ⟨s,_,hw,hm⟩ := h
  obtain ⟨b,bu,a,ha,eq⟩ := clear_prime p t van rel s
  rw [hm,one_mul] at ha
  have e : (b:ℤ)=a := by exact_mod_cast ha
  subst a
  rw [hw,Int.cast_natCast] at eq
  exact (ZMod.natCast_eq_natCast_iff ..).1 (by
    rw [Nat.cast_one]
    apply mul_right_cancel₀ bu
    simpa only [one_mul] using eq)

instance factFivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩
instance factSevenPrime : Fact (Nat.Prime 7) := ⟨by decide⟩

def dFive (t : ℕ) := if t%5=0 then 5 else 1
def dSeven (t : ℕ) := if t%7=2 then 7 else 1

theorem necessary_five {n} (h : Represents 5 t n) : n ≡ 1 [MOD dFive t] := by
  unfold dFive; split
  next e =>
    have tz : (t : ZMod 5)=0 := (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_iff_mod_eq_zero.mpr e)
    have z (k : ℕ) : (polygon t k : ZMod 5)=k := by simp [polygon,tz]
    apply prime_necessity 5 t h (fun k hk => (z k).trans hk)
    intro k
    rw [z,legendreSym.eq_pow]; norm_num [pow_two]
  next => exact Nat.modEq_one

theorem necessary_seven {n} (h : Represents 7 t n) : n ≡ 1 [MOD dSeven t] := by
  unfold dSeven; split
  next e =>
    have tz : (t : ZMod 7)=2 := (ZMod.natCast_eq_natCast_iff' t 2 7).2 e
    have z (k : ℕ) : (polygon t k : ZMod 7)=k^2 := by
      have e := congrArg (fun q : ℕ => (q : ZMod 7)) (two_poly t k)
      push_cast at e
      rw [tz] at e
      have hi : (4:ZMod 7)*2=1 := by decide
      linear_combination 4*e-((polygon t k: ZMod 7)-k^2)*hi
    apply prime_necessity 7 t h (fun k hk => by simp [z,hk])
    intro k
    rw [z,legendreSym.eq_pow]; norm_num [pow_succ]
  next => exact Nat.modEq_one

theorem correction_finish (odd : Odd p) (n d : ℕ) (hn : 1+16*(t+2)^2*p^5 ≤ n)
    (modulo : n ≡ 1 [MOD d])
    (correction : ∃ c : ℕ, Block p t c ∧ c ≤ 16*(t+2)*p^3 ∧
      ∃ z : ZMod (p^2), z*(c:ZMod (p^2)) = (d:ZMod (p^2))) : Represents p t n := by
  obtain ⟨c,bc,size,z,eq⟩ := correction
  obtain ⟨l,hl⟩ := (Nat.modEq_iff_exists_eq_add (show 1≤n by omega)).mp modulo.symm
  let r := (z*(l:ZMod (p^2))).val
  have H := Nat.mul_le_mul (ZMod.val_lt (z*(l:ZMod (p^2)))).le size
  have sz : r*c ≤ 16*(t+2)*p^5 := by dsimp [r]; nlinarith only [H]
  apply finish p t odd n _ (block_mul p t bc r) _ sz hn
  apply (ZMod.natCast_eq_natCast_iff ..).1
  rw [hl]
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,r,ZMod.natCast_zmod_val]
  linear_combination (l:ZMod (p^2))*eq

/-- A bounded certificate for the two possible zero-mass blocks at p=5. -/
theorem lifts_five : ∀ t : ZMod 25, ∃ z : Fin 25,
    z.val*(5+10*t) = (dFive t.val : ZMod 25) ∨
    z.val*(5+2*t) = (dFive t.val : ZMod 25) := by decide

theorem lifts_seven : ∀ t : ZMod 49, ∃ z : Fin 49,
    z.val*(10+9*t) = (dSeven t.val : ZMod 49) ∨
    z.val*(73+233*t) = (dSeven t.val : ZMod 49) := by decide

theorem sufficient_five (n : ℕ) (hn : 1+16*(t+2)^2*5^5 ≤ n) (h : n ≡ 1 [MOD dFive t]) :
    Represents 5 t n := by
  obtain ⟨z,e⟩ := lifts_five t
  have df : dFive (t : ZMod 25).val = dFive t := by
    simp [dFive,ZMod.val_natCast,Nat.mod_mod_of_dvd t (show 5 ∣ 25 by decide)]
  rw [df] at e
  apply correction_finish 5 t (by decide) n _ hn h
  rcases e with e|e
  · refine ⟨polygon t 5,zero_index 5 t 5 (by decide) dvd_rfl,?_,z.val,?_⟩
    · have := poly_bound t 5; nlinarith
    · norm_num [polygon,Nat.choose_two_right] at *; ring_nf at *; exact e
  · refine ⟨A t 1 + A t 2,pair 5 t 1 2 (by decide) (by decide) (by norm_num) (by norm_num),
      pair_bound 5 t (by decide) (by decide),z.val,?_⟩
    norm_num [A,polygon,Nat.choose_two_right] at *; ring_nf at *; exact e

theorem sufficient_seven (n : ℕ) (hn : 1+16*(t+2)^2*7^5 ≤ n) (h : n ≡ 1 [MOD dSeven t]) :
    Represents 7 t n := by
  obtain ⟨z,e⟩ := lifts_seven t
  have df : dSeven (t : ZMod 49).val = dSeven t := by
    simp [dSeven,ZMod.val_natCast,Nat.mod_mod_of_dvd t (show 7 ∣ 49 by decide)]
  rw [df] at e
  apply correction_finish 7 t (by decide) n _ hn h
  rcases e with e|e
  · refine ⟨A t 1 + A t 3,pair 7 t 1 3 (by decide) (by decide) (by norm_num) (by norm_num),
      pair_bound 7 t (by decide) (by decide),z.val,?_⟩
    norm_num [A,polygon,Nat.choose_two_right] at *; ring_nf at *; exact e
  · refine ⟨A t 8 + A t 3,pair 7 t 8 3 (by decide) (by decide) (by norm_num) (by norm_num),
      pair_bound 7 t (by decide) (by decide),z.val,?_⟩
    norm_num [A,polygon,Nat.choose_two_right] at *; ring_nf at *; exact e

end TwistedGraham.Uniform

namespace TwistedGraham

/-- The progression given by polygon size and odd prime in the classification. -/
def progression (p m : ℕ) : ℕ :=
  if p=3 ∧ m%9=4 then 9
  else if p=3 ∧ (m%9=1 ∨ m%9=7) then 3
  else if p=5 ∧ m%5=2 then 5
  else if p=7 ∧ m%7=4 then 7
  else 1

theorem table_three (m : ℕ) (hm : 3≤m) : progression 3 m=modulus (m-2) := by
  simp [progression,modulus]
  split_ifs <;> omega

theorem table_five (m : ℕ) (hm : 3≤m) : progression 5 m=Uniform.dFive (m-2) := by
  simp [progression,Uniform.dFive]
  split_ifs <;> omega

theorem table_seven (m : ℕ) (hm : 3≤m) : progression 7 m=Uniform.dSeven (m-2) := by
  simp [progression,Uniform.dSeven]
  split_ifs <;> omega

theorem table_other {p : ℕ} (h : 7<p) (m : ℕ) : progression p m=1 := by
  simp [progression,show p ≠ 3 by omega,show p ≠ 5 by omega,show p ≠ 7 by omega]

theorem prime_cases {p : ℕ} [Fact p.Prime] (hp : Odd p) : p=3 ∨ p=5 ∨ p=7 ∨ 7<p := by
  have pr := Fact.out (p:=p.Prime)
  have lo := pr.two_le
  obtain ⟨k,hk⟩ := hp
  omega

/-- Necessity of the progressions, with no lower bound on the target weight. -/
theorem all_necessary (p m n : ℕ) [Fact p.Prime] (hp : Odd p) (hm : 3≤m)
    (h : Represents p (m-2) n) : n ≡ 1 [MOD progression p m] := by
  rcases prime_cases hp with rfl|rfl|rfl|big
  · rw [table_three m hm]; exact necessary _ _ h
  · rw [table_five m hm]; exact Uniform.necessary_five _ h
  · rw [table_seven m hm]; exact Uniform.necessary_seven _ h
  · rw [table_other big]; exact Nat.modEq_one

/-- The full effective classification, for all odd primes and polygon sizes. -/
theorem effective_classification (p m n : ℕ) [Fact p.Prime] (hp : Odd p) (hm : 3≤m)
    (hn : 1+16*m^2*p^5 ≤ n) : Represents p (m-2) n ↔ n ≡ 1 [MOD progression p m] := by
  refine ⟨all_necessary p m n hp hm,?_⟩
  have bound : 1+16*(m-2+2)^2*p^5 ≤ n := by rwa [show m-2+2=m by omega]
  rcases prime_cases hp with rfl|rfl|rfl|big
  · rw [table_three m hm]; exact sufficient _ _ bound
  · rw [table_five m hm]; exact Uniform.sufficient_five _ _ bound
  · rw [table_seven m hm]; exact Uniform.sufficient_seven _ _ bound
  · intro _; exact Uniform.unrestricted_large p _ big _ bound

end TwistedGraham
