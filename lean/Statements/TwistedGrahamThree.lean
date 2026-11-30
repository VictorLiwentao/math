module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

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
