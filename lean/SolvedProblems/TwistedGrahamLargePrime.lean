module

public import SolvedProblems.TwistedGrahamBlocks

@[expose] public section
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
