module

public import SolvedProblems.TwistedGrahamBlocks

@[expose] public section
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
