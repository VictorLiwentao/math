module

public import SolvedProblems.LehmerWindows

@[expose] public section
namespace Lehmer
open Finset
abbrev Trip (n : ℕ) := Fin (n+3) × Fin (n+2) × Fin (n+1)

def shift {n} (t : ℕ) (u : Trip n) : Trip n :=
  (u.1+tick _ t,u.2.1+tick _ t,u.2.2+tick _ t)

def getTrip {n} (u : Code (n+3)) : Trip n := (u.1,u.2.1,u.2.2.1)

theorem get_rotate {n} (c : Code (n+3)) (t : ℕ) : getTrip (rotate t c) = shift t (getTrip c) := rfl

theorem shift_comp {n} (u : Trip n) (a b : ℕ) : shift (a+b) u=shift b (shift a u) := by
  simp [shift,tick_add,add_assoc]

theorem mod_of_eq {n} (a b d : Fin (n+1)) (h : a+d=b) :
    a.val+d.val ≡ b.val [MOD n+1] := by
  change _%(n+1)=b.val%(n+1)
  simpa [Fin.val_add,Nat.mod_eq_of_lt b.isLt] using congrArg Fin.val h

def parity {n} (u : Trip n) := (u.1.val+u.2.2.val)%2

theorem phase_trip {n} (a b : Trip n)
    (compat : 2∣n+1 → parity a=parity b) : ∃ t : ℕ, shift t a=b := by
  let d : Fin (n+3) := b.1-a.1
  let e : Fin (n+2) := b.2.1-a.2.1
  let f : Fin (n+1) := b.2.2-a.2.2
  let g := (n+3).gcd (n+1)
  have h₁ : a.1+d=b.1 := by simp [d]
  have h₂ : a.2.1+e=b.2.1 := by simp [e]
  have h₃ : a.2.2+f=b.2.2 := by simp [f]
  have ga : g∣n+3 := Nat.gcd_dvd_left _ _
  have gc : g∣n+1 := Nat.gcd_dvd_right _ _
  have g2 : g∣2 := by simpa using Nat.dvd_sub ga gc
  have gpos : 0<g := Nat.gcd_pos_of_pos_left _ (by omega)
  have same : d.val≡f.val [MOD (n+3).gcd (n+1)] := by
    change d.val≡f.val [MOD g]
    have le := Nat.le_of_dvd (by decide : 0<2) g2
    by_cases eq : g=1
    · simp [eq,Nat.modEq_one]
    have two : g=2 := by omega
    have od := (mod_of_eq a.1 b.1 d h₁).of_dvd ga
    have of' := (mod_of_eq a.2.2 b.2.2 f h₃).of_dvd gc
    have q := compat (by simpa [two] using gc)
    unfold Nat.ModEq at od of' ⊢
    unfold parity at q
    rw [two] at od of' ⊢
    omega
  let t := Nat.chineseRemainder' same
  let L := (n+3).lcm (n+1)
  have rel1 : (n+2).Coprime (n+3) := by change (n+2).Coprime (n+2+1); rw [Nat.coprime_self_add_right]; simp
  have rel2 : (n+2).Coprime (n+1) := by change (n+1+1).Coprime (n+1); rw [Nat.coprime_self_add_left]; simp
  have co : (n+2).Coprime L := Nat.Coprime.of_dvd_right (Nat.lcm_dvd_mul ..) (rel1.mul_right rel2)
  let z := Nat.chineseRemainder co e.val t.val
  have zd : z.val≡d.val [MOD n+3] := ((z.2.2).of_dvd (Nat.dvd_lcm_left _ _)).trans t.2.1
  have zf : z.val≡f.val [MOD n+1] := ((z.2.2).of_dvd (Nat.dvd_lcm_right _ _)).trans t.2.2
  have eqd : tick (n+2) z.val=d := Fin.ext (zd.trans (Nat.mod_eq_of_lt d.isLt))
  have eqe : tick (n+1) z.val=e := Fin.ext (z.2.1.trans (Nat.mod_eq_of_lt e.isLt))
  have eqf : tick n z.val=f := Fin.ext (zf.trans (Nat.mod_eq_of_lt f.isLt))
  exact ⟨z,by simp [shift,eqd,eqe,eqf,h₁,h₂,h₃]⟩

theorem same_parity_shift {n} (a : Trip n) (t : ℕ) (even : 2∣n+1) : parity (shift t a)=parity a := by
  have e3 : 2∣n+3 := by omega
  have v₁ := (mod_of_eq a.1 _ (tick (n+2) t) rfl).of_dvd e3
  have v₂ := (mod_of_eq a.2.2 _ (tick n t) rfl).of_dvd even
  have hd : t%(n+3)≡t [MOD 2] := (Nat.mod_modEq _ _).of_dvd e3
  have hf : t%(n+1)≡t [MOD 2] := (Nat.mod_modEq _ _).of_dvd even
  have arithmetic (a c A C x y t : ℕ) (ha : a+x≡A [MOD 2]) (hc : c+y≡C [MOD 2])
      (hx : x≡t [MOD 2]) (hy : y≡t [MOD 2]) : (A+C)%2=(a+c)%2 := by
    unfold Nat.ModEq at *; omega
  exact arithmetic _ _ _ _ _ _ _ v₁ v₂ hd hf

end Lehmer
