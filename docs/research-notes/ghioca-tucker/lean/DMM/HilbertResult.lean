import DMM.HilbertPair
import DMM.HilbertForms
import Mathlib.Tactic.Ring

/-! The Hilbert polynomial of each (5,8) curve is 40n−180, hence
its degree is 40 and its arithmetic genus is 181. The octic surface
containing it has Hilbert polynomial 4n²−16n+36. -/
noncomputable section
namespace DMM.Hilbert
open MvPolynomial Module
variable {K : Type*} [Field K] [CharZero K]

theorem curve (t : K) (n : ℕ) (hn : 13 ≤ n) :
    function (DMM.Connected.ideal t) n + 180 = 40*n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  have h := pair (third_hom K) (octic_hom t) (third_ne K) (octic_ne t)
    (coprime_forms t) hn
  rw [show 13 + m - 5 = m + 8 by omega,show 13 + m - 8 = m + 5 by omega,
    show 13 + m - (5 + 8) = m by omega] at h
  have e : 6 * (finrank K (piece K (13 + m)) + finrank K (piece K m)) + 6*180 =
      6 * (40*(13+m)) + 6 * (finrank K (piece K (m+8)) + finrank K (piece K (m+5))) := by
    rw [mul_add, cubic,cubic,mul_add 6 (finrank K _),cubic,cubic]
    ring
  unfold DMM.Connected.ideal
  omega

theorem surface (t : K) (n : ℕ) (hn : 8 ≤ n) :
    function (Ideal.span {B (C t) (indets K)}) n + 16*n = 4*n^2 + 36 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  have h := cut_rank_le (Ideal.span {B (C t) (indets K)}) (8+m)
  rw [rank_principal (octic_hom t) (octic_ne t) hn,show 8+m-8 = m by omega] at h
  have e : 6 * finrank K (piece K (8+m)) + 6*(16*(8+m)) =
      6 * (4*(8+m)^2 + 36) + 6 * finrank K (piece K m) := by
    rw [cubic,cubic]
    ring
  rw [function,rank_principal (octic_hom t) (octic_ne t) hn,show 8+m-8 = m by omega]
  omega

end DMM.Hilbert
