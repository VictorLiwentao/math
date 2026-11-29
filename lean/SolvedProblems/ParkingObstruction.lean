module

public import SolvedProblems.ParkingFormula
public import SolvedProblems.ParkingValueRing
public import SolvedProblems.ParkingRootCriterion
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace Parking
open Polynomial Complex
noncomputable section

/-- The parking-function excedance polynomial, summed over all length n
words on n preferences that meet every parking bound. -/
def polynomial (n : ℕ) : ℝ[X] := wordSum X n

theorem aeval_poly (n : ℕ) (z : ℂ) : (polynomial n).aeval z = wordSum z n := by
  classical
  unfold polynomial wordSum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : parking w <;> simp [hw]

def embedR : Values→+*ℂ := (Int.castRingHom ℂ).comp (RingHom.fst _ _)
def embedC : Values→+*ℂ := GaussianInt.toComplex.comp (RingHom.snd _ _)

theorem evaluated_at (F : Values→+*ℂ) (z : ℂ) (hd : F denom=45) (hz : F numer=45*z) :
    F (count denom numer 17 0 0) = 45^17*(polynomial 17).aeval z := by
  rw [map_count,hd,hz,scaled_count,aeval_poly,words_eq,total_count,Fintype.card_fin]

theorem obstruction (checked : count denom numer 17 0 0 = (7605345962936517377435650735324293611520,⟨-524228962328144024049097856230419399555,6458196065707174829411496511095183539325⟩)) : ¬(polynomial 17).Splits := by
  intro h
  let x : ℝ := -1/5
  let y : ℝ := 1/45
  have hd1 : embedR denom=45 := by norm_num [embedR,denom]
  have hz1 : embedR numer=45*(x:ℂ) := by norm_num [x,embedR,numer,Complex.ofReal_div]
  have hd2 : embedC denom=45 := by norm_num [embedC,denom,GaussianInt.toComplex_def]
  have hz2 : embedC numer=45*(⟨x,y⟩ : ℂ) := by
    apply Complex.ext <;> norm_num [embedC,numer,x,y,GaussianInt.toComplex_def,Complex.mul_re,Complex.mul_im]
  have hr := (evaluated_at embedR (x:ℂ) hd1 hz1).symm
  have hc := (evaluated_at embedC (⟨x,y⟩ : ℂ) hd2 hz2).symm
  rw [checked] at hr hc
  have w := mul_le_mul_of_nonneg_left (vertical_test h x y) (Complex.normSq_nonneg (45^17))
  rw [← map_mul,← map_mul,hr,hc] at w
  norm_num [embedR,embedC,GaussianInt.toComplex_def,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im] at w

end
end Parking
