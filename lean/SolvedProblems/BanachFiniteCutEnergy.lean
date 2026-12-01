module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section
noncomputable section
namespace BanachMagnitude
open Finset MeasureTheory Real
variable {I J : Type*} [Fintype I] [DecidableEq J]

def cutDistance (S : Finset J) (w : J→ℝ) (side : J→I→Bool) (i j : I) :=
  ∑ b∈S, if side b i=side b j then 0 else w b
def cutEnergy (S : Finset J) (w : J→ℝ) (side : J→I→Bool) (a : I→ℝ) :=
  ∑ i,∑ j,a i*a j*exp (-cutDistance S w side i j)

theorem cut_energy_bound (S : Finset J) (w : J→ℝ) (hw : ∀ b,0≤w b) (side : J→I→Bool) (a : I→ℝ) :
    exp (-(∑ b∈S,w b))*(∑ i,a i)^2 ≤ cutEnergy S w side a := by
  classical
  induction S using Finset.induction_on generalizing a with
  | empty =>
    simp only [sum_empty,neg_zero,Real.exp_zero,one_mul,cutEnergy,cutDistance,mul_one]
    rw [sq,sum_mul]; simp only [mul_sum]
    exact le_rfl
  | @insert b S hB ih =>
    let p := exp (-w b)
    let projection (t : Bool) := fun i => if side b i=t then a i else 0
    have hp : 0≤p := (exp_pos _).le
    have hq : 0≤1-p := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (hw b)))
    have nn (t) : 0≤cutEnergy S w side (projection t) :=
      (mul_nonneg (exp_pos _).le (sq_nonneg _)).trans (ih (projection t))
    have split : cutEnergy (insert b S) w side a = p*cutEnergy S w side a +
        (1-p)*(cutEnergy S w side (projection false)+cutEnergy S w side (projection true)) := by
      unfold cutEnergy
      simp only [mul_add,mul_sum,←sum_add_distrib]
      apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro j _
      simp only [cutDistance,sum_insert hB,neg_add,Real.exp_add]
      cases h1 : side b i <;> cases h2 : side b j <;> simp [h1,h2,projection,p] <;> ring
    rw [sum_insert hB,neg_add,Real.exp_add,split,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih a) hp).trans (le_add_of_nonneg_right (mul_nonneg hq (add_nonneg (nn false) (nn true))))

theorem measurable_cut_bound {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] (flags : Ω → I → Bool) (hm : Measurable flags) (a : I → ℝ) :
    exp (-ν.real Set.univ)*(∑ i,a i)^2 ≤
      ∑ i, ∑ j, a i*a j*exp (-ν.real {z | flags z i ≠ flags z j}) := by
  classical
  let w (b : I → Bool) := ν.real (flags ⁻¹' {b})
  have parts (S : Finset (I → Bool)) : ∑ b∈S, w b = ν.real (flags ⁻¹' (S : Set (I → Bool))) :=
    sum_measureReal_preimage_singleton S (fun b _ => hm (measurableSet_singleton b))
  have total : ∑ b, w b = ν.real Set.univ := by simpa using parts univ
  have dis (i j : I) : cutDistance univ w id i j = ν.real {z | flags z i ≠ flags z j} := by
    unfold cutDistance
    simpa [sum_filter] using parts (univ.filter (fun b : I → Bool => b i ≠ b j))
  simpa only [cutEnergy,total,dis] using cut_energy_bound univ w (fun _ => measureReal_nonneg) id a

end BanachMagnitude
