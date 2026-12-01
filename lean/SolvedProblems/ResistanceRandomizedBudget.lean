module

public import SolvedProblems.ResistanceSwitchFrequency
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
noncomputable section
namespace ResistanceQuery
open Finset MeasureTheory

def credit (b expected : Bool) : ℕ := if b=expected then 1 else 0

theorem paired_credit {m q : ℕ} (hm : 100≤m) (budget : 1000000*q≤m*m)
    (A : Strategy (Request m) q) (sw : Perm m→Finset (Fin m)→Request m→ℝ)
    (agree : ∀σ S, S∈fiveMarks m → Agreement σ S (sw σ S)) :
    4*(∑σ : Perm m,∑S∈fiveMarks m,
      (credit (eval A (base σ)) false + credit (eval A (sw σ S)) true)) ≤
      5*(m.factorial*m.choose 5) := by
  classical
  have point (b c : Bool) : credit b false + credit c true≤1+(if c≠b then 1 else 0) := by
    cases b <;> cases c <;> decide
  have inner (σ : Perm m) :
      (∑S∈fiveMarks m,(credit (eval A (base σ)) false+credit (eval A (sw σ S)) true)) ≤
      m.choose 5+ ((fiveMarks m).filter (fun S=>eval A (sw σ S)≠eval A (base σ))).card := by
    exact (sum_le_sum (s:=fiveMarks m) (fun S _=>point (eval A (base σ)) (eval A (sw σ S)))).trans
      (by rw [sum_add_distrib,Finset.sum_boole];simp)
  have b:=sum_le_sum (s:=univ) (fun σ _=>inner σ)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_perm,Fintype.card_fin] at b
  have f:=few_changed hm budget A sw agree
  have z : (Finset.univ : Finset (Perm m)).card=m.factorial := by simp [Fintype.card_perm]
  change _ ≤ m.factorial*m.choose 5 + _ at b
  exact (Nat.mul_le_mul_left 4 b).trans (by omega)

private theorem credit_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω→Bool) (b : Bool) (hs : MeasurableSet {w | f w=b}) :
    Integrable (fun w=>(credit (f w) b : ℝ)) μ ∧
      (∫w,(credit (f w) b : ℝ) ∂μ)=μ.real {w | f w=b} := by
  have eq : (fun w=>(credit (f w) b : ℝ))=({w | f w=b} : Set Ω).indicator (fun _=>(1:ℝ)) := by
    funext w; by_cases h:f w=b <;> simp [credit,Set.indicator_apply,h]
  rw [eq]
  exact ⟨(integrable_const _).indicator hs,integral_indicator_one hs⟩

/-- A randomized strategy with per-input success at least two thirds must make
quadratically many queries. The switch hypothesis only specifies which exact
real-valued oracle entries are permitted to change. -/
theorem randomized_switch_budget {m q : ℕ} (hm : 100≤m)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω→Strategy (Request m) q) (sw : Perm m→Finset (Fin m)→Request m→ℝ)
    (agree : ∀σ S, S∈fiveMarks m → Agreement σ S (sw σ S))
    (baseMeas : ∀σ, MeasurableSet {w | eval (A w) (base σ)=false})
    (swMeas : ∀σ S, S∈fiveMarks m → MeasurableSet {w | eval (A w) (sw σ S)=true})
    (baseCorrect : ∀σ, (2:ℝ)/3 ≤ μ.real {w | eval (A w) (base σ)=false})
    (swCorrect : ∀σ S, S∈fiveMarks m → (2:ℝ)/3 ≤ μ.real {w | eval (A w) (sw σ S)=true}) :
    m*m < 1000000*q := by
  classical
  by_contra! budget
  let total:=m.factorial*m.choose 5
  let X (σ : Perm m) (S : Finset (Fin m)) (w : Ω) : ℝ :=
    (credit (eval (A w) (base σ)) false : ℝ) + (credit (eval (A w) (sw σ S)) true : ℝ)
  have hb (σ : Perm m):=credit_integral μ _ false (baseMeas σ)
  have hs (σ : Perm m) {S : Finset (Fin m)} (mem : S∈fiveMarks m):=credit_integral μ _ true (swMeas σ S mem)
  have xi (σ : Perm m) (S : Finset (Fin m)) (mem : S∈fiveMarks m) : Integrable (X σ S) μ :=
    (hb σ).1.add (hs σ mem).1
  have expX (σ : Perm m) (S : Finset (Fin m)) (mem : S∈fiveMarks m) :
      (4:ℝ)/3≤∫w,X σ S w ∂μ := by
    dsimp [X]
    rw [integral_add (hb σ).1 (hs σ mem).1,(hb σ).2,(hs σ mem).2]
    linarith [baseCorrect σ,swCorrect σ S mem]
  have row (σ : Perm m) := integrable_finsetSum (fiveMarks m) (xi σ)
  have all := integrable_finsetSum univ (fun (σ : Perm m) _ => row σ)
  have bd (w : Ω) : (∑σ : Perm m,∑S∈fiveMarks m,X σ S w)≤5/4*(total:ℝ) := by
    have point:=paired_credit hm budget (A w) sw agree
    have realPoint : (4:ℝ)*(∑σ : Perm m,∑S∈fiveMarks m,X σ S w)≤5*(total:ℝ) := by
      dsimp [X,total];exact_mod_cast point
    linarith
  have ub:=integral_mono all (integrable_const (5/4*(total:ℝ))) bd
  simp only [integral_const,probReal_univ,one_smul] at ub
  rw [integral_finsetSum _ (fun (σ : Perm m) _=>row σ)] at ub
  simp_rw [integral_finsetSum _ (xi _)] at ub
  have lb:=sum_le_sum (s:=univ) (fun (σ : Perm m) _=>sum_le_sum (s:=fiveMarks m) (expX σ))
  have totalCount : (∑_σ : Perm m,∑_S∈fiveMarks m,(4:ℝ)/3)=(total:ℝ)*(4/3) := by
    simp [total,Finset.sum_const,Fintype.card_perm,nsmul_eq_mul,mul_assoc]
  rw [totalCount] at lb
  have tp : 0 < (total:ℝ) := by
    have p : 0<total:=Nat.mul_pos (Nat.factorial_pos _) (Nat.choose_pos (by omega))
    exact_mod_cast p
  linarith

end ResistanceQuery
