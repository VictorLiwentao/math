module

public import SolvedProblems.EmpiricalEntropyBinary
public import SolvedProblems.EmpiricalEntropyTypical

@[expose] public section
noncomputable section
namespace EmpiricalEntropy
open Finset Filter Asymptotics
open scoped Topology

/-- The entropic spectrum and the unordered partition count both have the
same leading coefficient, and the ambiguous fraction tends to zero. -/
theorem large_fixed (r : ℕ) :
    let I := r+3
    let c := 1/((I.factorial:ℝ)*(r+2).factorial)
    Tendsto (fun N : ℕ => (fixedCount I N:ℝ)/(N:ℝ)^(r+2)) atTop (𝓝 c) ∧
    Tendsto (fun N : ℕ => ((unordered I N).card:ℝ)/(N:ℝ)^(r+2)) atTop (𝓝 c) ∧
    Tendsto (fun N : ℕ => ((ambiguous I N).card:ℝ)/(unordered I N).card) atTop (𝓝 0) := by
  let I := r+3
  let D := (I.factorial:ℝ)
  let c := 1/(D*(r+2).factorial)
  have dp : 0<D := by dsimp [D]; positivity
  have cp : 0<c := by dsimp [c]; positivity
  have base : Tendsto (fun N : ℕ => ((ordered I N).card:ℝ)/(N:ℝ)^(r+2))
      atTop (𝓝 (1/((r+2).factorial:ℝ))) := by
    simpa [I] using ordered_limit (I:=I) (by dsimp [I]; omega)
  have transfer (F : ℕ → ℕ) (bound : ∀ k N : ℕ, 0<N →
      |(F N:ℝ)*D-(ordered I N).card|≤(D+1)*(bad I N k).card) :
      Tendsto (fun N : ℕ => (F N:ℝ)/(N:ℝ)^(r+2)) atTop (𝓝 c) := by
    have lim := difference_zero r (fun N => (F N:ℝ)*D-(ordered I N).card) (D+1) (by linarith) bound
    have add := (lim.add base).div_const D
    have e : (0+1/((r+2).factorial:ℝ))/D=c := by dsimp [c]; ring
    rw [e] at add
    refine add.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N pn
    have nr : 0<(N:ℝ) := by exact_mod_cast pn
    field_simp; ring
  have one := transfer (fixedCount I) (fun k N hn => (finite_comparison I N k hn).1)
  have all := transfer (fun N => (unordered I N).card) (fun k N hn => (finite_comparison I N k hn).2.1)
  have amb := difference_zero r (fun N => ((ambiguous I N).card:ℝ)) 2 (by norm_num) (by
    intro k N hn
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (finite_comparison I N k hn).2.2)
  refine ⟨one,all,?_⟩
  have ratio := amb.div all cp.ne'
  rw [zero_div] at ratio
  refine ratio.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N pn using
    div_div_div_cancel_right₀ (show ((N:ℝ)^(r+2))≠0 by positivity) _ _

theorem half_floor :
    Tendsto (fun N : ℕ => ((N/2:ℕ):ℝ)/(N:ℝ)) atTop (𝓝 (1/2:ℝ)) := by
  have low : Tendsto (fun N : ℕ => (1-1/(N:ℝ))/2) atTop (𝓝 (1/2:ℝ)) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).const_sub 1 |>.div_const (2:ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low (tendsto_const_nhds (x:= (1/2:ℝ)))
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with N pn
    have nr : 0<(N:ℝ) := by exact_mod_cast pn
    have h : (N:ℝ)≤2*((N/2:ℕ):ℝ)+1 := by exact_mod_cast (by omega : N≤2*(N/2)+1)
    field_simp; linarith
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with N pn
    have nr : 0<(N:ℝ) := by exact_mod_cast pn
    have h : 2*((N/2:ℕ):ℝ)≤N := by exact_mod_cast (by omega : 2*(N/2)≤N)
    field_simp; linarith

theorem fixed_limit {I : ℕ} (ip : 0<I) :
    Tendsto (fun N : ℕ => (fixedCount I N:ℝ)/(N:ℝ)^(I-1)) atTop
      (𝓝 (1/((I.factorial:ℝ)*(I-1).factorial))) ∧
    Tendsto (fun N : ℕ => ((ambiguous I N).card:ℝ)/(unordered I N).card) atTop (𝓝 0) := by
  cases I with
  | zero => omega
  | succ i =>
    cases i with
    | zero =>
      constructor
      · norm_num
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn; simp [(unary N hn).1]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn; simp [(unary N hn).2]
    | succ j =>
      cases j with
      | zero =>
        constructor
        · norm_num
          refine half_floor.congr' ?_
          filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn; simp [(binary N hn).1]
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn; simp [(binary N hn).2]
      | succ r =>
        have h := large_fixed r
        exact ⟨h.1,h.2.2⟩

/-- For every fixed positive number of groups, the exact Shannon spectrum
is asymptotic to N^(I−1)/(I!(I−1)!). -/
theorem fixed_asymptotic {I : ℕ} (ip : 0<I) :
    (fun N : ℕ => (fixedCount I N:ℝ)) ~[atTop]
      (fun N : ℕ => (N:ℝ)^(I-1)/((I.factorial:ℝ)*(I-1).factorial)) := by
  let C := (I.factorial:ℝ)*(I-1).factorial
  have cp : 0<C := by dsimp [C]; positivity
  have lim := ((fixed_limit ip).1).mul_const C
  change Tendsto _ _ (𝓝 ((1/C)*C)) at lim
  rw [one_div,inv_mul_cancel₀ cp.ne'] at lim
  exact isEquivalent_of_tendsto_one (lim.congr' (.of_forall fun N => by simp [Pi.div_apply,div_div_eq_mul_div]; ring))

/-- Under the uniform measure on unordered partitions of the prescribed
length, the probability of another partition with the same entropy tends to zero. -/
theorem ambiguous_fraction {I : ℕ} (ip : 0<I) :
    Tendsto (fun N : ℕ => ((ambiguous I N).card:ℝ)/(unordered I N).card) atTop (𝓝 0) :=
  (fixed_limit ip).2

end EmpiricalEntropy
