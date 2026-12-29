module

public import SolvedProblems.CompactDyadicSeries

/-! Removing finitely many heavy levels gives uniform control of the residual. -/

@[expose] public section
noncomputable section
namespace OnePointGap.Dyadic
open Finset Real Filter Topology

def keep (N : ℕ) : Set Point := {i | ∀ j, i = some j → N ≤ j.1}

theorem exists_tail {c : ℝ} (hc : 0<c) :
    ∃ N, ∀ F : Finset Point, (↑F : Set Point) ⊆ keep N → c * (∑ i∈F, (p i)^5) ≤ 1 := by
  let f (i : Sites) := (prob i.1)^5
  have h (n : ℕ) : ∑' k : Fin ((width n)^4), f ⟨n,k⟩ = prob n := by
    simp [f,tsum_fintype,prob]
    field_simp [show (width n:ℝ)≠0 by exact_mod_cast (width_pos n).ne']
  have hf (n : ℕ) : Summable (fun k : Fin ((width n)^4) => f ⟨n,k⟩) := (hasSum_fintype _).summable
  have H : Summable f := (summable_sigma_of_nonneg (f:=f) (fun i => pow_nonneg (prob_pos _).le 5)).2
    ⟨hf,by simpa only [h] using prob_series.summable⟩
  obtain ⟨B,hB⟩ := summable_iff_vanishing_norm.mp H (1/c) (by positivity)
  refine ⟨B.sup Sigma.fst + 1, ?_⟩
  intro F hF
  have hd : Disjoint F.eraseNone B := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have hi' := hF (show some i ∈ F from Finset.mem_eraseNone.mp hi) i rfl
    exact Nat.not_succ_le_self _ (hi'.trans (Finset.le_sup (f:=Sigma.fst) hj))
  have H' := (le_trans (le_abs_self _) (hB _ hd).le)
  rw [sum_eraseNone] at H'
  rw [mul_comm,← le_div_iff₀ hc]
  convert H' using 1
  apply Finset.sum_congr rfl
  intro i _
  cases i <;> simp [f,p,Option.elim']

theorem support_keep {N n : ℕ} (h : N ≤ n) : (↑(support n) : Set Point) ⊆ keep N := by
  rintro _ hi i rfl
  simp only [support,mem_coe,mem_insert,mem_union,in_block_iff] at hi
  rcases hi with h|⟨k,hk⟩|⟨k,hk⟩
  · contradiction
  · rw [Option.some_injective _ hk]; exact h
  · rw [Option.some_injective _ hk]; exact Nat.le_succ_of_le h

def branch (c t : ℝ) := exp (t/2) + c*t/2+c^2/2+c*(1+c)^2*exp (2*t*(1+c))*t^3

theorem signed {c t : ℝ} (hc : 0≤c) (ht : 0≤t) (F : Finset Point) (b : Point→ℝ) (l : ℝ)
    (hF : c * (∑ i∈F,(p i)^5) ≤ 1) :
    2*l*(∑ i∈F,b i*exp (t*rad c (p i))) + ((∑ i∈F,b i)-l)^2 ≤
      form F b (gram c t) + l^2*branch c t := by
  have res (i : Point) :
      2*l*b i*rem c t (p i) ≤ diag c t (p i)*(b i)^2 + l^2*t^3*(correction c t)^2*(p i)^5 := by
    obtain ⟨hs,hs'⟩ := p_bounds i
    obtain ⟨r,r'⟩ := rem_bounds hc ht hs (show p i≤1 by linarith)
    have d := mul_le_mul_of_nonneg_right (diag_bound hc ht hs hs') (sq_nonneg (b i))
    by_cases h : 0≤l*b i
    · have S := mul_nonneg (mul_nonneg ht hs) (sq_nonneg (b i-l*t*correction c t*(p i)^2))
      nlinarith only [d,S,mul_le_mul_of_nonneg_left r' h]
    · have X := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) r
      nlinarith only [X,d,show 0≤t*p i*(b i)^2+l^2*t^3*(correction c t)^2*(p i)^5 by positivity]
  have sumRes := Finset.sum_le_sum (s:=F) (fun i _ => res i)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at sumRes
  have D := mul_le_mul_of_nonneg_left hF (show 0≤l^2*t^3*c*(1+c)^2*exp (t*(1+c))^2 by positivity)
  have P := series_bound F b p c l ht
  have E : (∑ i∈F,2*l*b i*rem c t (p i)) =
      2*l*(∑ i∈F,b i*exp (t*rad c (p i))) - 2*l*(∑ i∈F,b i*exp (t*p i)) - 2*l*t*c*moment F b p 2 := by
    simp only [moment,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold rem
    ring
  rw [E] at sumRes
  rw [gram_form,branch,show 2*t*(1+c)=t*(1+c)+t*(1+c) by ring,Real.exp_add]
  unfold correction at sumRes
  nlinarith only [D,sumRes,P]
theorem signed_sample {c t : ℝ} (hc : 0≤c) (ht : 0≤t) (F : Finset Point) (b : Point→ℝ) (l : ℝ) :
    2*l*(∑ i∈F,b i*exp (t*rad c (p i))) + ((∑ i∈F,b i)-l)^2 ≤ form F b (gram c t)+l^2*sampleUpper F c t := by
  have res (i : Point) :
      2*l*b i*(exp (t*rad c (p i))-1) ≤ diag c t (p i)*(b i)^2+l^2*t*(factor c t)^2*p i := by
    let h := p i
    have hs : 0≤h := (p_bounds i).1
    have hs' : h≤1 := by linarith [(p_bounds i).2,show h=p i by rfl]
    have hr : 0≤rad c h := by unfold rad; positivity
    have z := exp_tail (mul_nonneg ht hr) 1
    norm_num [Finset.sum_range_succ] at z
    have H : t*rad c h ≤ t*h*(1+c) := by
      unfold rad; nlinarith [(mul_nonneg (mul_nonneg (mul_nonneg ht hc) hs) (sub_nonneg.mpr hs'))]
    have H' : t*rad c h ≤ t*(1+c) := by nlinarith [mul_nonneg (mul_nonneg ht (show 0≤1+c by linarith)) (sub_nonneg.mpr hs')]
    have lim : exp (t*rad c h)-1 ≤ t*h*factor c t := by
      have e := mul_le_mul H (Real.exp_le_exp.mpr H') (Real.exp_pos _).le (by positivity)
      unfold factor; nlinarith only [z.2,e]
    have d := mul_le_mul_of_nonneg_right (diag_bound hc ht hs (p_bounds i).2) (sq_nonneg (b i))
    change 2*l*b i*(exp (t*rad c h)-1) ≤ diag c t h*(b i)^2+l^2*t*(factor c t)^2*h
    by_cases sign : 0≤l*b i
    · have sq := mul_nonneg (mul_nonneg ht hs) (sq_nonneg (b i-l*factor c t))
      nlinarith only [d,mul_le_mul_of_nonneg_left lim sign,sq]
    · have s := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge sign) (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg ht hr)))
      nlinarith only [s,d,show 0≤t*h*(b i)^2+l^2*t*(factor c t)^2*h by positivity]
  have R := Finset.sum_le_sum (s:=F) fun i _ => res i
  have P := quadratic_lower ht F b p
  have NN₁ : 0≤2*t*(moment F b p 1)^2 := by positivity
  have NN₂ : 0≤2*t^2*(moment F b p 2)^2 := by positivity
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,moment,pow_zero,mul_one] at R P
  have E : (∑ i∈F,2*l*b i*(exp (t*rad c (p i))-1)) =
      2*l*(∑ i∈F,b i*exp (t*rad c (p i)))-2*l*∑ i∈F,b i := by
    simp [Finset.mul_sum,←Finset.sum_sub_distrib,mul_sub,mul_assoc]
  rw [E] at R
  rw [gram_form,sampleUpper]
  change 0≤2*t*(∑ i∈F,b i*p i^1)^2 at NN₁
  change 0≤2*t^2*(∑ i∈F,b i*p i^2)^2 at NN₂
  nlinarith only [P,R,NN₁,NN₂]
end OnePointGap.Dyadic
