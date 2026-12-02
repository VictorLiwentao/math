module

public import SolvedProblems.PermutationSumWeights
public import SolvedProblems.AtomicGrowthScale

@[expose] public section

open Filter Finset
open scoped Topology

namespace PermutationLimit

/-- The polynomial part of the cited grid bound can be absorbed uniformly
in a sufficiently large integer width, with two powers of n to spare. -/
theorem choose_weight_scale :
    ∃ w : ℕ, 4105 ≤ w ∧
      ∀ q : ℕ → ℕ, (∀ n, 0<n → q n ≤ 512*8^n*n^2*(n+2).choose 2*(w+513)^(n-1)) →
        ∀ n, 0<n → (q n:ℝ) ≤ weight (17*(w:ℝ)/2) n /16384 := by
  let t : ℝ := 97/100
  obtain ⟨M,hM⟩ := (tendsto_pow_const_mul_const_pow_of_lt_one 6 (by norm_num [t] : 0≤t)
    (by norm_num [t] : t<1)).bddAbove_range
  obtain ⟨w,hw⟩ := exists_nat_gt (max 30000 (4608*16384*M))
  have wbig : (30000:ℝ)<w := (le_max_left ..).trans_lt hw
  have coeff : 4608*16384*M < (w:ℝ) := (le_max_right ..).trans_lt hw
  refine ⟨w,by exact_mod_cast (show (4105:ℝ)≤w by linarith),?_⟩
  intro q hq n pos
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  let n := k+1
  let L := 17*(w:ℝ)/2
  have hL : 0<L := by dsimp [L]; positivity
  have hbase : 8*((w:ℝ)+513) ≤ t*L := by dsimp [t,L]; linarith
  have hn : 1≤(n:ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  have hcast : (q n:ℝ) ≤ 512*(8:ℝ)^n*(n:ℝ)^2*((n+2).choose 2:ℕ)*((w:ℝ)+513)^k := by
    have hh := hq n (by dsimp [n]; omega)
    have hk : n-1=k := by simp [n]
    rw [hk] at hh
    exact_mod_cast hh
  have hbin : (((n+2).choose 2:ℕ):ℝ) ≤ 9*(n:ℝ)^2 := by
    have hc : (((n+2).choose 2:ℕ):ℝ) ≤ ((n:ℝ)+2)^2 := by exact_mod_cast Nat.choose_le_pow (n+2) 2
    nlinarith only [hc,hn,sq_nonneg ((n:ℝ)-1)]
  have hmajor : (q n:ℝ)*((w:ℝ)+513) ≤ 4608*(n:ℝ)^4*(8*((w:ℝ)+513))^n := by
    have hx := mul_le_mul_of_nonneg_right hcast (by positivity : 0≤(w:ℝ)+513)
    have hy := mul_le_mul_of_nonneg_left hbin (by positivity : 0≤512*(8:ℝ)^n*(n:ℝ)^2*((w:ℝ)+513)^n)
    rw [mul_pow]
    rw [show ((w:ℝ)+513)^n = ((w:ℝ)+513)^k*((w:ℝ)+513) from pow_succ ..] at hy ⊢
    nlinarith only [hx,hy]
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 8*((w:ℝ)+513)) hbase n
  have hbd : (n:ℝ)^6*t^n ≤ M := hM ⟨n,rfl⟩
  have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : 0≤4608*(n:ℝ)^4)
  have h1 := mul_le_mul_of_nonneg_right (hmajor.trans hmul) (by positivity : 0≤(n:ℝ)^2)
  rw [mul_pow] at h1
  have hm' := mul_le_mul_of_nonneg_right hbd (pow_nonneg hL.le n)
  have hc' := mul_le_mul_of_nonneg_right (show 4608*M ≤ ((w:ℝ)+513)/16384 by linarith) (pow_nonneg hL.le n)
  change (q n:ℝ) ≤ (L^n/(n:ℝ)^2)/16384
  apply (le_div_iff₀ (by norm_num)).mpr
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right (a:=(w:ℝ)+513) _ (by positivity)
  nlinarith only [h1,hm',hc']

end PermutationLimit
