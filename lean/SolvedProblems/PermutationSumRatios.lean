module

public import SolvedProblems.PermutationSumWeights
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

open Filter
open scoped Topology

namespace PermutationLimit

/-- Adjacent troughs force the consecutive ratios above 2/L, while peaks of
order L^n/n² preclude an eventual geometric upper bound of ratio 2L/3. -/
theorem ratios_no_limit {L : ℝ} (pos : 0<L) {a : ℕ → ℝ} (ap : ∀ n, 0<a n)
    {t : ℕ → ℕ} (ht : Tendsto t atTop atTop)
    (high : ∀ i, weight L (t i)/2048 ≤ a (t i))
    (low : ∀ i, a (t i+1) ≤ 3*weight L (t i+1)/16384) :
    ¬ ∃ x : ℝ, Tendsto (fun n => a n/a (n+1)) atTop (𝓝 x) := by
  rintro ⟨x,hx⟩
  have spike : ∀ᶠ i in atTop, 2/L ≤ a (t i)/a (t i+1) := by
    filter_upwards [ht.eventually_ge_atTop 1] with i ip
    let n := t i
    have pp : 0<(n:ℝ) := by exact_mod_cast ip
    have sh : weight L (n+1) ≤ L*weight L n := by
      unfold weight
      push_cast; rw [pow_succ]
      have hh : (n:ℝ)^2 ≤ ((n:ℝ)+1)^2 := by nlinarith
      calc _ ≤ (L^n*L)/(n:ℝ)^2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hh
           _ = _ := by ring
    have psh := mul_le_mul_of_nonneg_left (high i) pos.le
    have wp := mul_nonneg pos.le (weight_pos pos (show 0<n by omega)).le
    apply (div_le_div_iff₀ pos (ap _)).mpr
    change 2*a (n+1) ≤ a n*L
    have lower := low i
    change a (n+1) ≤ 3*weight L (n+1)/16384 at lower
    change L*(weight L n/2048) ≤ L*a n at psh
    linarith only [psh,lower,sh,wp]
  have xmin := ge_of_tendsto_of_frequently (hx.comp ht) spike.frequently
  let R := L*(2/3)
  have rp : 0<R := by dsimp [R]; positivity
  have below : 1/R < x := by
    apply lt_of_lt_of_le _ xmin
    dsimp [R]
    field_simp; linarith
  have ev := hx.eventually (eventually_gt_nhds below)
  obtain ⟨N,next⟩ := eventually_atTop.mp ev
  have step (n) (hn : N≤n) : a (n+1) ≤ a n*R := by
    have h := (div_lt_div_iff₀ rp (ap (n+1))).mp (next n hn)
    linarith
  have bnd (d) : a (N+d) ≤ a N*R^d := by
    induction d with
    | zero => simp
    | succ d ih =>
      exact (step (N+d) (by omega)).trans ((mul_le_mul_of_nonneg_right ih rp.le).trans_eq (by rw [pow_succ]; ring))
  let M := a N/R^N
  have mp : 0<M := div_pos (ap N) (pow_pos rp N)
  have global (n) (hn : N≤n) : a n ≤ M*R^n := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
    apply (bnd d).trans_eq
    dsimp [M]
    rw [pow_add]; field_simp
  have decay := ((tendsto_pow_const_mul_const_pow_of_lt_one 2 (by norm_num : (0:ℝ)≤2/3)
    (by norm_num : (2:ℝ)/3<1)).comp ht).const_mul (2048*M)
  rw [mul_zero] at decay
  obtain ⟨i,small,hn,ip⟩ := ((decay.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1))).and
    ((ht.eventually_ge_atTop N).and (ht.eventually_ge_atTop 1))).exists
  let n := t i
  have pp : 0<(n:ℝ) := by exact_mod_cast ip
  have hh := (high i).trans (global (t i) hn)
  change (L^n/(n:ℝ)^2)/2048 ≤ M*(L*(2/3))^n at hh
  rw [mul_pow] at hh
  have hg := (div_le_iff₀ (sq_pos_of_pos pp)).mp ((div_le_iff₀ (by norm_num)).mp hh)
  have gr : 1*L^n ≤ (2048*M*((n:ℝ)^2*(2/3)^n))*L^n := by linarith only [hg]
  exact (not_lt_of_ge ((mul_le_mul_iff_left₀ (pow_pos pos n)).mp gr)) small

end PermutationLimit
