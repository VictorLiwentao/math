module

public import SolvedProblems.RenyiPowerTilt

@[expose] public section
noncomputable section
namespace PowerTail
open MeasureTheory Real Set Metric Filter
open scoped Topology

def criticalConstant (n : ℕ) (a b ε : ℝ) :=
  refFactor n a b*(2:ℝ)^(-a)*((1/4:ℝ)^(n+1)*volume.real (ball (0 : Space n) 1))*(ε/4)^(exponent n a b)

theorem criticalConstant_pos (n : ℕ) {a b ε : ℝ} (ha : 0<a) (hb : 0<b) (hk : 0<exponent n a b) (he : 0<ε) :
    0<criticalConstant n a b ε := by
  have ballpos : 0<volume.real (ball (0 : Space n) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' (measure_ball_lt_top.ne)
  unfold criticalConstant;have:=refFactor_pos n ha hb hk;positivity

/-- At the critical exponent each geometric shell contributes a fixed positive mass. -/
theorem shell_lower (n : ℕ) {a b ε R : ℝ} (ha : 0<a) (hb : 0<b) (he : 0<ε) (hr : 1≤R) :
    criticalConstant n a b ε ≤ (reference n a b).real (ball (capCenter n (1/2) R) (capRadius (1/2) R)) *
      (ε/4*R)^(exponent n a b) := by
  let A:=ball (capCenter n (1/2) R) (capRadius (1/2) R)
  have rp : 0<R:=zero_lt_one.trans_le hr
  have pts (x) (hx:x∈A):=cap_points n (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1) rp x hx
  have lower:=(measure_reference_bounds ha hb (A:=A) measurableSet_ball (fun x hx=>(pts x hx).1)).1
  have hbR : 1≤R^b:=Real.one_le_rpow hr hb.le
  have profile_bound : (2:ℝ)^(-a)*R^(-a*b)≤profile a b R := by
    have h:=Real.rpow_le_rpow_of_nonpos (show 0<1+R^b by positivity) (show 1+R^b≤2*R^b by linarith) (neg_nonpos.mpr ha.le)
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg rp.le _),←Real.rpow_mul rp.le] at h
    simpa [profile,mul_comm b,neg_mul] using h
  have factor : 0≤refFactor n a b:=ENNReal.toReal_nonneg
  have m:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right profile_bound (measureReal_nonneg (μ:=volume) (s:=A))) factor
  have total:=mul_le_mul_of_nonneg_right (m.trans lower) (Real.rpow_nonneg (show 0≤ε/4*R by positivity) (exponent n a b))
  apply le_trans (le_of_eq ?_) total
  rw [show volume.real A=_ from cap_volume n (by norm_num : (1/2:ℝ)<1) rp,Real.mul_rpow (by positivity) rp.le]
  have cancel : R^(-a*b)*(R^(n+1)*R^(exponent n a b))=1 := by
    rw [←Real.rpow_natCast R (n+1),←Real.rpow_add rp,←Real.rpow_add rp]
    simp [exponent]
  unfold criticalConstant
  norm_num only [show ((1-(1/2:ℝ))/2)=(1/4:ℝ) by norm_num]
  linear_combination (norm:=ring_nf) -(refFactor n a b*2^(-a)*((1/4:ℝ)^(n+1)*volume.real (ball (0 : Space n) 1))*(ε/4)^(exponent n a b))*cancel

theorem shell_increment (n : ℕ) {a b ε g q l c R : ℝ} (ha : 0<a) (hb : 0<b) (hk : 0<exponent n a b)
    (he : 0<ε) (e1 : ε≤1) (hg : 0<g) (hq : 0<q) (eq : g*q=exponent n a b)
    (hr : 1≤R) (hl : l≤R) (hc : c≤R) :
    moment (reference n a b) (powerTilt l g ε c R) q+criticalConstant n a b ε ≤
    moment (reference n a b) (powerTilt l g ε c (4*R)) q := by
  let ν:=reference n a b
  letI : IsProbabilityMeasure ν:=reference_probability n ha hb hk
  let D:=4*R
  let A:=ball (capCenter n (1/2) D) (capRadius (1/2) D)
  let K:=(ε/4*D)^(exponent n a b)
  have dp : 0<D:=by change 0<4*R;linarith
  have big : 1≤D:=by dsimp [D];linarith
  have Aint : Integrable (A.indicator (fun _=>K)) ν:=(integrable_const K).indicator measurableSet_ball
  let f (r : ℝ) (x : Space n):=(powerTilt l g ε c r x)^q
  have ii (r : ℝ):Integrable (f r) ν := (powerTilt_stats (ν:=ν) l c r hg.le he.le e1).2.2 q hq.le
  have cmp (x : Space n) : f R x+A.indicator (fun _=>K) x≤f D x := by
    by_cases h:x∈A
    · obtain ⟨nr,co⟩:=cap_points n (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1) dp x h
      have high : R<coord x:=by dsimp [D] at co;linarith
      have old : x∉powerCap c R:=fun hx=>not_lt.mpr ((coord_le x).trans hx.1) high
      have new : x∈powerCap c D:=⟨nr,hc.trans high.le⟩
      simp only [f,powerTilt,indicator_of_mem h,indicator_of_notMem old,Real.zero_rpow hq.ne',zero_add,indicator_of_mem new]
      rw [powerBase,←Real.rpow_mul (by positivity),eq]
      apply Real.rpow_le_rpow (by dsimp [D];positivity) _ hk.le
      have diff : D/4≤coord x-l:=by dsimp [D] at co ⊢;linarith
      have z:=mul_le_mul_of_nonneg_left (diff.trans (le_max_left (coord x-l) 0)) he.le
      linarith
    · rw [indicator_of_notMem h,add_zero]
      by_cases o:x∈powerCap c R
      · have n':x∈powerCap c D:=⟨o.1.trans (by dsimp [D];linarith),o.2⟩
        simp [f,powerTilt,o,n']
      · change (powerTilt l g ε c R x)^q≤(powerTilt l g ε c D x)^q
        rw [show powerTilt l g ε c R x=0 from indicator_of_notMem o _,Real.zero_rpow hq.ne'];exact Real.rpow_nonneg (powerTilt_nn l g he.le c D x) _
  have m:=integral_mono ((ii R).add Aint) (ii D) cmp
  change (∫x,f R x+A.indicator (fun _=>K) x ∂ν)≤∫x,f D x ∂ν at m
  rw [integral_add (ii R) Aint,integral_indicator_const _ measurableSet_ball,smul_eq_mul] at m
  exact (add_le_add (le_refl _) (shell_lower n ha hb he big)).trans m

theorem high_power_cap (n : ℕ) {a b ε g q : ℝ} (ha : 0<a) (hb : 0<b) (hk : 0<exponent n a b)
    (he : 0<ε) (e1 : ε≤1) (hg : 0<g) (hq : 0<q) (eq : g*q=exponent n a b)
    (l c N T : ℝ) : ∃R : ℝ,N≤R ∧ T<moment (reference n a b) (powerTilt l g ε c R) q := by
  let B:=max N (max 1 (max l c))
  have Nle : N≤B:=le_max_left .. 
  have one : 1≤B:=(le_max_left ..).trans (le_max_right ..)
  have le_l : l≤B:=(le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have le_c : c≤B:=(le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  let R (j : ℕ):=(4:ℝ)^j*B
  have bound (j) : B≤R j:=by dsimp [R];exact le_mul_of_one_le_left (zero_le_one.trans one) (one_le_pow₀ (by norm_num))
  let K:=criticalConstant n a b ε
  have pos : 0<K:=criticalConstant_pos n ha hb hk he
  let M (j):=moment (reference n a b) (powerTilt l g ε c (R j)) q
  have inc (j : ℕ) : M j+K≤M (j+1) := by
    have h:=shell_increment n ha hb hk he e1 hg hq eq (one.trans (bound j)) (le_l.trans (bound j)) (le_c.trans (bound j))
    simpa [M,R,pow_succ,mul_assoc,mul_left_comm,mul_comm] using h
  have acc (j : ℕ) : M 0+j*K≤M j := by
    induction j with
    | zero=>simp
    | succ j ih=>have:=inc j;push_cast;linarith
  obtain ⟨j,hj⟩:=exists_nat_gt ((T-M 0)/K)
  exact ⟨R j,Nle.trans (bound j),by have z:=(div_lt_iff₀ pos).mp hj;linarith [acc j]⟩

end PowerTail
