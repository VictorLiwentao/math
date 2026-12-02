module

public import SolvedProblems.TestingDepthGaussian

@[expose] public section
noncomputable section
namespace TukeyTesting
open Set Filter MeasureTheory Topology
def left : Direction := ⟨(-1,0),by norm_num⟩
def tilt (e : ℝ) : Direction :=
  ⟨(-1/Real.sqrt (1+e^2),e/Real.sqrt (1+e^2)),by
    have h : 0 < 1+e^2 := by positivity
    dsimp; rw [div_pow,div_pow,←add_div,Real.sq_sqrt h.le]; norm_num [h.ne']⟩
theorem tilt_ne_left {e : ℝ} (h : 0<e) : tilt e≠left := by
  intro eq
  have z := congrArg (fun u : Direction => u.val.2) eq
  change e/Real.sqrt (1+e^2)=0 at z
  have : 0<e/Real.sqrt (1+e^2) := by positivity
  linarith

theorem coordinates (u : Direction) : |u.val.1|≤1 ∧ |u.val.2|≤1 := by
  have eq := u.property
  constructor <;> apply abs_le.mpr <;> constructor <;> nlinarith [sq_nonneg u.val.1,sq_nonneg u.val.2]

theorem fixed_support {z : Plane} (h : 0<fixed z) : 1/2 < z.1 ∧ z.2<2 := by
  have s := bump_support (c:=(1,0)) (by norm_num : (0:ℝ)<1/2) h
  dsimp at s
  simp only [sub_zero] at s
  constructor <;> linarith [neg_abs_le (z.1-1),abs_nonneg z.2,le_abs_self z.2,abs_nonneg (z.1-1)]

theorem active_support {p : Bits} {n : ℕ} {z : Plane} (h : 0<term p n z) :
    p n=true ∧ scale n/2<z.1 ∧ z.2<2 := by
  unfold term at h
  split at h
  next hp =>
    refine ⟨hp,?_⟩
    have v := pos_of_mul_pos_right h (scale_pos _).le
    unfold pair at v
    have hcase : 0<bump (scale n,1) (scale n/2) z ∨ 0<bump (scale n,-1) (scale n/2) z := by
      by_contra! neg; linarith [neg.1,neg.2]
    rcases hcase with h|h
    all_goals
      have s := bump_support (half_pos (scale_pos n)) h
      dsimp at s
      constructor <;> linarith [neg_abs_le (z.1-scale n),abs_nonneg (z.1-scale n),
        abs_nonneg (z.2-1),abs_nonneg (z.2- -1),le_abs_self (z.2-1),le_abs_self (z.2- -1),scale_le_one n]
  next _ => exact (lt_irrefl _ h).elim

theorem left_factor (p : Bits) {z : Plane} (hz : z∈half left 0) : densityFactor p z=1 := by
  have x : z.1≤0 := by simpa [half,dot,left] using hz
  have f : fixed z=0 := le_antisymm (le_of_not_gt fun h => by linarith [(fixed_support h).1]) (bump_bounds (1,0) z (by norm_num : (0:ℝ)≤1/2)).1
  have t (n : ℕ) : term p n z=0 := by
    apply le_antisymm _ (term_bounds ..).1
    exact le_of_not_gt fun h => by linarith [(active_support h).2.1,scale_pos n]
  simp [densityFactor,f,t]

theorem finite_second {p : Bits} (inactive : ¬infinitelyActive p) :
    ∃ u : Direction,u≠left ∧ ∀ z∈half u 0,densityFactor p z=1 := by
  unfold infinitelyActive at inactive; push_neg at inactive
  obtain ⟨k,hk⟩ := inactive
  let e := scale k/8
  have he : 0<e := by exact div_pos (scale_pos k) (by norm_num)
  refine ⟨tilt e,tilt_ne_left he,?_⟩
  intro z hz
  have signed : z.1≤e*z.2 := by
    change 0≤-1/Real.sqrt (1+e^2)*z.1+(e/Real.sqrt (1+e^2))*z.2 at hz
    have hd : 0<Real.sqrt (1+e^2) := by positivity
    field_simp [hd.ne'] at hz
    linarith
  have excl (x : scale k/2≤z.1) (y : z.2<2) : False := by
    have h := mul_lt_mul_of_pos_left y he
    dsimp [e] at h signed; linarith [scale_pos k]
  have f : fixed z=0 := by
    apply le_antisymm _ (bump_bounds (1,0) z (by norm_num : (0:ℝ)≤1/2)).1
    exact le_of_not_gt fun h => excl (by linarith [(fixed_support h).1,scale_le_one k]) (fixed_support h).2
  have t (n : ℕ) : term p n z=0 := by
    apply le_antisymm _ (term_bounds ..).1
    apply le_of_not_gt; intro h
    obtain ⟨on,x,y⟩ := active_support h
    have nk : n<k := by
      by_contra! hn
      have hfalse := hk n hn
      simp_all
    have le : scale k≤scale n := pow_le_pow_of_le_one (by norm_num) (by norm_num) nk.le
    exact excl (by linarith) y
  simp [densityFactor,f,t]

theorem factor_ge_fixed (p : Bits) (z : Plane) : 1+fixed z≤densityFactor p z :=
  le_add_of_nonneg_right (tsum_nonneg fun n => (term_bounds p n z).1)

theorem right_capture (p : Bits) (u : Direction) (hx : 0≤u.val.1) :
    ∃ z : Plane, 0<dot u z ∧ 1<densityFactor p z := by
  let z : Plane := (1,u.val.2/4)
  have c := (coordinates u).2
  have eq := u.property
  refine ⟨z,?_,?_⟩
  · change 0<u.val.1*1+u.val.2*(u.val.2/4)
    by_cases h : u.val.1=0
    · nlinarith
    · nlinarith [sq_nonneg u.val.2,lt_of_le_of_ne hx (Ne.symm h)]
  · apply lt_of_lt_of_le _ (factor_ge_fixed p z)
    have h : 0<fixed z := by
      unfold fixed bump
      apply lt_max_of_lt_right
      dsimp [z]; rw [sub_self,abs_zero,zero_add,sub_zero,abs_div]
      norm_num; linarith
    linarith

theorem infinite_capture {p : Bits} (active : infinitelyActive p) {u : Direction} (hu : u≠left) :
    ∃ z : Plane, 0<dot u z ∧ 1<densityFactor p z := by
  by_cases right : 0≤u.val.1
  · exact right_capture p u right
  have ny : u.val.2≠0 := by
    intro hy; apply hu; apply Subtype.ext; apply Prod.ext
    · have eq := u.property; change u.val.1 = -1; nlinarith
    · exact hy
  have tend : Tendsto scale atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨k,hk⟩ := eventually_atTop.mp (tend.eventually (eventually_lt_nhds (abs_pos.mpr ny)))
  obtain ⟨n,hn,on⟩ := active k
  let y : ℝ := if 0<u.val.2 then 1 else -1
  let z : Plane := (scale n,y)
  have val : u.val.2*y=|u.val.2| := by
    dsimp [y]; split <;> rename_i h
    · simp [abs_of_pos h]
    · simp [abs_of_nonpos (le_of_not_gt h)]
  have first := (abs_le.mp (coordinates u).1).1
  refine ⟨z,?_,?_⟩
  · change 0<u.val.1*scale n+u.val.2*y
    rw [val]; nlinarith [hk n hn,mul_le_mul_of_nonneg_right first (scale_pos n).le]
  · have hp : 0<pair n z := by
      unfold pair
      dsimp [z,y]
      split
      · rw [bump_center]; linarith [(bump_bounds (scale n,-1) (scale n,1) (half_pos (scale_pos n)).le).1]
      · rw [bump_center]; linarith [(bump_bounds (scale n,1) (scale n,-1) (half_pos (scale_pos n)).le).1]
    have termpos : 0<term p n z := by simpa [term,on] using mul_pos (scale_pos n) hp
    have bound := (term_sum p z).le_tsum n (fun i _ => (term_bounds p i z).1)
    have f : 0≤fixed z := (bump_bounds _ _ (by norm_num : (0:ℝ)≤1/2)).1
    unfold densityFactor; linarith

end TukeyTesting
