module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace SchattenEdge
open Filter Topology Real Finset

/-- The manuscript's logarithmic exponential sum for the two spectral edges.
The indexing type may in particular be the disjoint union of two copies of ℕ. -/
def value {ι : Type*} (A : ι → ℝ) (L : ℝ) :=
  (2/L)*Real.log (∑' i,Real.exp (L*A i/2))

def centeredSum {ι : Type*} (A : ι → ℝ) (top L : ℝ) :=
  ∑' i,Real.exp (L*(A i-top)/2)

theorem supercritical_bound {ι : Type*} (A : ι → ℝ) (m : ι) {L q : ℝ}
    (maximal : ∀i,A i≤A m) (hq : 0<q) (order : q≤L)
    (finite : Summable (fun i=>Real.exp (q*A i/2))) :
    0≤value A L-A m ∧ value A L-A m≤(2/L)*Real.log (centeredSum A (A m) q) := by
  have lp:=hq.trans_le order
  let c (s : ℝ) (i : ι):=Real.exp (s*(A i-A m)/2)
  have base : Summable (c q):=by
    apply (finite.mul_left (Real.exp (-(q*A m/2)))).congr
    intro i;dsimp [c];rw [←Real.exp_add];congr 1;ring
  have small (i:ι) : c L i≤c q i:=by
    apply Real.exp_le_exp.mpr
    linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr order) (sub_nonpos.mpr (maximal i))]
  have summ : Summable (c L):=Summable.of_nonneg_of_le (fun i=>(Real.exp_pos _).le) small base
  have one : 1≤∑' i,c L i:=by simpa [c] using summ.le_tsum m (fun j _=>(Real.exp_pos _).le)
  have ub:=summ.tsum_le_tsum small base
  have pos : 0<∑' i,c L i:=lt_of_lt_of_le zero_lt_one one
  have eq : (∑' i,Real.exp (L*A i/2))=Real.exp (L*A m/2)*(∑' i,c L i):=by
    rw [←tsum_mul_left]
    apply tsum_congr;intro i;dsimp [c];rw [←Real.exp_add];congr 1;ring
  have e : value A L-A m=(2/L)*Real.log (∑' i,c L i):=by
    rw [value,eq,Real.log_mul (Real.exp_pos _).ne' pos.ne',Real.log_exp]
    field_simp;ring
  rw [e]
  exact ⟨mul_nonneg (by positivity) (Real.log_nonneg one),
    mul_le_mul_of_nonneg_left (Real.log_le_log pos ub) (by positivity)⟩

/-- At a supercritical inverse temperature the log-sum-exp of any two
summable edge configurations tends to their largest point. -/
theorem supercritical_limit {ι : Type*} (A : ι → ℝ) (m : ι) (maximal : ∀i,A i≤A m)
    {q : ℝ} (hq : 0<q) (finite : Summable (fun i=>Real.exp (q*A i/2))) :
    Tendsto (value A) atTop (𝓝 (A m)) := by
  have small : Tendsto (fun L:ℝ=>value A L-A m) atTop (𝓝 0):=by
    apply squeeze_zero' _ _ (show Tendsto (fun L:ℝ=>(2/L)*Real.log (centeredSum A (A m) q)) atTop (𝓝 0) by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.const_mul (2:ℝ)).mul_const (Real.log (centeredSum A (A m) q)))
    · filter_upwards [eventually_ge_atTop q] with L hL using (supercritical_bound A m maximal hq hL finite).1
    · filter_upwards [eventually_ge_atTop q] with L hL using (supercritical_bound A m maximal hq hL finite).2
  simpa using small.add_const (A m)

/-- Critical spectral weight at edge coordinate A for any divergent scale b
and real exponents p whose ratio to b tends to λ. -/
theorem critical_weight (A : ℝ) {b p : ℕ→ℝ} {lam : ℝ} (scale : Tendsto b atTop atTop)
    (ratio : Tendsto (fun n=>p n/b n) atTop (𝓝 lam)) :
    Tendsto (fun n=>(1+(A/2)/b n)^p n) atTop (𝓝 (Real.exp (lam*(A/2)))) := by
  have lg:= (Real.tendsto_mul_log_one_add_div_atTop (A/2)).comp scale
  have e := Real.continuous_exp.continuousAt.tendsto.comp (ratio.mul lg)
  apply e.congr'
  filter_upwards [scale.eventually_gt_atTop (|A|+1)] with n hn
  have hb : 0<b n:=by linarith [abs_nonneg A]
  have hpos : 0<1+(A/2)/b n:=by
    rw [←neg_lt_iff_pos_add',lt_div_iff₀ hb]
    linarith [neg_abs_le A,abs_nonneg A]
  change Real.exp ((p n / b n) * (b n * Real.log (1 + A / 2 / b n)))=(1+(A/2)/b n)^p n
  rw [Real.rpow_def_of_pos hpos]
  apply congrArg Real.exp
  field_simp <;> ring

/-- Negative edge coordinates beyond a cutoff contribute exponentially
little compared with the half-order trace. -/
theorem negative_tail {ι : Type*} (s : Finset ι) (r : ι→ℝ) {p L b : ℝ}
    (hp : 0≤p) (hb : 0<b) (hr : ∀i∈s,0≤r i)
    (edge : ∀i∈s,r i≤1-L/(2*b)) :
    ∑i∈s,(r i)^p ≤ Real.exp (-(p*L/(4*b))) * ∑i∈s,(r i)^(p/2) := by
  rw [Finset.mul_sum]
  apply sum_le_sum;intro i hi
  have h:=hr i hi
  have up : r i≤Real.exp (-(L/(2*b))):=by linarith [edge i hi,Real.add_one_le_exp (-(L/(2*b)))]
  have pow:=Real.rpow_le_rpow h up (show 0≤p/2 by positivity)
  rw [←Real.exp_mul] at pow
  have eq : -(L/(2*b))*(p/2)= -(p*L/(4*b)):=by ring
  rw [eq] at pow
  by_cases zero : r i=0
  · by_cases pz : p=0
    · simp [pz]
    · rw [zero,Real.zero_rpow pz]; positivity
  · rw [show p=p/2+p/2 by ring,Real.rpow_add (lt_of_le_of_ne h (Ne.symm zero))]
    convert mul_le_mul_of_nonneg_right pow (Real.rpow_nonneg h (p/2)) using 1 <;> ring_nf

end SchattenEdge

noncomputable section
namespace SchattenEdge
open Real Filter Topology

/-- The logarithmic partition value is decreasing in inverse temperature,
also for an infinite edge configuration with a finite exponential trace. -/
theorem value_antitone {ι : Type*} [Nonempty ι] (A : ι→ℝ) {s t : ℝ} (hs : 0<s) (st : s≤t)
    (finite : Summable (fun i=>Real.exp (s*A i/2))) : value A t≤value A s := by
  let Z:=∑' i,Real.exp (s*A i/2)
  let v:=value A s
  have ht:=hs.trans_le st
  have leZ (i:ι) : Real.exp (s*A i/2)≤Z:=finite.le_tsum i (fun j _=>(Real.exp_pos _).le)
  have zp : 0<Z:=(Real.exp_pos _).trans_le (leZ (Classical.choice (inferInstance : Nonempty ι)))
  have ident : s*v/2=Real.log Z:=by dsimp [v,value,Z];field_simp
  have cap (i:ι) : A i≤v:=by
    have z:=Real.log_le_log (Real.exp_pos _) (leZ i)
    rw [Real.log_exp,←ident] at z
    by_contra h; have m:=mul_pos hs (sub_pos.mpr (lt_of_not_ge h)); nlinarith
  let C:=Real.exp ((t-s)*v/2)
  have cp : 0<C:=Real.exp_pos _
  have upper (i:ι) : Real.exp (t*A i/2)≤C*Real.exp (s*A i/2):=by
    dsimp [C];rw [←Real.exp_add];apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr st) (sub_nonneg.mpr (cap i))]
  have major:=finite.mul_left C
  have small:=Summable.of_nonneg_of_le (fun i=>(Real.exp_pos (t*A i/2)).le) upper major
  have bound:=small.tsum_le_tsum upper major
  rw [tsum_mul_left] at bound
  have pos : 0<∑' i,Real.exp (t*A i/2):=(Real.exp_pos _).trans_le
    (small.le_tsum (Classical.choice (inferInstance : Nonempty ι)) (fun j _=>(Real.exp_pos _).le))
  have lb:=Real.log_le_log pos bound
  change Real.log (∑' i,Real.exp (t*A i/2))≤Real.log (C*Z) at lb
  rw [Real.log_mul cp.ne' zp.ne',show Real.log C=(t-s)*v/2 by exact Real.log_exp _,←ident] at lb
  change (2/t)*Real.log (∑' i,Real.exp (t*A i/2))≤v
  rw [div_mul_eq_mul_div,div_le_iff₀ ht]
  linarith

end SchattenEdge
end
