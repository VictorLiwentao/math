module
public import SolvedProblems.BallBorellApproximation
public import Mathlib.Analysis.SpecificLimits.Basic
@[expose] public section
noncomputable section
namespace SharpBallBody
open Set MeasureTheory Real Filter Metric
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E] [BorelSpace E]
  [IsFiniteMeasureOnCompacts (volume : Measure E)]

def boxIntegralBound (Q : Set E) (B b u v : ℝ) := ∀ f g h : E→ℝ,
  Continuous f → Continuous g → Continuous h → (∀ x,0<f x) → (∀ x,0<g x) → (∀ x,0<h x) →
  (∀ x∈Q,∀ y∈Q,negativeMean B u v (f x) (g y)≤h (u • x+v • y)) →
  negativeMean b u v (∫ x in Q,f x) (∫ x in Q,g x)≤∫ x in Q,h x

theorem compact_weighted_mean {Q A D C : Set E} (cq : IsCompact Q) (ca : IsCompact A) (cd : IsCompact D)
    (cc : IsCompact C) (aq : A⊆Q) (dq : D⊆Q) (cq' : C⊆Q) {B b u v : ℝ} (bp : 0<B) (bn : 0≤b)
    (hu : 0<u) (hv : 0<v) (uv : u+v=1) (I : boxIntegralBound Q B b u v)
    (w : E→ℝ) (cw : Continuous w) (wp : ∀ x,0<w x)
    (conc : ∀ x y,negativeMean B u v (w x) (w y)≤w (u • x+v • y))
    (ma : 0<∫ x in A,w x) (md : 0<∫ x in D,w x) (mix : ∀ x∈A,∀ y∈D,u • x+v • y∈C) :
    negativeMean b u v (∫ x in A,w x) (∫ x in D,w x)≤∫ x in C,w x := by
  have ha : A.Nonempty := nonempty_iff_ne_empty.mpr (fun eq => by simp [eq] at ma)
  have hd : D.Nonempty := nonempty_iff_ne_empty.mpr (fun eq => by simp [eq] at md)
  have hc : C.Nonempty := ⟨_,mix _ ha.choose_spec _ hd.choose_spec⟩
  let T : ℝ := 1+u^(-B)+v^(-B)
  have tp : 0<T := by dsimp [T];positivity
  let ε (n : ℕ) := 1/((n:ℝ)+1)
  have ep (n) : 0<ε n := by dsimp [ε];positivity
  have lim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have low {S : Set E} (cs : IsCompact S) (sq : S⊆Q) (n : ℕ) :
      (∫ x in S,w x) ≤ ∫ x in Q,paddedInput w S (ε n) x := by
    let f := paddedInput w S (ε n)
    have cf : Continuous f := continuous_const.max (cw.mul (cut_cont S _))
    have i := cf.continuousOn.integrableOn_compact (μ:=volume) cq
    have p (x) : 0≤f x := (ep n).le.trans (le_max_left ..)
    have m := setIntegral_mono_on (μ:=volume) (s:=S) (cw.continuousOn.integrableOn_compact cs) (i.mono_set sq) cs.measurableSet
      (fun x hx => by change w x≤max _ (w x*cutNear S (ε n) x);rw [cut_mem (ep n) hx,mul_one];exact le_max_right ..)
    exact m.trans (setIntegral_mono_set i (.of_forall p) (.of_forall sq))
  let H (n : ℕ) := paddedOutput w C (ε n) T
  have cH (n) : Continuous (H n) := (cw.mul (cut_cont C _)).add continuous_const
  have pH (n x) : 0<H n x := add_pos_of_nonneg_of_pos (mul_nonneg (wp x).le (cut_bounds ..).1) (mul_pos (ep n) tp)
  have est (n) : negativeMean b u v (∫ x in A,w x) (∫ x in D,w x)≤∫ x in Q,H n x := by
    refine (mean_mono bn hu hv ma md (low ca aq n) (low cd dq n)).trans ?_
    apply I (paddedInput w A (ε n)) (paddedInput w D (ε n)) (H n)
      (continuous_const.max (cw.mul (cut_cont ..))) (continuous_const.max (cw.mul (cut_cont ..))) (cH _) (fun _ => (ep n).trans_le (le_max_left ..)) (fun _ => (ep n).trans_le (le_max_left ..)) (pH _)
    exact fun x _ y _ => padded_cross bp hu hv uv (ep n) ha hd mix wp conc x y
  have limit : Tendsto (fun n => ∫ x in Q,H n x) atTop (𝓝 (∫ x in Q,C.indicator w x)) := by
    apply tendsto_integral_of_dominated_convergence (fun x : E => w x+T)
    · exact fun n => (cH n).aestronglyMeasurable
    · exact (cw.add continuous_const).continuousOn.integrableOn_compact cq
    · intro n;apply ae_of_all;intro x
      rw [Real.norm_of_nonneg (pH n x).le]
      have small : ε n≤1 := by dsimp [ε];apply (div_le_one (by positivity)).mpr;linarith [Nat.cast_nonneg (α:=ℝ) n]
      exact add_le_add (mul_le_of_le_one_right (wp _).le (cut_bounds ..).2) (mul_le_of_le_one_left tp.le small)
    · apply ae_of_all;intro x
      have point : Tendsto (fun n => cutNear C (2*ε n) x) atTop (𝓝 (C.indicator (fun _ => (1:ℝ)) x)) := by
        by_cases hx : x∈C
        · rw [Set.indicator_of_mem hx]
          exact tendsto_const_nhds.congr (fun n => (cut_mem (show 0<2*ε n by positivity) hx).symm)
        · rw [Set.indicator_of_notMem hx]
          apply tendsto_const_nhds.congr'
          have near := (lim.const_mul 4).eventually_lt_const (by simpa using (cc.isClosed.notMem_iff_infDist_pos hc).mp hx)
          filter_upwards [near] with n hn
          exact (cut_zero (show 0<2*ε n by positivity) (by linarith)).symm
      have res := (point.const_mul (w x)).add (lim.mul_const T)
      by_cases mem : x∈C <;> simpa [H,paddedOutput,mem] using res
  have eq : (∫ x in Q,C.indicator w x)=∫ x in C,w x := by rw [setIntegral_indicator cc.measurableSet,inter_eq_right.mpr cq']
  rw [←eq]
  exact ge_of_tendsto limit (Eventually.of_forall est)
end SharpBallBody
