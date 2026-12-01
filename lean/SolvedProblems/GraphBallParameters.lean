module

public import SolvedProblems.GraphBallSites

@[expose] public section
noncomputable section
namespace GraphBallShattering
open Filter Set Finset
open scoped ContDiff Topology

def cutoff : ContDiffBump (0 : Base) := ⟨2,3,by norm_num,by norm_num⟩
def translation (n : ℕ) (x : Base) : Out n := cutoff x • ones n

theorem translation_smooth (n : ℕ) : ContDiff ℝ ∞ (translation n) :=
  cutoff.contDiff.smul contDiff_const
theorem translation_compact (n : ℕ) : HasCompactSupport (translation n) :=
  cutoff.hasCompactSupport.smul_right (f':=fun _ => ones n)
theorem translation_value (n : ℕ) {x : Base} (h : ‖x‖ < 2) : translation n x = ones n := by
  have m : x ∈ Metric.closedBall (0:Base) cutoff.rIn := by
    simpa [Metric.mem_closedBall,cutoff] using h.le
  simp [translation,cutoff.one_of_mem_closedBall m]

/-- The common height is chosen before the interpolation neighborhoods. The second
parameter can then move every site within its own preassigned constant neighborhood. -/
theorem parameters (n k : ℕ) (hn : 0<n) {η δ : ℝ} (heta : 0<η) (hr : 0<δ) :
    ∃ t e : ℝ, ∃ f : Base → Out n, 0<t ∧ 0<e ∧ 0<pr n t e ∧ 0<cr n t e ∧
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ SmallCK f k η ∧
      (∀ u, f (moving n t e u) = t • ones n + e • labels n u) ∧
      ∀ S : Finset (Fin n), cr n t e + ‖t • ones n + e • signs S‖^2 < δ^2 := by
  classical
  obtain ⟨A,_,ha⟩ := derivative_bound (translation_smooth n) (translation_compact n) k
  obtain ⟨t,ht,ht₁,ht₂,ht₃⟩ := baseline n k (A:=A) hr heta
  have nn : 0 < (n:ℝ) := by exact_mod_cast hn
  have np : 0 < (n:ℝ)*t^2 := by positivity
  have pp : 0<pr n t 0 := by simp [pr]; linarith
  have cp : 0<cr n t 0 := by simpa [cr] using np
  have pu : pr n t 0<4 := by simp [pr]; linarith
  have cu : cr n t 0<4 := by simp [cr]; linarith
  obtain ⟨F,fs,fc,flat⟩ := plateaus (moving n t 0)
    (sites_inj n (Real.sqrt_pos.2 pp) (Real.sqrt_pos.2 cp)) (labels n)
  obtain ⟨B,_,hb⟩ := derivative_bound fs fc k
  have pC : Continuous (pr n t) := by unfold pr; fun_prop
  have cC : Continuous (cr n t) := by unfold cr; fun_prop
  have ckC : Continuous (fun e : ℝ => ((k:ℝ)+1)*(t*A+e*B)) := by fun_prop
  have ck0 : ((k:ℝ)+1)*(t*A+0*B)<η := by simpa using ht₃
  have vals : ∀ᶠ e in 𝓝 0, ∀ u, F (moving n t e u) = labels n u :=
    Filter.eventually_all.mpr fun u => (moving_cont n t u).continuousAt (flat u)
  have cent : ∀ᶠ e in 𝓝 0, ∀ S, cr n t e + ‖t • ones n + e • signs S‖^2 < δ^2 := by
    apply Filter.eventually_all.mpr
    intro S
    apply ((center_sq S t 0).tendsto 0).eventually_lt_const
    simp only [cr,mul_zero,zero_pow (by decide : 2≠0),add_zero,sub_zero,zero_smul,norm_smul,
      Real.norm_eq_abs,abs_of_pos ht,norm_ones,mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
    linarith
  have allOK : ∀ᶠ e in 𝓝 0, (0<pr n t e ∧ pr n t e<4) ∧ (0<cr n t e ∧ cr n t e<4) ∧
      ((k:ℝ)+1)*(t*A+e*B)<η ∧ (∀ u, F (moving n t e u) = labels n u) ∧
      ∀ S, cr n t e + ‖t • ones n + e • signs S‖^2 < δ^2 := by
    exact (((pC.tendsto 0).eventually_const_lt pp).and ((pC.tendsto 0).eventually_lt_const pu)).and
      ((((cC.tendsto 0).eventually_const_lt cp).and ((cC.tendsto 0).eventually_lt_const cu)).and
        (((ckC.tendsto 0).eventually_lt_const ck0).and (vals.and cent)))
  obtain ⟨e,he,⟨hp,hpu⟩,⟨hc,hcu⟩,hck,hF,hs⟩ := small_positive allOK
  refine ⟨t,e,fun x => t • translation n x + e • F x,ht,he,hp,hc,
    ((translation_smooth n).const_smul t).add (fs.const_smul e),
    ((translation_compact n).smul_left (f:=fun _ => t)).add (fc.smul_left (f:=fun _ => e)),
    small_combination (translation_smooth n) fs ht.le he.le ha hb hck,?_,hs⟩
  intro u
  have siteNorm : ‖moving n t e u‖<2 := by
    cases u with
    | inl i =>
      simp only [moving,sites,Sum.elim_inl,norm_smul,norm_U,Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _),mul_one]
      nlinarith [Real.sq_sqrt hp.le,Real.sqrt_nonneg (pr n t e)]
    | inr S =>
      simp only [moving,sites,Sum.elim_inr,norm_smul,norm_V,Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _),mul_one]
      nlinarith [Real.sq_sqrt hc.le,Real.sqrt_nonneg (cr n t e)]
  change t • translation n (moving n t e u) + e • F (moving n t e u) = _
  rw [translation_value n siteNorm,hF u]

end GraphBallShattering
