module

public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Order
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section
namespace TukeyTesting
open Filter Set Topology
abbrev Bits := ℕ → Bool
def infinitelyActive (x : Bits) : Prop := ∀ k, ∃ n ≥ k, x n = true
def tailFill (x : Bits) (b : Bool) (k : ℕ) : Bits := fun i => if i<k then x i else b
theorem tailFill_tendsto (x : Bits) (b : Bool) : Tendsto (tailFill x b) atTop (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop i] with k hk
  simp [tailFill,hk]

theorem active_tail (x : Bits) (k : ℕ) : infinitelyActive (tailFill x true k) := by
  intro n
  exact ⟨max n k,le_max_left ..,by simp [tailFill,not_lt.mpr (le_max_right n k)]⟩

theorem inactive_tail (x : Bits) (k : ℕ) : ¬infinitelyActive (tailFill x false k) := by
  intro h
  obtain ⟨n,hn,ha⟩ := h k
  simp [tailFill,not_lt.mpr hn] at ha

/-- Pointwise consistent continuous acceptance probabilities cannot distinguish finite
from infinite active tails. The parameter space has its ordinary product topology. -/
theorem no_consistent (F : ℕ → Bits → ℝ) (hc : ∀ n,Continuous (F n)) :
    ¬ ((∀ x,infinitelyActive x → Tendsto (fun n => F n x) atTop (𝓝 1)) ∧
       (∀ x,¬infinitelyActive x → Tendsto (fun n => F n x) atTop (𝓝 0))) := by
  rintro ⟨yes,no⟩
  let C (i : Bool × ℕ) : Set Bits := if i.1 then ⋂ n ≥ i.2,{x | (2/3:ℝ) ≤ F n x}
    else ⋂ n ≥ i.2,{x | F n x ≤ (1/3:ℝ)}
  have closed (i) : IsClosed (C i) := by
    rcases i with ⟨b,k⟩
    cases b <;> simp only [C,Bool.false_eq_true,if_false,if_true] <;>
      exact isClosed_iInter fun n => isClosed_iInter fun _ => by
        first | exact isClosed_le continuous_const (hc n) | exact isClosed_le (hc n) continuous_const
  have cover : ⋃ i,C i = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases h : infinitelyActive x
    · obtain ⟨k,hk⟩ := eventually_atTop.mp ((yes x h).eventually (eventually_ge_nhds (show (2/3:ℝ)<1 by norm_num)))
      exact mem_iUnion.mpr ⟨(true,k),by simpa [C] using hk⟩
    · have e := (no x h).eventually (eventually_le_nhds (show (0:ℝ)<1/3 by norm_num))
      obtain ⟨k,hk⟩ := eventually_atTop.mp e
      exact mem_iUnion.mpr ⟨(false,k),by simpa [C] using hk⟩
  obtain ⟨⟨b,k⟩,x,hx⟩ := nonempty_interior_of_iUnion_of_closed closed cover
  obtain ⟨m,hm⟩ := ((tailFill_tendsto x (!b)).eventually (isOpen_interior.mem_nhds hx)).exists
  have hy := interior_subset hm
  cases b
  · have eq := yes _ (active_tail x m)
    have hi : ∀ n≥k,F n (tailFill x true m) ≤ 1/3 := by simpa [C] using hy
    have e := eq.eventually (eventually_gt_nhds (show (1/3:ℝ)<1 by norm_num))
    obtain ⟨n,hn,lt⟩ := ((eventually_ge_atTop k).and e).exists
    exact (hi n hn).not_gt lt
  · have eq := no _ (inactive_tail x m)
    have lo : ∀ n≥k,2/3 ≤ F n (tailFill x false m) := by simpa [C] using hy
    have e := eq.eventually (eventually_lt_nhds (show (0:ℝ)<2/3 by norm_num))
    obtain ⟨n,hn,lt⟩ := ((eventually_ge_atTop k).and e).exists
    exact (lo n hn).not_gt lt
end TukeyTesting
