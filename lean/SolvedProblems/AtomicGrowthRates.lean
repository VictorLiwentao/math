module

public import SolvedProblems.AtomicInfinitePermutation
public import Mathlib.Topology.Instances.EReal.Lemmas

@[expose] public section
namespace AtomicGrowth
open Filter
open scoped Topology

/-- Extended lower and upper exponential growth rates are defined for
every class, including a class with unbounded roots. -/
noncomputable def lowerRate (C : Class) : EReal := liminf (fun n => (growth C n : EReal)) atTop
noncomputable def upperRate (C : Class) : EReal := limsup (fun n => (growth C n : EReal)) atTop

theorem rate_bounds {C L H} (ho : Oscillates C L H) :
    lowerRate C ≤ (L : EReal) ∧ (H : EReal) ≤ upperRate C := by
  constructor
  · apply (liminf_le_iff).2
    intro x hx
    obtain ⟨y,hy,hyx⟩ := EReal.exists_between_coe_real hx
    have e : 0 < y-L := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hy)
    refine ((ho (y-L) e).1).mono (fun n hn => ?_)
    exact (EReal.coe_lt_coe_iff.mpr (show growth C n < y by linarith)).trans hyx
  · apply (le_limsup_iff).2
    intro x hx
    obtain ⟨y,hxy,hy⟩ := EReal.exists_between_coe_real hx
    have e : 0 < H-y := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hy)
    refine ((ho (H-y) e).2).mono (fun n hn => ?_)
    exact hxy.trans (EReal.coe_lt_coe_iff.mpr (show y < growth C n by linarith))

/-- The recurrent class is determined by the grid classes themselves. -/
def recurrentClass (D : ℕ → Class) : Class := {u | ∃ᶠ h in atTop,u∈D h}

theorem recurrentClass_hereditary {D : ℕ → Class} (her : ∀ h≥4,Hereditary (D h)) :
    Hereditary (recurrentClass D) := by
  intro v hv u h
  exact (hv.and_eventually (eventually_ge_atTop 4)).mono (fun i hi => her i hi.2 _ hi.1 _ h)

/-- Under the cited Pantone–Vatter estimates, a single bijection of the
naturals realizes the paper's finite-stage direct sum. Its hereditary,
proper, atomic pattern class has lower growth at most 17w/2 and upper
growth at least 9w, so the two actual growth rates differ. -/
theorem infinite_atomic_growth_gap
    (D : ℕ → ℕ → Class)
    (her : ∀ w≥4105,∀ h≥4,Hereditary (D w h))
    (peaks : ∀ w : ℕ,4105≤w → ∀ h≥4,Tendsto (growth (D w h)) atTop (𝓝 (9*(w:ℝ))))
    (counts : ∀ w : ℕ,4105≤w → ∀ n,0<n → (level (recurrentClass (D w)) n).card ≤
      512*8^n*n^2*(n+2).choose 2*(w+513)^(n-1)) :
    ∃ (π : ℕ ≃ ℕ) (w : ℕ) (s : ℕ → List Word),
      4105≤w ∧ (∀ k,∀ b∈s k,IsPerm b) ∧
      (∀ k,(List.range (prefixWord s k).length).map π=prefixWord s k) ∧
      age π=jointClass s ∧ (∀ b∈age π,IsPerm b) ∧ Hereditary (age π) ∧ Atomic (age π) ∧
      (∃ u,IsPerm u ∧ u∉age π) ∧
      lowerRate (age π) ≤ ((17*(w:ℝ)/2 : ℝ) : EReal) ∧
      ((9*(w:ℝ) : ℝ) : EReal) ≤ upperRate (age π) ∧
      lowerRate (age π) < upperRate (age π) ∧
      ¬ ∃ x : ℝ,Tendsto (growth (age π)) atTop (𝓝 x) := by
  obtain ⟨w,s,hw,hp,hper,hh,ha,hpr,ho,hn⟩ := oscillation_from_grid_data (fun w hw =>
    ⟨D w,recurrentClass (D w),her w hw,peaks w hw,fun _ => Iff.rfl,counts w hw⟩)
  have hwpos : (0:ℝ)<w := by exact_mod_cast (show 0<w by omega)
  have cf := prefixWord_cofinal (by positivity : 0<9*(w:ℝ)) ho
  obtain ⟨π,hπ⟩ := realize_prefixes hp cf
  have he := age_of_prefixes cf hπ
  obtain ⟨lo,hi⟩ := rate_bounds ho
  refine ⟨π,w,s,hw,hp,hπ,he,?_⟩
  rw [he]
  exact ⟨hper,hh,ha,hpr,lo,hi,lo.trans_lt ((EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le hi),hn⟩

end AtomicGrowth
