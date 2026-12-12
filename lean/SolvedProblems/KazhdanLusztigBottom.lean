module
public import SolvedProblems.KazhdanLusztigSplitting
public import SolvedProblems.KazhdanLusztigMaximal

/-! The bottom line and graded idempotents. -/
@[expose] public section
noncomputable section
namespace KLMasks.Moves
open Rule Projection
open scoped Classical
variable {S : Type*} {n : ℕ} {M : CoxeterMatrix S} {w : Fin n → S}

theorem bottom_only {x : State w} (hx : deg x = 0) : x = unitState w := by
  obtain ⟨a,μ⟩ := x
  change occupied a + ∑ s, μ s = 0 at hx
  obtain ⟨ha,hm⟩ := Nat.add_eq_zero_iff.mp hx
  have hμ : μ = 0 := by
    funext s
    exact Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _) |>.mp hm s (Finset.mem_univ s)
  rw [zero_mask _ ha,hμ]
  rfl

theorem on_bottom {T : Module.End ℂ (Free w)} (h : Preserves M T) :
    ∃ c : ℂ, T (atom (unitState w)) = c • atom (unitState w) := by
  let e := unitState w
  let y := T (atom e)
  have hy : y ∈ grade w 0 := by
    have hh := h.1 _ _ (atom_grade e)
    have hz : deg e = 0 := by simp [e,unitState,deg,occupied]
    rw [hz] at hh
    exact hh
  refine ⟨y e,?_⟩
  change y = y e • atom e
  ext x
  by_cases he : e = x
  · subst x; simp [atom]
  have hz : deg x ≠ 0 := fun h => he (bottom_only h).symm
  rw [hy x hz]
  simp [atom,he]

theorem idempotent_bottom {T : Module.End ℂ (Free w)} (h : Preserves M T) (hi : T*T = T) :
    T (atom (unitState w)) = 0 ∨ T (atom (unitState w)) = atom (unitState w) := by
  obtain ⟨c,hc⟩ := on_bottom h
  let u := atom (unitState w)
  by_cases he : T u = 0
  · exact Or.inl he
  have h₁ := LinearMap.congr_fun hi (atom (unitState w))
  rw [Module.End.mul_apply,hc,map_smul] at h₁
  have h₂ : c • T u = (1:ℂ) • T u := by
    change c • T (atom (unitState w)) = (1:ℂ) • T (atom (unitState w))
    rw [one_smul,h₁,hc]
  have h₃ := smul_left_injective ℂ he h₂
  exact Or.inr (hc.trans (by rw [h₃,one_smul]))

theorem sub_commute {V : Type*} [AddCommGroup V] [Module ℂ V] {T U R : Module.End ℂ V}
    (h : Commute T R) (k : Commute U R) : Commute (T-U) R := h.sub_left k

theorem Preserves.sub {T U : Module.End ℂ (Free w)} (h : Preserves M T) (k : Preserves M U) :
    Preserves M (T-U) :=
  ⟨fun d x hx => (grade w d).sub_mem (h.1 d x hx) (k.1 d x hx),
    fun μ => sub_commute (h.2.1 μ) (k.2.1 μ),fun s => sub_commute (h.2.2 s) (k.2.2 s)⟩

theorem Preserves.one (M : CoxeterMatrix S) (w : Fin n → S) :
    Preserves M (1 : Module.End ℂ (Free w)) :=
  ⟨fun _ _ h => h,fun _ => Commute.one_left _,fun _ => Commute.one_left _⟩

end KLMasks.Moves
