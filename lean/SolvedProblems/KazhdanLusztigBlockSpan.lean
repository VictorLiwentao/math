module
public import SolvedProblems.KazhdanLusztigProjectedRank

/-! Identify the first two blocks and the full span with filtered endpoint subspaces. -/
@[expose] public section
noncomputable section
namespace KLMasks.Moves
open Rule
open scoped Classical
variable {S W : Type*} [Group W] {n m : ℕ} {M : CoxeterMatrix S}
    (cs : CoxeterSystem M W) (w : Fin n → S)

open Submodule Graph
variable (u : W) (d : ℕ) (T : Module.End ℂ (Free w))

def beforeBare := span ℂ ((blocks cs w T u d).col '' preceding (bareBlock cs w u d))

def bareSpan := span ℂ (Set.range ((blocks cs w T u d).col ∘ bareBlock cs w u d))

theorem precedes_iff (a : Col cs w u d) :
    a ∈ preceding (bareBlock cs w u d) ↔ a.block ≠ 2 := by
  constructor
  · intro h he
    exact lt_irrefl a (h ⟨a,he⟩)
  intro h
  rcases bare_suffix cs w u d a with ha|⟨b,rfl⟩
  · exact ha
  exact (h b.property).elim

theorem block_zero (a : Col cs w u d) (h : a.block ≠ 1) :
    (blocks cs w T u d).col a = columnAt cs w u ⟨a.mask,a.ends⟩ := by
  funext f
  change readAt M w f.val (if a.block = 1 then _ else _) = _
  rw [ite_eq_right h]
  rfl

variable {T}

theorem block_one (ht : Preserves M T) (a : Col cs w u d) (h : a.block = 1) :
    (blocks cs w T u d).col a =
      induced cs w u T (columnAt cs w u ⟨a.mask,a.ends⟩) := by
  rw [columnAt,induced_apply cs u ht]
  funext f
  change readAt M w f.val (if a.block = 1 then _ else _) = _
  rw [ite_eq_left h]
  rfl

theorem lower_before (T : Module.End ℂ (Free w)) :
    filtration cs w u d ≤ beforeBare cs w u d T := by
  apply span_mono
  rintro _ ⟨a,ha,rfl⟩
  let b : Col cs w u d := ⟨0,a.val,a.property,by exact ha⟩
  exact ⟨b,(precedes_iff cs w u d b).mpr (by simp [b]),
    block_zero cs w u d T b (by simp [b])⟩

theorem bare_decomposition (T : Module.End ℂ (Free w)) :
    filtration cs w u (d+1) = filtration cs w u d ⊔ bareSpan cs w u d T := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    change degree cs w a < d+1 at ha
    by_cases h : degree cs w a < d
    · exact mem_sup_left (subset_span ⟨a,h,rfl⟩)
    apply mem_sup_right
    let b : Col cs w u d := ⟨2,a.val,a.property,by simp; omega⟩
    exact subset_span ⟨⟨b,rfl⟩,block_zero cs w u d T b (by change (2:Fin 3) ≠ 1; decide)⟩
  refine sup_le (span_mono (Set.image_mono ?_)) (span_mono ?_)
  · exact fun _ ha => Nat.lt_succ_of_lt ha
  rintro _ ⟨⟨a,h⟩,rfl⟩
  have he : degree cs w a.mask = d := by simpa [h] using a.grade
  exact ⟨⟨a.mask,a.ends⟩,Nat.lt_succ_of_le he.le,
    (block_zero cs w u d T a (by rw [h]; decide)).symm⟩

theorem before_eq (ht : Preserves M T) :
    beforeBare cs w u d T = filtration cs w u d ⊔
      (filtration cs w u (d+1)).map (induced cs w u T) := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    have h := (precedes_iff cs w u d a).mp ha
    by_cases e : a.block = 1
    · rw [block_one cs w u d ht a e]
      have he : degree cs w a.mask = d := by simpa [e] using a.grade
      exact mem_sup_right (mem_map.mpr ⟨_,subset_span
        ⟨⟨a.mask,a.ends⟩,Nat.lt_succ_of_le he.le,rfl⟩,rfl⟩)
    have e₀ : a.block = 0 := by omega
    rw [block_zero cs w u d T a e]
    exact mem_sup_left (subset_span ⟨⟨a.mask,a.ends⟩,by simpa [e₀] using a.grade,rfl⟩)
  refine sup_le (lower_before cs w u d T) ?_
  rw [filtration,map_span]
  apply span_le.mpr
  rintro _ ⟨_,⟨a,ha,rfl⟩,rfl⟩
  change degree cs w a < d+1 at ha
  by_cases e : degree cs w a < d
  · exact lower_before cs w u d T (induced_filtered cs u ht (subset_span ⟨a,e,rfl⟩))
  let b : Col cs w u d := ⟨1,a.val,a.property,by simp; omega⟩
  exact subset_span ⟨b,(precedes_iff cs w u d b).mpr (by change (1:Fin 3) ≠ 2; decide),
    block_one cs w u d ht b rfl⟩

end KLMasks.Moves
