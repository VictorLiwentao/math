module
public import SolvedProblems.KazhdanLusztigCommutator

/-! Characterization of the colored operators. Commuting with translations
is linearity over the coefficient variables, since translation is
multiplication by a coefficient monomial. -/
@[expose] public section
noncomputable section
namespace KLMasks.Moves
open Rule
open ZMod (stdAddChar)
open scoped Classical
variable {S : Type*} {n : ℕ} {M : CoxeterMatrix S} {w : Fin n → S}

def unitState (w : Fin n → S) : State w := (fun _ => false,0)

theorem zero_mask (a : Mask n) (h : occupied a = 0) : a = fun _ => false := by
  unfold occupied at h
  rw [Finset.card_eq_zero] at h
  funext i
  cases he : a i
  · rfl
  have hi : i ∈ Finset.univ.filter (fun j => a j = true) := by simp [he]
  rw [h] at hi
  contradiction

theorem kill_unit (z : Slot w → ℂ) : operator z (atom (unitState w)) = 0 := by
  simp only [operator,LinearMap.sum_apply,LinearMap.smul_apply,slot_atom]
  apply Finset.sum_eq_zero
  intro p _
  have he : (fun _ : Fin n => false) ≠ p.val.1 := by
    intro h
    have hp := p.property.1
    rw [←h] at hp
    simp [occupied] at hp
  simp [applySlot,unitState,act_zero,he]

structure Homogeneous (T : Module.End ℂ (Free w)) : Prop where
  graded : ∀ d, ∀ u ∈ grade w d, T u ∈ grade w d
  linear : ∀ μ, Commute T (translate μ)
  bottom : T (atom (unitState w)) = 0

theorem homogeneous (z : Slot w → ℂ) : Homogeneous (operator z) :=
  ⟨fun d _ hu => map_grade _ 0 (operator_grade z) d hu,operator_translate z,kill_unit z⟩

def coordinates (T : Module.End ℂ (Free w)) (p : Slot w) :=
  T (atom (p.val.1,0)) (output p)

theorem reconstruct {T : Module.End ℂ (Free w)} (h : Homogeneous T) :
    operator (coordinates T) = T := by
  let z := coordinates T
  have h0 (a : Mask n) : operator z (atom (a,0)) = T (atom (a,0)) := by
    by_cases ha : occupied a = 0
    · rw [zero_mask _ ha]
      exact (kill_unit z).trans h.bottom.symm
    ext y
    by_cases hy : deg y = occupied a
    · obtain ⟨p,rfl,rfl⟩ := slot_complete a (Nat.pos_of_ne_zero ha) y hy
      exact coefficient z p
    have hne : deg y ≠ deg (w := w) (a,0) := by rwa [deg_zero]
    exact ((operator_grade z (a,0)) y hne).trans
      ((h.graded _ _ (atom_grade (a,0))) y hne).symm
  have hall (x : State w) : operator z (atom x) = T (atom x) := by
    obtain ⟨a,μ⟩ := x
    have ht := DFunLike.congr_fun (h.linear μ).eq (atom (a,0))
    change T (translate μ (atom (a,0))) = translate μ (T (atom (a,0))) at ht
    rw [translate_atom] at ht
    have e : (a,μ) = shift μ (a,0) := by simp [shift]
    rw [e,operator_shift,h0,ht]
  apply Finsupp.lhom_ext
  intro x c
  have he : Finsupp.single x c = c • atom x := by simp [atom]
  rw [he,map_smul,map_smul,hall]

theorem operator_iff (T : Module.End ℂ (Free w)) :
    (∃! z, operator z = T) ↔ Homogeneous T := by
  constructor
  · rintro ⟨z,rfl,_⟩
    exact homogeneous z
  intro h
  exact ⟨_,reconstruct h,fun z hz => operator_injective (hz.trans (reconstruct h).symm)⟩

theorem colored_range [LinearOrder (Slot w)] (g : Choice M w) (T : Module.End ℂ (Free w)) :
    (∃ x, operator (slotMap g x) = T) ↔
      Homogeneous T ∧ ∀ s : Letter w, Commute T (letter M s) := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨homogeneous _,(colored_iff g _).mp ⟨x,rfl⟩⟩
  rintro ⟨h,hc⟩
  obtain ⟨x,hx⟩ := (colored_iff g (coordinates T)).mpr (by rw [reconstruct h]; exact hc)
  exact ⟨x,by rw [hx,reconstruct h]⟩

end KLMasks.Moves
