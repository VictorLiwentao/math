module
public import SolvedProblems.KazhdanLusztigTranslation

/-! The kernel of the first matrix is exactly the set of slot assignments
whose operators commute with every letter on all decorated monomials. -/
@[expose] public section
noncomputable section
namespace KLMasks.Moves
open Rule
open ZMod (stdAddChar)
open scoped Classical
variable {S : Type*} {n : ℕ} {M : CoxeterMatrix S} {w : Fin n → S}

theorem occupied_le (a : Mask n) : occupied a ≤ n :=
  (Finset.card_filter_le _ _).trans (by simp)

theorem deg_zero (a : Mask n) : deg (w := w) (a,0) = occupied a := by simp [deg]

theorem exponent_le (y : State w) (s : Letter w) : y.2 s ≤ deg y := by
  apply le_trans _ (Nat.le_add_left _ _)
  exact Finset.single_le_sum (f := y.2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)

theorem row_complete (s : Letter w) (a : Mask n) (y : State w) (hy : deg y = occupied a + 1) :
    ∃ r : Row w, r.val.1 = s ∧ source r = (a,0) ∧ targetState r = y := by
  let e (t : Letter w) : Fin (n+2) :=
    ⟨y.2 t,by have := exponent_le y t; have := occupied_le a; omega⟩
  exact ⟨⟨(s,a,y.1,e),hy⟩,rfl,rfl,rfl⟩

theorem kernel_iff (M : CoxeterMatrix S) (z : Slot w → ℂ) :
    z ∈ (firstMatrix M w).mulVecLin.ker ↔ ∀ s : Letter w, Commute (operator z) (letter M s) := by
  rw [LinearMap.mem_ker]
  change (firstMatrix M w).mulVec z = 0 ↔ _
  constructor
  · intro he s
    apply (commute_zero M z s).mpr
    intro a
    apply sub_eq_zero.mp
    ext y
    have hg := commutator_grade M s z (a,0)
    rw [deg_zero] at hg
    by_cases hy : deg y = occupied a + 1
    · obtain ⟨r,rfl,hr,rfl⟩ := row_complete s a y hy
      have h := congrFun he r
      rw [matrix_action,hr] at h
      exact h
    exact hg y hy
  intro h
  funext r
  rw [matrix_action,(commute_atoms _ _).mp (h _),sub_self]
  rfl

theorem colored_iff [LinearOrder (Slot w)] (g : Choice M w) (z : Slot w → ℂ) :
    (∃ x, slotMap g x = z) ↔ ∀ s : Letter w, Commute (operator z) (letter M s) := by
  rw [←kernel_iff]
  change z ∈ Set.range (slotMap g) ↔ _
  rw [slot_range]
  rfl

def output (p : Slot w) : State w := (p.val.2.1,fun t => (p.val.2.2 t).val)

theorem slot_complete (a : Mask n) (ha : 0 < occupied a) (y : State w)
    (hy : deg y = occupied a) : ∃ p : Slot w, p.val.1 = a ∧ output p = y := by
  let e (t : Letter w) : Fin (n+1) :=
    ⟨y.2 t,by have := exponent_le y t; have := occupied_le a; omega⟩
  exact ⟨⟨(a,y.1,e),ha,hy⟩,rfl,rfl⟩

theorem slot_unique (p q : Slot w) (ha : p.val.1 = q.val.1) (hy : output p = output q) : p = q := by
  apply Subtype.ext
  apply Prod.ext ha
  refine Prod.ext (congrArg (fun x : State w => x.1) hy) ?_
  funext t
  exact Fin.ext (congrFun (congrArg (fun x : State w => x.2) hy) t)

theorem act_zero (p : Slot w) (a : Mask n) :
    act w p (a,0) = if a = p.val.1 then some (output p) else none := by
  simp [act,output]

theorem coefficient (z : Slot w → ℂ) (p : Slot w) :
    operator z (atom (p.val.1,0)) (output p) = z p := by
  simp only [operator,LinearMap.sum_apply,LinearMap.smul_apply,Finsupp.finsetSum_apply,
    Finsupp.smul_apply,slot_atom,coeff_slot,act_zero]
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hn
    by_cases e : p.val.1 = q.val.1
    · have h : output q ≠ output p := fun h => hn (slot_unique _ _ e.symm h)
      simp [e,h]
    simp [e]
  simp

theorem operator_injective : Function.Injective (operator (w := w)) := by
  intro z z' e
  funext p
  rw [←coefficient z p,←coefficient z' p,e]

end KLMasks.Moves
