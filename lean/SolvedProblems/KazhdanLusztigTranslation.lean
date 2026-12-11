module
public import SolvedProblems.KazhdanLusztigOperatorDegree

/-! Multiplication by a polynomial monomial X^μ is translation of all
decorations. The move and the homogeneous slot maps are linear over these
translations. -/
@[expose] public section
noncomputable section
namespace KLMasks.Moves
open Rule
open ZMod (stdAddChar)
open scoped Classical
variable {S : Type*} {n : ℕ} {M : CoxeterMatrix S} {w : Fin n → S}

def shift (μ : Letter w → ℕ) (x : State w) : State w := (x.1, x.2 + μ)

def translate (μ : Letter w → ℕ) : Module.End ℂ (Free w) :=
  Finsupp.linearCombination ℂ (fun x => atom (shift μ x))

theorem translate_atom (μ : Letter w → ℕ) (x : State w) :
    translate μ (atom x) = atom (shift μ x) := by
  rw [translate,atom,Finsupp.linearCombination_single,one_smul]

theorem shift_walk (M : CoxeterMatrix S) (μ : Letter w → ℕ) (x : State w)
    (l : List (Fin n)) (labels : Fin n → List (Phase M w)) :
    walk M w (shift μ x) l labels =
      (walk M w x l labels).map (fun z => (shift μ z.1,z.2)) := by
  induction l generalizing labels with
  | nil => rfl
  | cons i l ih =>
    rw [walk,walk,List.map_append,ih]
    simp only [List.map_flatMap,List.map_map,Function.comp_def]
    have hx : (shift μ x).1 = x.1 := rfl
    rw [hx]
    cases h : x.1 i
    · simp [shift]
    simp only [ite_true,List.map_cons,ih,List.map_map,Function.comp_def]
    simp [shift,Pi.add_def,add_right_comm]

theorem translate_collect (μ : Letter w → ℕ) (l : List (State w × Phase M w)) :
    collect (l.map (fun z => (shift μ z.1,z.2))) = translate μ (collect l) := by
  induction l with
  | nil => simp [collect]
  | cons z l ih =>
    obtain ⟨x,a⟩ := z
    rw [List.map_cons,collect_cons,collect_cons,map_add,map_smul,translate_atom,ih]

theorem letter_shift (M : CoxeterMatrix S) (s : Letter w) (μ : Letter w → ℕ) (x : State w) :
    letter M s (atom (shift μ x)) = translate μ (letter M s (atom x)) := by
  rw [letter_atom,letter_atom,move,move,shift_walk,translate_collect]

theorem slot_shift (p : Slot w) (μ : Letter w → ℕ) (x : State w) :
    slot p (atom (shift μ x)) = translate μ (slot p (atom x)) := by
  rw [slot_atom,slot_atom,applySlot,applySlot,act,act]
  have hx : (shift μ x).1 = x.1 := rfl
  rw [hx]
  by_cases h : x.1 = p.val.1
  · simp only [ite_eq_left h,Option.elim_some,translate_atom]
    simp [shift,Pi.add_def,add_right_comm]
  simp [h]

theorem operator_shift (z : Slot w → ℂ) (μ : Letter w → ℕ) (x : State w) :
    operator z (atom (shift μ x)) = translate μ (operator z (atom x)) := by
  simp only [operator,LinearMap.sum_apply,LinearMap.smul_apply,slot_shift,map_sum,map_smul]

theorem commute_atoms (A B : Module.End ℂ (Free w)) :
    Commute A B ↔ ∀ x, A (B (atom x)) = B (A (atom x)) := by
  constructor
  · intro h x
    exact DFunLike.congr_fun h.eq (atom x)
  intro h
  apply Finsupp.lhom_ext
  intro x c
  have he : Finsupp.single x c = c • atom x := by simp [atom]
  rw [he,map_smul,map_smul]
  exact congrArg (c • ·) (h x)

theorem operator_translate (z : Slot w → ℂ) (μ : Letter w → ℕ) :
    Commute (operator z) (translate μ) :=
  (commute_atoms _ _).mpr fun x => by rw [translate_atom,operator_shift]

theorem letter_translate (M : CoxeterMatrix S) (s : Letter w) (μ : Letter w → ℕ) :
    Commute (letter M s) (translate μ) :=
  (commute_atoms _ _).mpr fun x => by rw [translate_atom,letter_shift]

theorem commute_zero (M : CoxeterMatrix S) (z : Slot w → ℂ) (s : Letter w) :
    Commute (operator z) (letter M s) ↔
      ∀ a : Mask n, operator z (letter M s (atom (a,0))) = letter M s (operator z (atom (a,0))) := by
  rw [commute_atoms]
  refine ⟨fun h a => h (a,0),?_⟩
  rintro h ⟨a,μ⟩
  have ho (u) : operator z (translate μ u) = translate μ (operator z u) :=
    DFunLike.congr_fun (operator_translate z μ).eq u
  have hl (u) : letter M s (translate μ u) = translate μ (letter M s u) :=
    DFunLike.congr_fun (letter_translate M s μ).eq u
  have he : (a,μ) = shift μ (a,0) := by simp [shift]
  rw [he,letter_shift,operator_shift,ho,hl,h]

end KLMasks.Moves
