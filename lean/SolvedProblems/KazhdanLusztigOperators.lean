module
public import SolvedProblems.KazhdanLusztigRouting

/-! Coefficients of the commutator on the free vector space with basis
the decorated squarefree monomials. Both orders count the full lists of
walks, retaining coincident phases with their multiplicities. -/
@[expose] public section
noncomputable section
namespace KLMasks.Moves
open Rule
open ZMod (stdAddChar)
open scoped Classical
variable {S : Type*} {n : ℕ} {M : CoxeterMatrix S} {w : Fin n → S}

abbrev Free (w : Fin n → S) := State w →₀ ℂ
def atom (x : State w) : Free w := Finsupp.single x 1

def collect (l : List (State w × Phase M w)) : Free w :=
  (l.map fun y => stdAddChar y.2 • atom y.1).sum

theorem collect_cons (x : State w) (a : Phase M w) (l : List (State w × Phase M w)) :
    collect ((x,a)::l) = stdAddChar a • atom x + collect l := rfl

def applySlot (p : Slot w) (x : State w) : Free w :=
  (act w p x).elim 0 atom

def slot (p : Slot w) : Module.End ℂ (Free w) :=
  Finsupp.linearCombination ℂ (applySlot p)

def letter (M : CoxeterMatrix S) (s : Letter w) : Module.End ℂ (Free w) :=
  Finsupp.linearCombination ℂ (fun x => collect (move M w s x))

def operator (z : Slot w → ℂ) : Module.End ℂ (Free w) := ∑ p, z p • slot p

theorem slot_atom (p : Slot w) (x : State w) : slot p (atom x) = applySlot p x := by
  simp [slot,atom]

theorem letter_atom (M : CoxeterMatrix S) (s : Letter w) (x : State w) :
    letter M s (atom x) = collect (move M w s x) := by
  rw [letter,atom,Finsupp.linearCombination_single,one_smul]

theorem coeff_slot (p : Slot w) (x y : State w) :
    applySlot p x y = if act w p x = some y then 1 else 0 := by
  unfold applySlot
  cases h : act w p x <;> simp [atom,Finsupp.single_apply]

theorem read_after (p : Slot w) (y : State w) (l : List (State w × Phase M w)) :
    Paths.weight (l.filterMap fun z => if act w p z.1 = some y then some z.2 else none) =
      slot p (collect l) y := by
  induction l with
  | nil => simp [collect,Paths.weight]
  | cons z l ih =>
    obtain ⟨x,a⟩ := z
    rw [collect_cons,map_add,map_smul,slot_atom,Finsupp.add_apply,Finsupp.smul_apply,coeff_slot]
    by_cases h : act w p x = some y <;> simp [h,←ih,Paths.weight]

theorem read_before (y : State w) (l : List (State w × Phase M w)) :
    Paths.weight (l.filterMap fun z =>
      if z.1 = y then some (z.2 + (↑(modulus M w / 2) : Phase M w)) else none) = -collect l y := by
  induction l with
  | nil => simp [collect,Paths.weight]
  | cons z l ih =>
    obtain ⟨x,a⟩ := z
    rw [collect_cons,Finsupp.add_apply,Finsupp.smul_apply,neg_add]
    by_cases h : x = y <;>
      simp [atom,h,←ih,Paths.weight,AddChar.map_add_eq_mul,half_turn (even M w)]

def source (r : Row w) : State w := (r.val.2.1,0)
def targetState (r : Row w) : State w := (r.val.2.2.1,fun s => (r.val.2.2.2 s).val)

theorem entry (M : CoxeterMatrix S) (r : Row w) (p : Slot w) :
    firstMatrix M w r p =
      (slot p (letter M r.val.1 (atom (source r))) -
        letter M r.val.1 (slot p (atom (source r)))) (targetState r) := by
  have h : firstMatrix M w r p = Paths.weight (edges M w r p) := by
    change (∑ i, stdAddChar ((edges M w r p).get i)) = _
    rw [← List.sum_ofFn,Paths.weight]
    change (List.ofFn (stdAddChar ∘ (edges M w r p).get)).sum = _
    rw [← List.map_ofFn,List.ofFn_get]
  rw [h,edges,Paths.weight_append,read_after,letter_atom,slot_atom,Finsupp.sub_apply,sub_eq_add_neg]
  congr 1
  unfold source applySlot targetState
  cases he : act w p (r.val.2.1,0) with
  | none => simp [Paths.weight]
  | some y =>
    simpa only [Option.elim_some,letter_atom,targetState] using! read_before (targetState r) (move M w r.val.1 y)

theorem matrix_action (M : CoxeterMatrix S) (z : Slot w → ℂ) (r : Row w) :
    (firstMatrix M w).mulVec z r =
      (operator z (letter M r.val.1 (atom (source r))) -
        letter M r.val.1 (operator z (atom (source r)))) (targetState r) := by
  simp only [Matrix.mulVec,dotProduct,operator,LinearMap.sum_apply,LinearMap.smul_apply,
    map_sum,map_smul,Finsupp.sub_apply,Finsupp.finsetSum_apply,Finsupp.smul_apply,
    smul_eq_mul,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [entry,Finsupp.sub_apply]
  ring

end KLMasks.Moves
