module
public import SolvedProblems.KazhdanLusztigOperators

/-! Slots preserve degree, and every letter walk raises it by exactly one.
Thus the finite row test suffices even on the unbounded coefficient space. -/
@[expose] public section
noncomputable section
namespace KLMasks.Moves
open Rule
open ZMod (stdAddChar)
open scoped Classical
variable {S : Type*} {n : ℕ} {M : CoxeterMatrix S} {w : Fin n → S}

def deg (x : State w) := occupied x.1 + ∑ s, x.2 s

def grade (w : Fin n → S) (d : ℕ) : Submodule ℂ (Free w) where
  carrier := {u | ∀ y, deg y ≠ d → u y = 0}
  zero_mem' := by intro _ _; rfl
  add_mem' := by
    intro u v hu hv y h
    rw [Finsupp.add_apply,hu y h,hv y h,add_zero]
  smul_mem' := by
    intro c u hu y h
    rw [Finsupp.smul_apply,hu y h,smul_zero]

theorem atom_grade (x : State w) : atom x ∈ grade w (deg x) := by
  intro y h
  have he : x ≠ y := by rintro rfl; contradiction
  simp [atom,he]

theorem slot_grade (p : Slot w) (x : State w) : slot p (atom x) ∈ grade w (deg x) := by
  rw [slot_atom,applySlot,act]
  split
  · rename_i hx
    rw [Option.elim_some]
    have he : deg (w := w) (p.val.2.1,fun t => x.2 t+(p.val.2.2 t).val) = deg x := by
      simp only [deg,Finset.sum_add_distrib,hx]
      have hp := p.property.2
      omega
    rw [← he]
    exact atom_grade _
  exact (grade _ _).zero_mem

theorem operator_grade (z : Slot w → ℂ) (x : State w) :
    operator z (atom x) ∈ grade w (deg x) := by
  simp only [operator,LinearMap.sum_apply,LinearMap.smul_apply]
  exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (slot_grade p x)

theorem occupied_update (a : Mask n) (i : Fin n) (hi : ¬a i = true) :
    occupied (Function.update a i true) = occupied a + 1 := by
  let S := Finset.univ.filter fun j => a j = true
  have he : (Finset.univ.filter fun j => Function.update a i true j = true) = insert i S := by
    ext j
    by_cases h : j = i <;> simp [h,S]
  unfold occupied
  rw [he,Finset.card_insert_of_notMem (show i ∉ S by simp [S,hi])]

theorem walk_degree (M : CoxeterMatrix S) (x : State w) (l : List (Fin n))
    (labels : Fin n → List (Phase M w)) :
    ∀ z ∈ walk M w x l labels, deg z.1 = deg x+1 := by
  induction l generalizing labels with
  | nil => simp [walk]
  | cons i l ih =>
    intro z hz
    rw [walk] at hz
    rcases List.mem_append.mp hz with h|h
    · exact ih labels z h
    obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
    change deg y.1 = _
    split at hy
    · rcases List.mem_cons.mp hy with rfl|hr
      · simp [deg,Finset.sum_add_distrib,add_assoc]
      exact ih _ _ hr
    rename_i hn
    obtain rfl := List.mem_singleton.mp hy
    simp only [deg,occupied_update _ _ hn]
    omega

theorem collect_grade (l : List (State w × Phase M w)) (d : ℕ)
    (h : ∀ z ∈ l, deg z.1 = d) : collect l ∈ grade w d := by
  induction l with
  | nil => exact (grade _ _).zero_mem
  | cons z l ih =>
    obtain ⟨x,a⟩ := z
    rw [collect_cons]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (ih (fun y hy => h _ (by simp [hy])))
    rw [← h (x,a) (by simp)]
    exact atom_grade _

theorem letter_grade (M : CoxeterMatrix S) (s : Letter w) (x : State w) :
    letter M s (atom x) ∈ grade w (deg x + 1) := by
  rw [letter_atom]
  exact collect_grade _ _ (walk_degree M x _ _)

theorem map_grade (T : Module.End ℂ (Free w)) (d : ℕ)
    (h : ∀ x, T (atom x) ∈ grade w (deg x + d)) (k : ℕ) {v : Free w}
    (hv : v ∈ grade w k) : T v ∈ grade w (k+d) := by
  have e : (∑ x ∈ v.support, v x • atom x) = v := by
    ext x
    simp [atom,Finsupp.finsetSum_apply,Finsupp.single_apply,Finsupp.mem_support_iff]
    exact Eq.symm
  rw [←e,map_sum]
  apply Submodule.sum_mem
  intro x hx
  have he : deg x = k := by
    by_contra hn
    exact Finsupp.mem_support_iff.mp hx (hv x hn)
  rw [map_smul,←he]
  exact Submodule.smul_mem _ _ (h x)

theorem commutator_grade (M : CoxeterMatrix S) (s : Letter w) (z : Slot w → ℂ) (x : State w) :
    operator z (letter M s (atom x)) - letter M s (operator z (atom x)) ∈
      grade w (deg x + 1) :=
  Submodule.sub_mem _ (map_grade _ 0 (operator_grade z) _ (letter_grade M s x))
    (map_grade _ 1 (letter_grade M s) _ (operator_grade z x))

end KLMasks.Moves
