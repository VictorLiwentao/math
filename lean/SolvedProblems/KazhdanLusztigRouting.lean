module
public import SolvedProblems.KazhdanLusztigEvaluation

/-! Every assignment of the colors evaluates a routed column through
a single slot map, common to all endpoints and grades. -/
@[expose] public section
noncomputable section
namespace KLMasks.Rule
open Matrix ZMod Moves
open scoped Classical
variable {S W : Type*} [Group W] {M : CoxeterMatrix S} (cs : CoxeterSystem M W)
    {n : ℕ} (w : Fin n → S)

def routeFactor (a f : Mask n) (j : Slot w) : ℂ :=
  if j.val.1 = descents cs w a then
    Paths.weight (allPaths (labels w (M := M)) w j.val.2.1 f) else 0

def slotEvaluation (u : W) (d : ℕ) (z : Slot w → ℂ) :
    Matrix (Fiber cs w u) (Col cs w u d) ℂ :=
  Matrix.of fun f a =>
    if a.block = 1 then ∑ j, z j * routeFactor cs w a.mask f.val j
    else Paths.weight (Paths.families cs (labels w (M := M)) w a.mask f.val)

variable [LinearOrder (Slot w)] (g : Choice M w)

theorem slot_sum (x : Color w g → ℂ) (v : Slot w → ℂ) :
    let := Fintype.ofFinite (Color w g)
    let := Fintype.ofFinite g.J
    (∑ j, slotMap g x j * v j) =
    ∑ p, ∑ h : Option g.J, Paths.weight (copies w g p h) * v (target w g p h) * x p := by
  let := Fintype.ofFinite (Color w g)
  let := Fintype.ofFinite g.J
  rw [← (splitSlots g).sum_comp (fun j => slotMap g x j * v j)]
  simp only [slotMap,Function.comp_apply,Equiv.symm_apply_apply,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Fintype.sum_sum_type, Fintype.sum_option]
  have he : (∑ i : Color w g, x p * rel g p (.inr i) * v (splitSlots g (.inr i))) =
      x p * rel g p (.inr p) * v p.val := by
    rw [Finset.sum_eq_single p]
    · rfl
    · intro i _ hi
      simp [rel,relationVector,hi]
    · simp
  rw [he,add_comm]
  congr 1
  · rw [copies_weight]
    change _ = rel g p (.inr p) * v p.val * x p
    ring
  · apply Finset.sum_congr rfl
    intro i _
    rw [copies_weight]
    change x p * rel g p (.inl i) * v i.val = rel g p (.inl i) * v i.val * x p
    ring

theorem routed_read (x : Color w g → ℂ) (a f : Mask n) :
    read x (routed cs w g a f) = ∑ j, slotMap g x j * routeFactor cs w a f j := by
  let := Fintype.ofFinite (Color w g)
  let := Fintype.ofFinite g.J
  rw [slot_sum w g, routed]
  simp only [read_flat]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro h _
  unfold routeFactor
  split
  · rw [read_map,Paths.weight_combine]
    rfl
  · simp [read]

theorem evaluated_second (u : W) (d : ℕ) (x : Color w g → ℂ) :
    (second cs w g u d).evaluated x = slotEvaluation cs w u d (slotMap g x) := by
  apply Matrix.ext
  intro f a
  change (∑ i : Fin (contributions cs w g u d f a).length, MvPolynomial.eval x
    (MvPolynomial.monomial (Square.exponent ((contributions cs w g u d f a).get i).2)
      (stdAddChar ((contributions cs w g u d f a).get i).1))) = _
  rw [read_sum,contributions,slotEvaluation,Matrix.of_apply]
  split
  · exact routed_read cs w g x _ _
  · rw [read_map]
    simp

theorem range_second (u : W) (d : ℕ) :
    Set.range (second cs w g u d).evaluated =
      slotEvaluation cs w u d '' (firstMatrix M w).mulVecLin.ker := by
  rw [← slot_range g,←Set.range_comp]
  exact congrArg Set.range (funext (evaluated_second cs w g u d))

end KLMasks.Rule
