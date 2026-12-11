module
public import SolvedProblems.KazhdanLusztigSites
public import SolvedProblems.KazhdanLusztigReduction

/-! The three column blocks are evaluations of down-step monomials and
their images under a single degree-preserving map from the first graph. -/
@[expose] public section
noncomputable section
namespace KLMasks.Moves
open Rule
open ZMod (stdAddChar)
open scoped Classical
variable {S : Type*} {n : ℕ} {M : CoxeterMatrix S} {w : Fin n → S}

variable {W : Type*} [Group W] (cs : CoxeterSystem M W) (w : Fin n → S)

def downAtom (a : Mask n) := atom (w := w) (descents cs w a,0)

theorem read_down (a f : Mask n) :
    readAt M w f (downAtom cs w a) =
      Paths.weight (Paths.families cs (labels w (M := M)) w a f) := by
  rw [downAtom,read_atom]
  exact congrArg Paths.weight (descent_paths cs w _ a f)

theorem down_specialization {T : Type*} (X : S → T) (a f : Mask n) :
    readAt M w f (downAtom cs w a) =
      (MvPolynomial.eval (fun _ => (1:ℝ)) (downColumn cs X w a f) : ℂ) := by
  rw [read_down,eval_column]

theorem read_slot (a f : Mask n) (p : Slot w) :
    readAt M w f (slot p (downAtom cs w a)) = routeFactor cs w a f p := by
  rw [downAtom,slot_atom,applySlot,act_zero,routeFactor]
  by_cases e : descents cs w a = p.val.1
  · rw [ite_eq_left e,ite_eq_left e.symm,Option.elim_some,read_atom]
    rfl
  simp [e,Ne.symm e]

theorem read_operator (z : Slot w → ℂ) (a f : Mask n) :
    readAt M w f (operator z (downAtom cs w a)) = ∑ p, z p * routeFactor cs w a f p := by
  simp only [operator,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,
    smul_eq_mul,read_slot]

def blocks (T : Module.End ℂ (Free w)) (u : W) (d : ℕ) :
    Matrix (Fiber cs w u) (Col cs w u d) ℂ :=
  Matrix.of fun f a => readAt M w f.val
    (if a.block = 1 then T (downAtom cs w a.mask) else downAtom cs w a.mask)

theorem slot_blocks (z : Slot w → ℂ) (u : W) (d : ℕ) :
    slotEvaluation cs w u d z = blocks cs w (operator z) u d := by
  ext f a
  rw [blocks,slotEvaluation,Matrix.of_apply,Matrix.of_apply]
  split
  · exact (read_operator cs w z _ _).symm
  exact (read_down cs w _ _).symm

variable [LinearOrder (Slot w)] (g : Choice M w)

theorem evaluated_blocks (x : Color w g → ℂ) (u : W) (d : ℕ) :
    (second cs w g u d).evaluated x = blocks cs w (operator (slotMap g x)) u d := by
  rw [evaluated_second,slot_blocks]

/-- The same color assignment realizes all the matrices of a given
homogeneous operator in the commutant. -/
theorem realize (T : Module.End ℂ (Free w)) (h : Homogeneous T)
    (hc : ∀ s : Letter w, Commute T (letter M s)) :
    ∃ x : Color w g → ℂ, ∀ u d, (second cs w g u d).evaluated x = blocks cs w T u d := by
  obtain ⟨x,rfl⟩ := (colored_range g T).mpr ⟨h,hc⟩
  exact ⟨x,evaluated_blocks cs w g x⟩

theorem graph_map (x : Color w g → ℂ) :
    ∃ T : Module.End ℂ (Free w), Homogeneous T ∧
      (∀ s : Letter w, Commute T (letter M s)) ∧
      ∀ u d, (second cs w g u d).evaluated x = blocks cs w T u d := by
  obtain ⟨h,hc⟩ := (colored_range g (operator (slotMap g x))).mp ⟨x,rfl⟩
  exact ⟨_,h,hc,evaluated_blocks cs w g x⟩

end KLMasks.Moves
