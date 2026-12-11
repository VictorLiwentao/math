module
public import SolvedProblems.KazhdanLusztigMonomials
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Polynomial columns in the restriction image of §4 and their specialization.
The variable map may be an inclusion into a larger set of coordinates. -/
@[expose] public section
noncomputable section
namespace KLMasks
open Rule MvPolynomial
open scoped Classical
variable {S W T : Type*} [Group W] {M : CoxeterMatrix S} (cs : CoxeterSystem M W)
    (X₀ : S → T)

def rootPolynomial (w : W) (i : S) : MvPolynomial T ℝ :=
  Finsupp.linearCombination ℝ (fun j => X (X₀ j))
    (cs.geometricRepresentation w (Finsupp.single i 1))

theorem rootPolynomial_one (i : S) : rootPolynomial cs X₀ 1 i = X (X₀ i) := by
  simp [rootPolynomial]

theorem rootPolynomial_step (w : W) (j i : S) :
    rootPolynomial cs X₀ (w * cs.simple j) i =
      rootPolynomial cs X₀ w i + (2 * Real.cos (Real.pi / M j i)) • rootPolynomial cs X₀ w j := by
  unfold rootPolynomial
  rw [map_mul,Module.End.mul_apply,cs.geometricRepresentation_simple,
    M.geometricReflection_apply,M.geometricForm_single_single,map_sub,map_smul,
    map_sub,map_smul]
  simp [sub_eq_add_neg]

theorem eval_root (w : W) (i : S) :
    (eval (fun _ => (1:ℝ)) (rootPolynomial cs X₀ w i) : ℂ) = rootValue cs w i := by
  unfold rootPolynomial rootValue heightMap
  generalize cs.geometricRepresentation w (Finsupp.single i 1) = v
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁,h₂]
  | single a b => simp [smul_eq_C_mul]

theorem rootPolynomial_ne (w : W) (i : S) : rootPolynomial cs X₀ w i ≠ 0 := by
  intro he
  apply rootValue_ne cs w i
  rw [← eval_root cs X₀,he,map_zero,Complex.ofReal_zero]

theorem rootPolynomial_homogeneous (w : W) (i : S) :
    (rootPolynomial cs X₀ w i).IsHomogeneous 1 := by
  unfold rootPolynomial
  generalize cs.geometricRepresentation w (Finsupp.single i 1) = v
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact isHomogeneous_zero T ℝ _
  | add _ _ h₁ h₂ => rw [map_add]; exact h₁.add h₂
  | single a b =>
    rw [Finsupp.linearCombination_single,smul_eq_C_mul]
    exact (isHomogeneous_C T b).mul (isHomogeneous_X ℝ (X₀ a))

variable {n : ℕ} (w : Fin n → S)

def downColumn (a f : Mask n) :=
  monomial cs (rootPolynomial cs X₀) w (descents cs w a) f

theorem column_homogeneous (a f : Mask n) :
    (downColumn cs X₀ w a f).IsHomogeneous (degree cs w a) := by
  unfold downColumn
  induction n with
  | zero => exact isHomogeneous_one T ℝ
  | succ n ih =>
    rw [descents,monomial_cons,degree]
    apply (ih _ _ _).mul
    cases hd : lastDown cs w a
    · exact isHomogeneous_one T ℝ
    · cases h : f 0
      · exact isHomogeneous_zero T ℝ _
      · exact rootPolynomial_homogeneous cs X₀ _ _

theorem column_independent (u : W) :
    LinearIndependent (MvPolynomial T ℝ)
      (fun a f : Fiber cs w u => downColumn cs X₀ w a f) :=
  monomial_independent cs _ w u (rootPolynomial_ne cs X₀)

theorem eval_column (a f : Mask n) :
    (eval (fun _ => (1:ℝ)) (downColumn cs X₀ w a f) : ℂ) =
      Paths.weight (Paths.families cs (labels w (M := M)) w a f) := by
  rw [family_root cs w w (fun i => ⟨i,rfl⟩)]
  unfold downColumn
  induction n with
  | zero => simp [monomial,Paths.bare]
  | succ n ih =>
    rw [descents,monomial_cons,Paths.bare,map_mul,Complex.ofReal_mul,ih]
    cases hd : lastDown cs w a <;> cases hf : f 0 <;> simp [eval_root]

theorem specialized_independent (u : W) :
    LinearIndependent ℝ (fun a f : Fiber cs w u =>
      eval (fun _ => (1:ℝ)) (downColumn cs X₀ w a f)) := by
  let L : (Fiber cs w u → ℝ) →ₗ[ℝ] (Fiber cs w u → ℂ) :=
    { toFun := fun f x => ↑(f x)
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  apply LinearIndependent.of_comp L
  change LinearIndependent ℝ (fun a f : Fiber cs w u =>
      (eval (fun _ => (1:ℝ)) (downColumn cs X₀ w a f) : ℂ))
  simp_rw [eval_column]
  exact (family_independent cs w u).restrict_scalars' ℝ

theorem specialized_span (u : W) :
    Submodule.span ℝ (Set.range (fun a f : Fiber cs w u =>
      eval (fun _ => (1:ℝ)) (downColumn cs X₀ w a f))) = ⊤ :=
  (specialized_independent cs X₀ w u).span_eq_top_of_card_eq_finrank' (Module.finrank_pi ℝ).symm

end KLMasks
