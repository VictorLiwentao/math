module
public import SolvedProblems.KazhdanLusztigGrading

/-! Evaluation at one modulo lower columns detects exactly the kernel
of reduction at the origin, on each homogeneous piece. -/
@[expose] public section
noncomputable section
namespace KLMasks.Stalk
open Submodule
open scoped Classical
variable {S W T : Type*} [Group W] {M : CoxeterMatrix S} (cs : CoxeterSystem M W)
    (X₀ : S → T) {n : ℕ}
local notation "R" => MvPolynomial T ℝ
local notation "ρ" => rootPolynomial cs X₀

open MvPolynomial Module

variable (v : Fin n → S) (u : W)

def specialized : Basis (Fiber cs v u) ℝ (Fiber cs v u → ℝ) :=
  Basis.mk (specialized_independent cs X₀ v u) (specialized_span cs X₀ v u).ge

def atOnes (F : stalk cs X₀ v u) : Fiber cs v u → ℝ :=
  fun f => eval (fun _ => (1:ℝ)) (F.val f)

def lower (d : ℕ) : Submodule ℝ (Fiber cs v u → ℝ) :=
  span ℝ (specialized cs X₀ v u '' {a | degree cs v a < d})

def positive : Ideal R := RingHom.ker (constantCoeff : R →+* ℝ)

variable (hin : Function.Injective X₀)
local notation "B" => basis cs X₀ v u hin
local notation "E" => specialized cs X₀ v u

theorem eval_repr (F : stalk cs X₀ v u) (a : Fiber cs v u) :
    (E).repr (atOnes cs X₀ v u F) a = eval (fun _ => (1:ℝ)) ((B).repr F a) := by
  let c := fun i => eval (fun _ => (1:ℝ)) ((B).repr F i)
  have e : atOnes cs X₀ v u F = (E).equivFun.symm c := by
    rw [Basis.equivFun_symm_apply]
    funext f
    simp only [atOnes,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,specialized,Basis.mk_apply,c]
    rw [← expand cs X₀ v u hin F f,map_sum]
    simp only [map_mul]
  have h := congrArg (E).equivFun e
  rw [LinearEquiv.apply_symm_apply,Basis.equivFun_apply] at h
  exact congrFun h a

theorem positive_iff (F : stalk cs X₀ v u) :
    F ∈ positive (T := T) • (⊤ : Submodule R (stalk cs X₀ v u)) ↔
      ∀ a, constantCoeff ((B).repr F a) = 0 := by
  constructor
  · intro h
    refine smul_induction_on h ?_ ?_
    · intro r hr G _ a
      change constantCoeff r = 0 at hr
      simp only [map_smul,Finsupp.smul_apply,smul_eq_mul,map_mul,hr,zero_mul]
    intro G H hg hh a
    simp only [map_add,Finsupp.add_apply,hg,hh,add_zero]
  intro h
  rw [← (B).sum_repr F]
  exact sum_mem fun a _ => smul_mem_smul (show (B).repr F a ∈ positive from h a) (mem_top)

include hin in
theorem filtered (F : stalk cs X₀ v u) (d : ℕ) (hF : ∀ f, (F.val f).IsHomogeneous d) :
    atOnes cs X₀ v u F ∈ lower cs X₀ v u (d+1) := by
  rw [lower,Basis.mem_span_image]
  intro a ha
  change degree cs v a < d+1
  by_contra! h
  apply Finsupp.mem_support_iff.mp ha
  rw [eval_repr cs X₀ v u hin,coord_above cs X₀ v u hin F d hF a (by omega),map_zero]

include hin in
/-- A homogeneous stalk element vanishes modulo the positive-degree ideal
exactly when its value at one lies in the strictly lower column span. -/
theorem reduction_iff (F : stalk cs X₀ v u) (d : ℕ) (hF : ∀ f, (F.val f).IsHomogeneous d) :
    atOnes cs X₀ v u F ∈ lower cs X₀ v u d ↔
      F ∈ positive (T := T) • (⊤ : Submodule R (stalk cs X₀ v u)) := by
  rw [positive_iff cs X₀ v u hin,lower,Basis.mem_span_image]
  constructor
  · intro h a
    rcases lt_trichotomy (degree cs v a) d with hl|he|hg
    · exact coord_below cs X₀ v u hin F d hF a hl
    · rw [← coord_same cs X₀ v u hin F d hF a he,← eval_repr cs X₀ v u hin]
      by_contra hh
      exact he.not_lt (h (Finsupp.mem_support_iff.mpr hh))
    rw [coord_above cs X₀ v u hin F d hF a hg,map_zero]
  intro h a ha
  change degree cs v a < d
  by_contra! he
  apply Finsupp.mem_support_iff.mp ha
  rw [eval_repr cs X₀ v u hin]
  rcases he.eq_or_lt with e|e
  · rw [coord_same cs X₀ v u hin F d hF a e.symm,h]
  rw [coord_above cs X₀ v u hin F d hF a e,map_zero]

include hin in
/-- Every class in the degree-d column quotient has a homogeneous lift. -/
theorem lift_filtered (d : ℕ) (x : Fiber cs v u → ℝ) (hx : x ∈ lower cs X₀ v u (d+1)) :
    ∃ F : stalk cs X₀ v u, (∀ f, (F.val f).IsHomogeneous d) ∧
      x - atOnes cs X₀ v u F ∈ lower cs X₀ v u d := by
  unfold lower at hx
  induction hx using span_induction with
  | mem x h =>
    obtain ⟨a,ha,rfl⟩ := h
    change degree cs v a < d+1 at ha
    rcases (Nat.lt_succ_iff.mp ha).eq_or_lt with h|h
    · refine ⟨B a,fun f => h ▸ basis_homogeneous cs X₀ v u hin a f,?_⟩
      have e : atOnes cs X₀ v u (B a) = E a := by
        funext f
        simp only [atOnes,basis_apply,specialized,Basis.mk_apply]
      rw [e,sub_self]
      exact zero_mem _
    refine ⟨0,fun _ => isHomogeneous_zero _ _ _,?_⟩
    have e : atOnes cs X₀ v u 0 = 0 := by ext; simp [atOnes]
    rw [e,sub_zero]
    exact subset_span ⟨a,h,rfl⟩
  | zero =>
    have e : atOnes cs X₀ v u 0 = 0 := by ext; simp [atOnes]
    exact ⟨0,fun _ => isHomogeneous_zero _ _ _,by rw [e,sub_zero]; exact zero_mem _⟩
  | add x y _ _ ih jh =>
    obtain ⟨F,hF,hx⟩ := ih
    obtain ⟨G,hG,hy⟩ := jh
    refine ⟨F+G,fun f => (hF f).add (hG f),?_⟩
    have e : atOnes cs X₀ v u (F+G) = atOnes cs X₀ v u F + atOnes cs X₀ v u G := by
      ext
      simp [atOnes]
    rw [e,add_sub_add_comm]
    exact add_mem hx hy
  | smul c x _ ih =>
    obtain ⟨F,hF,hx⟩ := ih
    refine ⟨(C c : R) • F,fun f => by simpa only [Nat.zero_add,coe_smul_of_tower,Pi.smul_apply,smul_eq_mul] using (isHomogeneous_C T c).mul (hF f),?_⟩
    have e : atOnes cs X₀ v u ((C c : R) • F) = c • atOnes cs X₀ v u F := by
      ext
      simp [atOnes]
    rw [e,←smul_sub]
    exact smul_mem _ c hx

end KLMasks.Stalk
