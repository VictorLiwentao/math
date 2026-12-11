module
public import SolvedProblems.KazhdanLusztigPolynomial
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! A root cuts out a prime divisor, and two roots determine the same
divisor exactly when their reflections agree. Extra polynomial coordinates
are allowed. -/
@[expose] public section
noncomputable section
namespace KLMasks.Stalk
open MvPolynomial
open scoped Classical
variable {S W T : Type*} [Group W] {M : CoxeterMatrix S} (cs : CoxeterSystem M W)
    (X₀ : S → T)

def reflAt (v : W) (i : S) := v * cs.simple i * v⁻¹
def alpha (v : W) (i : S) := cs.geometricRepresentation v (Finsupp.single i 1)

theorem reflect_self (v : W) (i : S) : reflAt cs v i * v = v * cs.simple i := by
  simp [reflAt,mul_assoc]

theorem reflection (v : W) (i : S) : cs.IsReflection (reflAt cs v i) :=
  (cs.isReflection_simple i).conj v

theorem invariant (v : W) (u w : S →₀ ℝ) :
    M.geometricForm (cs.geometricRepresentation v u) (cs.geometricRepresentation v w) =
      M.geometricForm u w := by
  induction v using cs.simple_induction generalizing u w with
  | one => simp
  | simple i => rw [cs.geometricRepresentation_simple,M.geometricForm_geometricReflection]
  | mul a b ha hb => rw [map_mul,Module.End.mul_apply,Module.End.mul_apply,ha,hb]

theorem alpha_norm (v : W) (i : S) :
    M.geometricForm (alpha cs v i) (alpha cs v i) = 1 := by
  rw [alpha,invariant,M.geometricForm_single_self]

theorem reflection_apply (v : W) (i : S) (z : S →₀ ℝ) :
    cs.geometricRepresentation (reflAt cs v i) z =
      z - (2 * M.geometricForm (alpha cs v i) z) • alpha cs v i := by
  have h : cs.geometricRepresentation v (cs.geometricRepresentation v⁻¹ z) = z := by
    rw [←Module.End.mul_apply,←map_mul,mul_inv_cancel,map_one,Module.End.one_apply]
  have he := invariant cs v (Finsupp.single i 1) (cs.geometricRepresentation v⁻¹ z)
  rw [h] at he
  rw [reflAt,map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply,
    cs.geometricRepresentation_simple,M.geometricReflection_apply,map_sub,map_smul,h,← he]
  rfl

theorem root_neg (v : W) (i : S) :
    rootPolynomial cs X₀ (v * cs.simple i) i = -rootPolynomial cs X₀ v i := by
  rw [rootPolynomial,cs.geometricRepresentation_mul_simple_single,map_neg]
  rfl

theorem root_prime (v : W) (i : S) : Prime (rootPolynomial cs X₀ v i) := by
  have hn := rootPolynomial_ne cs X₀ v i
  apply Irreducible.prime
  apply irreducible_of_totalDegree_eq_one ((rootPolynomial_homogeneous cs X₀ v i).totalDegree hn)
  intro x hx
  apply isUnit_iff_ne_zero.mpr
  rintro rfl
  apply hn
  ext d
  simpa using hx d

theorem root_dvd_of_eq {v w : W} {i j : S}
    (he : reflAt cs v i = reflAt cs w j) :
    rootPolynomial cs X₀ v i ∣ rootPolynomial cs X₀ w j := by
  let z := alpha cs w j
  have eq := reflection_apply cs v i z
  rw [he,reflection_apply] at eq
  change z - (2 * M.geometricForm z z) • z =
    z - (2 * M.geometricForm (alpha cs v i) z) • alpha cs v i at eq
  have hz : M.geometricForm z z = 1 := alpha_norm cs w j
  rw [hz,mul_one,mul_smul] at eq
  have eq' : z = M.geometricForm (alpha cs v i) z • alpha cs v i := by
    exact (smul_right_injective _ (by norm_num : (2:ℝ) ≠ 0)) (sub_right_inj.mp eq)
  change _ ∣ Finsupp.linearCombination ℝ (fun i => (X (X₀ i) : MvPolynomial T ℝ)) z
  rw [eq',map_smul,smul_eq_C_mul]
  exact dvd_mul_left _ _

theorem root_coeff (hin : Function.Injective X₀) (v : W) (i j : S) :
    (rootPolynomial cs X₀ v i).coeff (Finsupp.single (X₀ j) 1) = alpha cs v i j := by
  classical
  unfold rootPolynomial alpha
  generalize cs.geometricRepresentation v (Finsupp.single i 1) = z
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h k => simp [h,k]
  | single a b =>
    by_cases h : a = j
    · subst a
      simp
    simp [coeff_X,h,hin.ne h,
      Finsupp.single_left_inj Nat.one_ne_zero]

theorem eq_of_root_dvd (hin : Function.Injective X₀) {v w : W} {i j : S}
    (hd : rootPolynomial cs X₀ v i ∣ rootPolynomial cs X₀ w j) :
    reflAt cs v i = reflAt cs w j := by
  obtain ⟨P,hP⟩ := hd
  have hp := rootPolynomial_ne cs X₀ v i
  have hq := rootPolynomial_ne cs X₀ w j
  have hne : P ≠ 0 := by intro he; simp [he,hq] at hP
  have hdeg := (rootPolynomial_homogeneous cs X₀ w j).totalDegree hq
  rw [hP,totalDegree_mul_of_isDomain hp hne,
    (rootPolynomial_homogeneous cs X₀ v i).totalDegree hp] at hdeg
  obtain ⟨c,rfl⟩ : ∃ c, P = C c :=
    ⟨_,totalDegree_eq_zero_iff_eq_C.mp (by omega)⟩
  have hα : alpha cs w j = c • alpha cs v i := by
    ext a
    rw [Finsupp.smul_apply,← root_coeff cs X₀ hin w j,← root_coeff cs X₀ hin v i,
      hP,mul_comm,coeff_C_mul,smul_eq_mul]
  have he := alpha_norm cs w j
  rw [hα,map_smul,map_smul,LinearMap.smul_apply,alpha_norm,smul_eq_mul,smul_eq_mul,mul_one] at he
  apply cs.geometricRepresentation_injective
  apply LinearMap.ext
  intro z
  rw [reflection_apply,reflection_apply,hα,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_smul]
  rw [show 2 * (c * M.geometricForm (alpha cs v i) z) * c =
    2 * M.geometricForm (alpha cs v i) z by linear_combination 2 * M.geometricForm (alpha cs v i) z * he]

end KLMasks.Stalk
