module
public import SolvedProblems.KazhdanLusztigDivisibility

/-! The down-step monomials give a homogeneous basis of the polynomial
restriction image. This proof works by elimination over the polynomial
ring itself, without a Hilbert series comparison. -/
@[expose] public section
noncomputable section
namespace KLMasks.Stalk
open Submodule
open scoped Classical
variable {S W T : Type*} [Group W] {M : CoxeterMatrix S} (cs : CoxeterSystem M W)
    (X₀ : S → T) {n : ℕ}
local notation "R" => MvPolynomial T ℝ
local notation "ρ" => rootPolynomial cs X₀

variable (v : Fin n → S) (u : W)

def restriction : (Mask n → R) →ₗ[R] (Fiber cs v u → R) where
  toFun F f := F f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def stalk : Submodule R (Fiber cs v u → R) :=
  (tables cs X₀ v).map (restriction cs v u)

theorem eliminate (hin : Function.Injective X₀) (m k : ℕ) (h : 2^n ≤ k + m)
    (F : Mask n → R) (hF : F ∈ tables cs X₀ v)
    (hz : ∀ f, endpoint cs v f = u → code cs v f < k → F f = 0) :
    restriction cs v u F ∈ span R (Set.range (fun a f : Fiber cs v u => adjusted cs ρ v a f)) := by
  induction m generalizing k F with
  | zero =>
    have he : restriction cs v u F = 0 := by
      funext f
      exact hz f f.property (lt_of_lt_of_le (code_lt cs v f) (by omega))
    rw [he]
    exact zero_mem _
  | succ m ih =>
    by_cases ha : ∃ a, endpoint cs v a = u ∧ code cs v a = k
    · obtain ⟨a,ha,hk⟩ := ha
      have he : Earlier cs v a F := by
        intro f hf hc
        exact hz f (hf.trans ha) (hc.trans_eq hk)
      obtain ⟨c,hc⟩ := (pivot_extra cs X₀ hin v a).1 F hF he
      let G := F - c • adjusted cs ρ v a
      have hg : G ∈ tables cs X₀ v :=
        sub_mem hF (smul_mem _ _ (table_adjusted cs X₀ v a))
      have hgz : ∀ f, endpoint cs v f = u → code cs v f < k+1 → G f = 0 := by
        intro f hf hl
        have same := ha.trans hf.symm
        simp only [G,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
        by_cases e : code cs v f = k
        · have eq := code_unique cs v a f same (hk.trans e.symm)
          rw [←eq,hc,diag,mul_comm,sub_self]
        rw [hz f hf (by omega),adjusted_triangular cs ρ v a f same (by omega),mul_zero,sub_zero]
      have hG := ih (k+1) (by omega) G hg hgz
      have hA : restriction cs v u (adjusted cs ρ v a) ∈
          span R (Set.range (fun i f : Fiber cs v u => adjusted cs ρ v i f)) :=
        subset_span ⟨⟨a,ha⟩,rfl⟩
      simpa only [G,map_sub,map_smul,sub_add_cancel] using
        add_mem hG (smul_mem _ c hA)
    apply ih (k+1) (by omega) F hF
    intro f hf hl
    have hne : code cs v f ≠ k := fun e => ha ⟨f,hf,e⟩
    exact hz f hf (by omega)

theorem span_eq_stalk (hin : Function.Injective X₀) :
    span R (Set.range (fun a f : Fiber cs v u => downColumn cs X₀ v a f)) =
      stalk cs X₀ v u := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact mem_map.mpr ⟨_,subset_span ⟨Rule.descents cs v a,rfl⟩,rfl⟩
  intro F hF
  obtain ⟨G,hG,rfl⟩ := mem_map.mp hF
  exact adjusted_le_monomial cs ρ v u
    (eliminate cs X₀ v u hin (2^n) 0 (by omega) G hG (by simp))

def basis (hin : Function.Injective X₀) :
    Module.Basis (Fiber cs v u) R (stalk cs X₀ v u) :=
  (Module.Basis.span (column_independent cs X₀ v u)).map
    (LinearEquiv.ofEq _ _ (span_eq_stalk cs X₀ v u hin))

theorem basis_apply (hin : Function.Injective X₀) (a f : Fiber cs v u) :
    (basis cs X₀ v u hin a).val f = downColumn cs X₀ v a f := by
  rw [basis,Module.Basis.map_apply,Module.Basis.span_apply]
  rfl

theorem basis_homogeneous (hin : Function.Injective X₀) (a f : Fiber cs v u) :
    ((basis cs X₀ v u hin a).val f).IsHomogeneous (degree cs v a) := by
  rw [basis_apply]
  exact column_homogeneous cs X₀ v a f

theorem basis_specialization (hin : Function.Injective X₀) :
    LinearIndependent ℝ (fun a f : Fiber cs v u =>
      MvPolynomial.eval (fun _ => (1 : ℝ)) ((basis cs X₀ v u hin a).val f)) := by
  simp only [basis_apply]
  exact specialized_independent cs X₀ v u

end KLMasks.Stalk
