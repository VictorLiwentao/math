import DMM.EllipticIsogeny
import DMM.AnalyticSegre
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The two complex endomorphisms and the infinite family of lines
through the origin in the product torus. -/
noncomputable section
namespace DMM.CM
open Function Set
open scoped Classical

def JCM := I Complex.I_sq
def αCM : EP ℂ →+ EP ℂ := alpha Complex.I_sq
def βCM : EP ℂ →+ EP ℂ := alpha (i := -Complex.I) (by rw [neg_sq,Complex.I_sq])

lemma JCM_sq (x : EP ℂ) : JCM (JCM x) = -x := rot_sq Complex.I_sq x
lemma αCM_apply (x : EP ℂ) : αCM x = x + x + JCM x := rfl
lemma βCM_apply (x : EP ℂ) : βCM x = x + x - JCM x := by
  rw [βCM,alpha_apply,rot_neg Complex.I_sq,sub_eq_add_neg]
  rfl

lemma αCM_surj : Surjective αCM := alpha_surj _
lemma βCM_surj : Surjective βCM := alpha_surj _
lemma αCM_kernel : ∃ x : EP ℂ, x ≠ 0 ∧ αCM x = 0 := alpha_kernel _

theorem diag_infinite (j : ℕ) : (Set.range (diagDir αCM βCM j)).Infinite := by
  intro h
  apply Set.infinite_univ (α := ℂ)
  apply (h.image (fun p => (xPair p.1).1)).subset
  intro x _
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (x^3-x) (by decide : 0 < 2)
  let P : EP ℂ := .some x y ((eqn x y).mpr hy)
  obtain ⟨Q,hQ⟩ := αCM_surj.iterate j P
  exact ⟨diagDir αCM βCM j Q,⟨Q,rfl⟩,show (xPair (αCM^[j] Q)).1 = x by rw [hQ]; rfl⟩

theorem diag_succ (j : ℕ) :
    torus αCM βCM '' Set.range (diagDir αCM βCM j) = Set.range (diagDir αCM βCM (j+1)) := by
  rw [← Set.range_comp]
  congr 1
  funext x
  simp only [comp_apply,diagDir,iterate_succ_apply']
  rfl
end DMM.CM
