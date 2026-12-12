module
public import SolvedProblems.KazhdanLusztigGeneric

/-! Choose a maximal idempotent in the bottom-killing space. The dimension
used to prove termination is that of a subspace of operators. No finite
dimension of the underlying representation is required. -/
@[expose] public section
noncomputable section
namespace KLMasks.Projection
open Module MvPolynomial
open scoped Classical

variable {ι V : Type*} [Finite ι] [AddCommGroup V] [Module ℂ V]
    {F : (ι → ℂ) →ₗ[ℂ] End ℂ V} {p : End ℂ V}

def fixedSpace (F : (ι → ℂ) →ₗ[ℂ] End ℂ V) (p : End ℂ V) : Submodule ℂ F.range where
  carrier := {x | p*x.val = x.val}
  zero_mem' := mul_zero _
  add_mem' := fun {a b} ha hb => by
    change p*(a.val+b.val) = a.val+b.val
    rw [mul_add,ha,hb]
  smul_mem' := fun c a ha => by
    change p*(c • a.val) = c • a.val
    rw [mul_smul_comm,ha]

theorem maximal (F : (ι → ℂ) →ₗ[ℂ] End ℂ V) :
    ∃ p ∈ F.range, p*p = p ∧
      ∀ k ∈ F.range, k*k = k → p*k = 0 → k*p = 0 → k = 0 := by
  have : FiniteDimensional ℂ F.range := LinearMap.finiteDimensional_range F
  let sizes : Set ℕ := {n | ∃ p ∈ F.range, p*p = p ∧ finrank ℂ (fixedSpace F p) = n}
  have nonempty : sizes.Nonempty := ⟨_,0,F.range.zero_mem,zero_mul _,rfl⟩
  have bound : BddAbove sizes := by
    refine ⟨finrank ℂ F.range,?_⟩
    rintro n ⟨q,_,_,rfl⟩
    exact (fixedSpace F q).finrank_le
  obtain ⟨p,hp,hi,hmax⟩ := Nat.sSup_mem nonempty bound
  refine ⟨p,hp,hi,fun k hk he hl hr => ?_⟩
  have hi' : (p+k)*(p+k) = p+k := by rw [add_mul,mul_add,mul_add,hi,he,hl,hr]; simp
  have hdim : finrank ℂ (fixedSpace F (p+k)) ≤ finrank ℂ (fixedSpace F p) := by
    rw [hmax]
    exact le_csSup bound ⟨p+k,F.range.add_mem hp hk,hi',rfl⟩
  have hle : fixedSpace F p ≤ fixedSpace F (p+k) := by
    intro x hx
    change p*x.val = x.val at hx
    change (p+k)*x.val = x.val
    have h₀ : k*x.val = 0 := by rw [←hx,←mul_assoc,hr,zero_mul]
    rw [add_mul,hx,h₀,add_zero]
  have hk' : (⟨k,hk⟩ : F.range) ∈ fixedSpace F p := by
    rw [Submodule.eq_of_le_of_finrank_le hle hdim]
    change (p+k)*k = k
    rw [add_mul,hl,he,zero_add]
  exact (show p*k = k from hk').symm.trans hl

end KLMasks.Projection
