module

public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Group.Subgroup.Finite

@[expose] public section
namespace AffineCompact
open TopologicalSpace

/-- A normalized finitely additive integer charge on clopen subsets. -/
structure SignedCharge (X : Type u) [TopologicalSpace X] where
  value : Clopens X → ℤ
  top : value ⊤ = 1
  bot : value ⊥ = 0
  add : ∀ C D, Disjoint C D → value (C ⊔ D) = value C + value D

namespace SignedCharge
variable {X : Type u} [TopologicalSpace X] (μ : SignedCharge X)

def fiber {T : Type*} (f : LocallyConstant X T) (t : T) : Clopens X :=
  ⟨{x | f x = t},f.isLocallyConstant.isClopen_fiber _⟩

private theorem fiber_disjoint {T : Type*} (f : LocallyConstant X T) {a b : T} (ne : a ≠ b) :
    Disjoint (fiber f a) (fiber f b) :=
  Clopens.coe_disjoint.mp (Set.disjoint_left.mpr (fun _ ha hb => ne (ha.symm.trans hb)))

private theorem finite_add {T : Type*} (f : LocallyConstant X T) (s : Finset T) :
    μ.value (s.sup (fiber f)) = ∑ t ∈ s, μ.value (fiber f t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using μ.bot
  | insert a s ha ih =>
    rw [Finset.sup_insert,Finset.sum_insert ha,μ.add _ _ (Finset.disjoint_sup_right.mpr ?_),ih]
    exact fun b hb => fiber_disjoint f (fun eq => ha (eq ▸ hb))

theorem fiber_mass {T : Type*} [Fintype T] (f : LocallyConstant X T) :
    ∑ t, μ.value (fiber f t) = 1 := by
  classical
  rw [← μ.finite_add]
  have top : Finset.univ.sup (fiber f) = ⊤ := by
    apply SetLike.coe_injective
    ext x
    simp only [Clopens.coe_finset_sup,Set.mem_iUnion,Finset.mem_univ,exists_true_left,Clopens.coe_top,Set.mem_univ,iff_true]
    exact ⟨f x,rfl⟩
  rw [top,μ.top]

/-- Integrate a locally constant function into a finite abelian group against
the signed charge. Negative and positive coefficients use integer multiples. -/
noncomputable def integral {B : Type*} [AddCommGroup B] [Fintype B] (f : LocallyConstant X B) : B :=
  ∑ b, μ.value (fiber f b) • b

private theorem fiber_map {T B : Type*} [Fintype T] [DecidableEq B] (f : LocallyConstant X T) (k : T → B) (b : B) :
    μ.value (fiber (f.map k) b) = ∑ t, if k t = b then μ.value (fiber f t) else 0 := by
  classical
  let s := Finset.univ.filter (fun t => k t = b)
  have eq : fiber (f.map k) b = s.sup (fiber f) := by
    apply SetLike.coe_injective
    ext x
    simp only [Clopens.coe_finset_sup,Set.mem_iUnion, s, Finset.mem_filter,Finset.mem_univ,true_and]
    change k (f x) = b ↔ ∃ t, ∃ _ : k t = b, f x = t
    exact ⟨fun h => ⟨_,h,rfl⟩, fun ⟨_,h,ht⟩ => ht ▸ h⟩
  rw [eq,μ.finite_add,Finset.sum_filter]

theorem integral_map {T B : Type*} [Fintype T] [AddCommGroup B] [Fintype B]
    (f : LocallyConstant X T) (k : T → B) :
    μ.integral (f.map k) = ∑ t, μ.value (fiber f t) • k t := by
  classical
  unfold integral
  simp_rw [μ.fiber_map f k,Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_eq_single (k t)]
  · simp
  · intro b _ h
    simp [Ne.symm h]
  · simp

/-- Integer averaging with total mass one preserves an arbitrary affine coset
of a subgroup of a finite product of finite abelian groups. -/
theorem integral_mem_coset {B I : Type*} [AddCommGroup B] [Fintype B] [Fintype I]
    (v : I → LocallyConstant X B) (H : AddSubgroup (I → B)) (b₀ : I → B)
    (h : ∀ x, (fun i => v i x) - b₀ ∈ H) : (fun i => μ.integral (v i)) - b₀ ∈ H := by
  classical
  let joint := LocallyConstant.unflip v
  let m (t : I → B) := μ.value (fiber joint t)
  have mean : (fun i => μ.integral (v i)) = ∑ t, m t • t := by
    funext i
    have coord : joint.map (fun t => t i) = v i := LocallyConstant.ext (fun _ => rfl)
    simpa [Finset.sum_apply,m,coord] using μ.integral_map joint (fun t => t i)
  have all (t : I → B) : m t • (t-b₀) ∈ H := by
    by_cases ht : ∃ x, joint x = t
    · obtain ⟨x,rfl⟩ := ht
      exact H.zsmul_mem (h x) _
    · have empty : fiber joint t = ⊥ := by
        apply SetLike.coe_injective
        exact Set.eq_empty_iff_forall_notMem.mpr (fun x hx => ht ⟨x,hx⟩)
      simp [m,empty,μ.bot]
  have add := H.sum_mem (t := Finset.univ) (fun t _ => all t)
  simp only [zsmul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,show ∑ t, m t = 1 from μ.fiber_mass joint,one_smul] at add
  rwa [mean]

end SignedCharge
end AffineCompact
