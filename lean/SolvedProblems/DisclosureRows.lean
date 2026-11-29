module

public import SolvedProblems.DisclosureBound
public import Mathlib.LinearAlgebra.Prod

@[expose] public section
namespace LinearDisclosure
open Module Submodule
variable {K S Z : Type*} [Field K] [AddCommGroup S] [Module K S]
  [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z] [FiniteDimensional K S]

/-- The rows of the message matrix are linear forms on the independent secret and
noise coordinates. Recovery means all pure secret rows lie in the joint row
span. Perfect privacy means that the only pure secret row in that span is zero. -/
theorem figure_six_noise_bound (M : V → Submodule K (S × Z)) (N : ℕ)
    (size : ∀ v, finrank K (M v) = N)
    (recovery : ∀ u v, (u,v) ∈ qualified → ∀ s : S, (s, (0 : Z)) ∈ M u ⊔ M v)
    (privacy : ∀ u v, (u,v) ∈ unqualified → ∀ s : S, (s, (0 : Z)) ∈ M u ⊔ M v → s = 0) :
    9 * finrank K S ≤ 5 * finrank K Z := by
  let P (v : V) : M v →ₗ[K] Z := (LinearMap.snd K S Z).comp (M v).subtype
  let U (v : V) := (P v).range
  have local_private (v : V) (s : S) (h : (s, (0 : Z)) ∈ M v) : s = 0 := by
    have around : ∀ v : V, ∃ w : V, (v,w) ∈ unqualified ∨ (w,v) ∈ unqualified := by decide
    obtain ⟨w, hw | hw⟩ := around v
    · exact privacy v w hw s ((le_sup_left : M v ≤ M v ⊔ M w) h)
    · exact privacy w v hw s ((le_sup_right : M v ≤ M w ⊔ M v) h)
  have pinj (v : V) : Function.Injective (P v) := by
    apply (LinearMap.ker_eq_bot).mp
    apply eq_bot_iff.mpr
    intro x hx
    have hx0 : x.val.2 = 0 := hx
    have hm : (x.val.1, (0 : Z)) ∈ M v := hx0 ▸ x.property
    change x = 0
    exact Subtype.ext (Prod.ext (local_private v _ hm) hx0)
  let E (v : V) : M v ≃ₗ[K] U v := LinearEquiv.ofBijective (P v).rangeRestrict
    ⟨fun x y h => pinj _ (congrArg Subtype.val h), (P v).surjective_rangeRestrict⟩
  let A (v : V) : U v →ₗ[K] S := (LinearMap.fst K S Z).comp ((M v).subtype.comp (E v).symm.toLinearMap)
  have graph (v : V) (z : U v) : (A v z, z.val) ∈ M v := by
    have hz := congrArg Subtype.val ((E v).apply_symm_apply z)
    change ((E v).symm z).val.2 = z.val at hz
    exact hz ▸ ((E v).symm z).property
  have coeff_unique (v : V) (s : S) (z : U v) (h : (s,z.val) ∈ M v) : A v z = s := by
    have hsub := (M v).sub_mem (graph v z) h
    apply sub_eq_zero.mp
    apply local_private v
    simpa using hsub
  apply intersection_bound U A N (fun v => (E v).symm.finrank_eq.trans (size v))
  · intro u v huv s
    obtain ⟨⟨a,b⟩,ha,⟨c,d⟩,hc,sum⟩ := Submodule.mem_sup.mp (recovery u v huv s)
    have hab : a+c = s := congrArg Prod.fst sum
    have hbd : b+d = 0 := congrArg Prod.snd sum
    have hd : d = -b := eq_neg_of_add_eq_zero_left (add_comm b d ▸ hbd)
    have hb : b ∈ U u := ⟨⟨_,ha⟩,rfl⟩
    have hn : -(c,d) ∈ M v := (M v).neg_mem hc
    have hn' : (-c,b) ∈ M v := by simpa [hd] using hn
    have hb' : b ∈ U v := ⟨⟨_,hn'⟩,rfl⟩
    have both : b ∈ common U {u,v} := by simp [common,hb,hb']
    refine ⟨⟨b,both⟩,?_⟩
    change A u ⟨b,_⟩ - A v ⟨b,_⟩ = s
    rw [coeff_unique u a _ ha,coeff_unique v (-c) _ hn',sub_neg_eq_add,hab]
  · intro u v huv z hu hv
    have both := (M u ⊔ M v).sub_mem
      ((le_sup_left : M u ≤ M u ⊔ M v) (graph u ⟨z,hu⟩))
      ((le_sup_right : M v ≤ M u ⊔ M v) (graph v ⟨z,hv⟩))
    apply sub_eq_zero.mp
    apply privacy u v huv
    simpa using both

end LinearDisclosure
