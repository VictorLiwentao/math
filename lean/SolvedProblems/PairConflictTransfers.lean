module

public import SolvedProblems.PairConflictTheta

@[expose] public section
noncomputable section
namespace PairConflictDiversity
open Finset Set
open scoped InnerProductSpace
variable {I J : Type*} [Fintype I] [Fintype J]

/-- Embed an old feasible family by assigning zero vectors to all new vertices. -/
theorem theta_embed {R : I → I → Prop} {S : J → J → Prop} (f : I ↪ J) {w : I → ℝ} {v : J → ℝ}
    (edges : ∀ i k, S (f i) (f k) → R i k) (weights : ∀ i,w i=v (f i)) :
    theta R w≤theta S v := by
  classical
  apply theta_le
  intro W
  let V (j : J) := if h : j ∈ Set.range f then W.vec h.choose else 0
  have atf (i : I) : V (f i)=W.vec i := by
    have hi : f i ∈ Set.range f := ⟨i,rfl⟩
    simp only [V,dif_pos hi]
    rw [f.injective hi.choose_spec]
  have out {j : J} (h : j∉Set.range f) : V j=0 := dif_neg h
  let ext : Witness S := ⟨W.dim,W.handle,V,W.norm_handle,by
    intro j
    by_cases h : j∈Set.range f
    · obtain ⟨i,rfl⟩ := h; simpa only [atf] using W.touch i
    · simp [out h],by
    intro j l e
    by_cases hj : j∈Set.range f
    · obtain ⟨i,rfl⟩ := hj
      by_cases hl : l∈Set.range f
      · obtain ⟨k,rfl⟩ := hl
        simpa only [atf] using W.ortho i k (edges i k e)
      · simp [out hl]
    · simp [out hj]⟩
  apply le_trans _ (le_theta ext v)
  change ∑ i, w i*‖W.vec i‖^2 ≤ ∑ j, v j*‖V j‖^2
  apply le_of_eq
  calc ∑ i, w i*‖W.vec i‖^2 = ∑ i,v (f i)*‖V (f i)‖^2 := by simp only [weights,atf]
       _ = ∑ j ∈ univ.image f,v j*‖V j‖^2 := by rw [sum_image f.injective.injOn]
       _ = _ := sum_subset (subset_univ _) (by
         intro j _ h
         have hj : j∉Set.range f := by simpa using h
         simp [out hj])

/-- Aggregate each clique of twins by summing its mutually orthogonal Gram vectors. -/
theorem theta_collapse {R : I → I → Prop} {S : J → J → Prop} (f : I → J) {w : I → ℝ} {v : J → ℝ}
    (clique : ∀ i k,i≠k → f i=f k → R i k)
    (edges : ∀ i k,S (f i) (f k) → R i k) (weights : ∀ i,w i=v (f i)) :
    theta R w≤theta S v := by
  classical
  apply theta_le
  intro W
  let fiber (j : J) := univ.filter (fun i => f i=j)
  let V (j : J) := ∑ i ∈ fiber j,W.vec i
  have member {i : I} {j : J} : i∈fiber j ↔ f i=j := by simp [fiber]
  have sq (j : J) : ‖V j‖^2 = ∑ i ∈ fiber j, ‖W.vec i‖^2 := by
    rw [←real_inner_self_eq_norm_sq]; unfold V; rw [sum_inner]
    apply sum_congr rfl
    intro i hi
    rw [inner_sum]
    calc ∑ k ∈ fiber j,⟪W.vec i,W.vec k⟫_ℝ = ⟪W.vec i,W.vec i⟫_ℝ :=
           sum_eq_single i (by
             intro k hk ne
             exact W.ortho _ _ (clique _ _ ne.symm ((member.mp hi).trans (member.mp hk).symm))) (by simp [hi])
         _ = _ := real_inner_self_eq_norm_sq _
  let ext : Witness S := ⟨W.dim,W.handle,V,W.norm_handle,by
    intro j; rw [sq]; unfold V; rw [inner_sum]; simp_rw [W.touch],by
    intro j l h
    unfold V; rw [sum_inner]
    apply sum_eq_zero
    intro i hi
    rw [inner_sum]
    apply sum_eq_zero
    intro k hk
    exact W.ortho i k (edges i k (by rwa [member.mp hi,member.mp hk]))⟩
  refine le_of_eq_of_le ?_ (le_theta ext v)
  change ∑ i,w i*‖W.vec i‖^2 = ∑ j,v j*‖V j‖^2
  simp only [sq,mul_sum,fiber,sum_filter]
  rw [sum_comm]
  simp [weights]

end PairConflictDiversity
