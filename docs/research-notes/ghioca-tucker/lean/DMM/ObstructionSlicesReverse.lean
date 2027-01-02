import DMM.ObstructionSlicesDiagonal

/-! A finite-to-one closed correspondence whose first projection covers
the torus must cover the second torus as well. A proper closed subset
of a surface has a finite set of points meeting every infinite closed
subset. Parallel diagonals avoid the finitely many fibers above them. -/
namespace DMM
open Set Function
noncomputable section

lemma NoetherianSurface.finite_probe {X : Type*} {F : Set (Set X)}
    (D : NoetherianSurface F) {V : Set X} (hv : V ∈ F) (ne : V ≠ univ) :
    ∃ S : Set X, S.Finite ∧ ∀ W ∈ F, W ⊆ V → W.Infinite → (W ∩ S).Nonempty := by
  classical
  let point (p : D.list.carrier) := (D.list.infinite _ p.property).nonempty.choose
  refine ⟨_, (D.sparse hv ne).image point, ?_⟩
  intro W hw sub inf
  obtain ⟨C,hc,cf,irr,eu⟩ := finite_decomposition D.toClosedFamily hw
  have ex : ∃ U ∈ C, U.Infinite := by
    by_contra! h
    apply inf
    rw [← eu]
    exact hc.sUnion h
  obtain ⟨U,hu,hin⟩ := ex
  have incl : U ⊆ W := by rw [← eu]; exact subset_sUnion_of_mem hu
  have nu : U ≠ univ := fun eq => ne (eq_univ_of_univ_subset (eq ▸ incl.trans sub))
  let p : D.list.carrier := ⟨U,cf hu,irr _ hu,nu,hin⟩
  refine ⟨point p, incl (D.list.infinite _ p.property).nonempty.choose_spec,
    mem_image_of_mem point (x := p) ?_⟩
  change (U ∩ V).Infinite
  rwa [inter_eq_self_of_subset_left (incl.trans sub)]

namespace CM
variable [TopologicalSpace (EP ℂ)] {F : Set (Set Toroid)} (D : TorusGeometry F)
include D

theorem TorusGeometry.reverse_dominance {V : Set (Toroid × Toroid)}
    (dom : Dominates V) (image : Prod.snd '' V ∈ F)
    (restricted : ∀ U ∈ F, Prod.snd '' (V ∩ Prod.fst ⁻¹' U) ∈ F)
    (finite : ∀ y, {x | (x,y) ∈ V}.Finite) : ∀ y, ∃ x, (x,y) ∈ V := by
  classical
  intro y
  by_contra hy
  have proper : Prod.snd '' V ≠ univ := by
    intro e
    obtain ⟨⟨x,u⟩,h,he⟩ := show y ∈ Prod.snd '' V by rw [e]; exact mem_univ _
    change u = y at he
    exact hy ⟨x,he ▸ h⟩
  obtain ⟨S,hs,probe⟩ := D.finite_probe image proper
  let J := ⋃ z ∈ S, {x | (x,z) ∈ V}
  have fj : J.Finite := hs.biUnion (fun z _ => finite z)
  obtain ⟨u,hu⟩ := ((fj.image (fun x => x.1-x.2)).preimage xLift_inj.injOn).exists_notMem
  let L := (fun z => z + ((0 : EP ℂ),xLift u)) ⁻¹' cmDiagonal
  have closed : L ∈ F := D.shift_closed _ D.diagonal_closed _
  have inf : L.Infinite := by
    apply cover_infinite (W := cmDiagonal)
    · rw [cmDiagonal_eq]
      exact diag_infinite _
    · exact fun z => ⟨z-(0,xLift u),sub_add_cancel _ _⟩
  let W := Prod.snd '' (V ∩ Prod.fst ⁻¹' L)
  have winf : W.Infinite := by
    intro fw
    apply inf
    apply (fw.biUnion (t := fun z => {x | (x,z) ∈ V}) (fun z _ => finite z)).subset
    intro x hx
    obtain ⟨z,hz⟩ := dom x
    exact mem_iUnion₂.mpr ⟨z,⟨(x,z),⟨hz,hx⟩,rfl⟩,hz⟩
  obtain ⟨_,⟨⟨x,z⟩,⟨hv,hx⟩,rfl⟩,hz⟩ :=
    probe W (restricted _ closed) (image_mono inter_subset_left) winf
  apply hu
  refine ⟨x,mem_iUnion₂.mpr ⟨z,hz,hv⟩,?_⟩
  change x.1 + 0 = x.2 + xLift u at hx
  change x.1 - x.2 = xLift u
  rw [add_zero] at hx
  rw [hx,add_sub_cancel_left]

end CM
end
end DMM
