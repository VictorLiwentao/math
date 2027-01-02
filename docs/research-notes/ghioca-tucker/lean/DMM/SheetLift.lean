import DMM.SheetLocal
import DMM.SheetDiff

/-! A curve with finitely many translation periods stays irreducible
under affine isogenies if distinct local branches do not meet. -/
namespace DMM.CM.TorusGeometry
open Set Function
noncomputable section
variable [TopologicalSpace (EP ℂ)] {F : Set (Set Toroid)} (D : TorusGeometry F)
  {S V : Set Toroid} {φ : Toroid →+ Toroid} {a : Toroid}
include D

lemma upstairs_periods (hV : V ∈ D.list.carrier)
    (h : (fun x => φ x + a) '' V = S) (hi : S.Infinite) (hp : (periods S).Finite)
    (pt : ∀ z : Toroid, (fun x => φ x + a) ⁻¹' {z} ∈ F) : (periods V).Finite := by
  let f (x : Toroid) := φ x + a
  obtain ⟨v,hv⟩ := hV.2.2.2.nonempty
  have cut (z : Toroid) : (V ∩ f ⁻¹' {z}).Finite := by
    apply D.drop _ hV.1 hV.2.1 hV.2.2.1 _ (D.inter _ hV.1 _ (pt z))
    refine ⟨inter_subset_left,fun e => hi ((finite_singleton z).subset ?_)⟩
    rw [← h]
    rintro _ ⟨x,hx,rfl⟩
    exact (e hx).2
  have small := hp.biUnion (t := fun z => V ∩ f ⁻¹' {f v + z}) (fun z _ => cut _)
  apply (small.preimage (f := fun x => v+x) (fun _ _ _ _ e => add_left_cancel e)).subset
  intro z hz
  refine mem_iUnion₂.mpr ⟨φ z,period_image h hz,(hz v).mp hv,?_⟩
  change φ (v+z) + a = φ v + a + φ z
  rw [map_add,add_right_comm]

lemma lift_irreducible (_hs : S ∈ F) (ir : Indivisible F S) (ne : S ≠ univ)
    (hi : S.Infinite) (hp : (periods S).Finite) (sur : Surjective (fun x => φ x + a))
    (pt : ∀ z : Toroid, (fun x => φ x + a) ⁻¹' {z} ∈ F)
    (up : (fun x => φ x + a) ⁻¹' S ∈ F)
    (down : ∀ V ∈ F, (fun x => φ x + a) '' V ∈ F)
    (diff : ∀ V ∈ F, (fun z : Toroid × Toroid => z.1-z.2) '' (V ×ˢ V) ∈ F)
    (branch : SingleBranch F ((fun x => φ x + a) ⁻¹' S)) :
    Indivisible F ((fun x => φ x + a) ⁻¹' S) := by
  let f (x : Toroid) := φ x + a
  obtain ⟨C,hc,sub,irr,e⟩ := finite_decomposition D.toClosedFamily up
  have incl : S ⊆ ⋃₀ ((fun c => f '' c) '' C) := by
    intro s h
    obtain ⟨x,rfl⟩ := sur s
    obtain ⟨V,hV,hx⟩ := mem_sUnion.mp (show x ∈ ⋃₀ C by rw [e]; exact h)
    exact mem_sUnion.mpr ⟨_,mem_image_of_mem _ hV,mem_image_of_mem f hx⟩
  obtain ⟨_,⟨V,hV,rfl⟩,h⟩ :=
    into_component D.toClosedFamily (hc.image (fun c => f '' c))
      (by rintro _ ⟨c,hc',rfl⟩; exact down _ (sub hc')) ir hi.nonempty incl
  have inc : V ⊆ f ⁻¹' S := by rw [show f ⁻¹' S = ⋃₀ C from e.symm]; exact subset_sUnion_of_mem hV
  have eq : f '' V = S := Set.Subset.antisymm (image_subset_iff.mpr inc) h
  have hv : V ∈ D.list.carrier := by
    refine ⟨sub hV,irr V hV,?_,fun he => hi (eq ▸ he.image f)⟩
    intro g
    exact cover_proper ne sur (eq_univ_of_univ_subset (g ▸ inc))
  have fin := D.upstairs_periods hv eq hi hp pt
  have all := D.difference_full hv (diff V hv.1) fin
  have back : f ⁻¹' S ⊆ V := by
    intro z hz
    obtain ⟨x,hx,hxz⟩ := h hz
    let k := z-x
    have hk : φ k = 0 := by rw [show k = z-x from rfl,map_sub,add_right_cancel hxz,sub_self]
    have pres : MapsTo (fun y => y+k) (f ⁻¹' S) (f ⁻¹' S) := by
      intro y hy
      change φ (y+k) + a ∈ S
      rw [map_add,hk,add_zero]
      exact hy
    obtain ⟨⟨p,q⟩,⟨hp',hq⟩,d⟩ := eq_univ_iff_forall.mp all k
    have hk' : q + k = p := by rw [← show p-q = k from d,add_comm,sub_add_cancel]
    have m := branch.maps hv.1 hv.2.1 hv.2.2.2 inc (fun U hu => D.shift_closed U hu k)
      pres hq (by simpa only [hk'] using hp')
    have z' := m hx
    simpa only [k,add_comm x,sub_add_cancel] using z'
  exact (Set.Subset.antisymm inc back) ▸ hv.2.1
end
end DMM.CM.TorusGeometry
