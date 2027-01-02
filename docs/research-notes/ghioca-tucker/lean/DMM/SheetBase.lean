import DMM.SheetLocal
import DMM.NormalImage
import DMM.NormalPeriods

/-! Each ramification section has a point. The component
surjecting onto the normal section therefore meets its two reflections.
Single branching forces it to contain its full orbit under the signs. -/
namespace DMM.CM
open Set Function
noncomputable section
variable [TopologicalSpace (EP ℂ)] {F : Set (Set Toroid)} {t : ℂ}

theorem base_indivisible (D : TorusGeometry F) (G : SheetGeometry F t)
    (ht : Specialize.RegularFiber t) : Indivisible F (normalCurve t) := by
  obtain ⟨C,hc,sub,irr,e⟩ := finite_decomposition D.toClosedFamily (D.closed_normal t)
  obtain ⟨V,hv,proj⟩ := normal_image_component ht hc (fun c j => G.project c (sub j)) e
  have inc : V ⊆ normalCurve t := by rw [← e]; exact subset_sUnion_of_mem hv
  have hi : V.Infinite := fun bad => normal_image_infinite t (proj ▸ bad.image eta)
  have hit (p : Toroid) (hp : p ∈ normalCurve t) : ∃ v ∈ V, eta v = eta p := by
    change eta p ∈ eta '' V
    rw [proj]
    exact mem_image_of_mem eta hp
  have ip : Indivisible F V := irr _ hv
  have s₁ : MapsTo rev₁ V V := by
    obtain ⟨p,hp,h⟩ := normal_fixed_fst t
    obtain ⟨v,hv',eq⟩ := hit p hp
    have a : v.1 = p.1 := ((eta_eq v p).mp eq).1.elim id (fun q => q.trans h.symm)
    have b : rev₁ v = v := Prod.ext (by change -v.1 = v.1; rw [a,← h]) rfl
    apply G.base.maps (sub hv) ip hi inc G.flip₁ _ hv' (b.symm ▸ hv')
    intro z hz
    have ez : eta (rev₁ z) = eta z := (eta_eq _ _).mpr ⟨.inr rfl,.inl rfl⟩
    change octicVanishing t (eta (rev₁ z))
    rwa [ez]
  have s₂ : MapsTo rev₂ V V := by
    obtain ⟨p,hp,h⟩ := normal_fixed_snd t
    obtain ⟨v,hv',eq⟩ := hit p hp
    have a : v.2 = p.2 := ((eta_eq v p).mp eq).2.elim id (fun q => q.trans h.symm)
    have b : rev₂ v = v := Prod.ext rfl (by change -v.2 = v.2; rw [a,← h])
    apply G.base.maps (sub hv) ip hi inc G.flip₂ _ hv' (b.symm ▸ hv')
    intro z hz
    have ez : eta (rev₂ z) = eta z := (eta_eq _ _).mpr ⟨.inl rfl,.inr rfl⟩
    change octicVanishing t (eta (rev₂ z))
    rwa [ez]
  exact sign_saturation s₁ s₂ proj inc ▸ ip

end
end DMM.CM
