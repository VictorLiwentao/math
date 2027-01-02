import DMM.ObstructionSlicesLineCurves

/-! The difference set of a curve with finite stabilizer fills the torus
whenever that image is closed. A proper image would contain only finitely
many translates of the curve, each coming from finitely many points. -/
namespace DMM.CM.TorusGeometry
open Set
noncomputable section

variable [TopologicalSpace (EP ℂ)] {F : Set (Set Toroid)} (D : TorusGeometry F)
include D

lemma difference_full {V : Set Toroid} (hv : V ∈ D.list.carrier)
    (closed : (fun z : Toroid × Toroid => z.1 - z.2) '' (V ×ˢ V) ∈ F)
    (fin : (periods V).Finite) :
    (fun z : Toroid × Toroid => z.1 - z.2) '' (V ×ˢ V) = Set.univ := by
  by_contra proper
  let W := (fun z : Toroid × Toroid => z.1 - z.2) '' (V ×ˢ V)
  let T (v : Toroid) := (fun x => x + v) ⁻¹' V
  have tf : (T '' V).Finite := by
    apply ((D.sparse closed proper).image Subtype.val).subset
    rintro _ ⟨v, hv', rfl⟩
    have ht : T v ∈ D.list.carrier := D.translated_curve hv v
    have incl : T v ⊆ W := fun x hx => ⟨(x + v, v), ⟨hx, hv'⟩, add_sub_cancel_right _ _⟩
    refine ⟨⟨_, ht⟩, ?_, rfl⟩
    change (T v ∩ W).Infinite
    rw [inter_eq_self_of_subset_left incl]
    exact D.list.infinite _ ht
  have fiber (U : Set Toroid) (hu : U ∈ T '' V) : {v | T v = U}.Finite := by
    obtain ⟨w, _, rfl⟩ := hu
    apply (fin.image (fun p => p + w)).subset
    intro v he
    refine ⟨v - w, ?_, sub_add_cancel _ _⟩
    intro x
    have e : x - w ∈ T w ↔ x - w ∈ T v := by rw [show T v = T w from he]
    change x - w + w ∈ V ↔ x - w + v ∈ V at e
    rwa [sub_add_cancel, show x - w + v = x + (v - w) by abel] at e
  apply D.list.infinite _ hv
  apply (tf.biUnion fiber).subset
  intro v h
  exact mem_iUnion₂.mpr ⟨T v, mem_image_of_mem _ h, rfl⟩

end
end DMM.CM.TorusGeometry
