import DMM.ObstructionSlicesLineCurves

/-! Local conditions on the elliptic product sufficient to deduce
global irreducibility of the inverse curves. A local branch condition
alone allows arbitrarily many disjoint components. -/
noncomputable section
namespace DMM.CM
open Set Function
variable {F : Set (Set Toroid)} {S V : Set Toroid}

/-- At a point of a curve, an infinite irreducible subcurve passing
through the point contains a relative neighborhood of that point.
This is a local condition on the germs of the algebraic closed sets. -/
def SingleBranch (F : Set (Set Toroid)) (S : Set Toroid) : Prop :=
  ∀ V ∈ F, Indivisible F V → V.Infinite → V ⊆ S →
    ∀ x ∈ V, ∃ U ∈ F, x ∉ U ∧ S ⊆ V ∪ U

lemma SingleBranch.maps {f : Toroid → Toroid} (hs : SingleBranch F S)
    (hV : V ∈ F) (hi : Indivisible F V) (hin : V.Infinite) (inc : V ⊆ S)
    (pull : ∀ U ∈ F, f ⁻¹' U ∈ F) (pres : MapsTo f S S)
    {y : Toroid} (hy : y ∈ V) (hf : f y ∈ V) : MapsTo f V V := by
  obtain ⟨U,hU,ne,sub⟩ := hs _ hV hi hin inc _ hf
  have all : V ⊆ f ⁻¹' V ∪ f ⁻¹' U := fun _ hz => sub (pres (inc hz))
  exact (hi _ (pull V hV) _ (pull U hU) all).resolve_right (fun h => ne (h hy))

def rev₁ (z : Toroid) : Toroid := (-z.1,z.2)
def rev₂ (z : Toroid) : Toroid := (z.1,-z.2)

lemma sign_saturation (h₁ : MapsTo rev₁ V V) (h₂ : MapsTo rev₂ V V)
    (sur : eta '' V = eta '' S) (inc : V ⊆ S) : V = S := by
  apply Set.Subset.antisymm inc
  rintro ⟨a,b⟩ hab
  have h : eta (a,b) ∈ eta '' V := by rw [sur]; exact mem_image_of_mem eta hab
  obtain ⟨⟨x,y⟩,hxy,e⟩ := h
  have hp := (eta_eq _ _).mp e.symm
  change (a = x ∨ a = -x) ∧ (b = y ∨ b = -y) at hp
  rcases hp with ⟨rfl|rfl,rfl|rfl⟩
  · exact hxy
  · exact h₂ hxy
  · exact h₁ hxy
  · exact h₁ (h₂ hxy)

variable [TopologicalSpace (EP ℂ)]

/-- Usual algebraic closed-map and inverse-image properties. The only
conditions on the chosen curve concern individual points of its inverse
images. No global connectedness is imposed. -/
structure SheetGeometry (F : Set (Set Toroid)) (t : ℂ) : Prop where
  project : ∀ V ∈ F, ClosedByForms (eta '' V)
  flip₁ : ∀ V ∈ F, rev₁ ⁻¹' V ∈ F
  flip₂ : ∀ V ∈ F, rev₂ ⁻¹' V ∈ F
  point : ∀ z : Toroid, {z} ∈ F
  difference : ∀ V ∈ F, (fun z : Toroid × Toroid => z.1-z.2) '' (V ×ˢ V) ∈ F
  push : ∀ w : ScalarCover αCM βCM, Continuous w.lin → ∀ V ∈ F, coverMap w '' V ∈ F
  base : SingleBranch F (normalCurve t)
  localPull : ∀ w : ScalarCover αCM βCM, Continuous w.lin →
    ∀ j, SingleBranch F (sheets w (normalCurve t) j)

omit [TopologicalSpace (EP ℂ)] in
lemma period_image {φ : Toroid →+ Toroid} {a : Toroid}
    (h : (fun x => φ x + a) '' V = S) {z : Toroid} (hz : z ∈ periods V) :
    φ z ∈ periods S := by
  rw [← h]
  intro x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y+z,(hz y).mp hy,by dsimp only; rw [map_add,add_right_comm]⟩
  · rintro ⟨y,hy,e⟩
    refine ⟨y-z,(hz (y-z)).mpr (by rwa [sub_add_cancel]),?_⟩
    dsimp only at e ⊢
    rw [map_sub,sub_add_eq_add_sub,e,add_sub_cancel_right]

end DMM.CM
