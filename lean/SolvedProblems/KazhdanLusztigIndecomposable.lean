module
public import SolvedProblems.KazhdanLusztigBottom

/-! An indecomposable direct summand containing the unit, in the graded
complex operator model. Its endomorphisms need not be assumed scalar
to construct it. That stronger statement is a separate obligation. -/
@[expose] public section
noncomputable section
namespace KLMasks.Moves
open Rule Projection
open scoped Classical
variable {S : Type*} {n : ℕ} {M : CoxeterMatrix S} {w : Fin n → S}

theorem orthogonal_remainder {V : Type*} [AddCommGroup V] [Module ℂ V]
    {p e : Module.End ℂ V} (hp : p*p = p) (he : e*e = e) (hl : p*e = 0) (hr : e*p = 0) :
    let r := 1-p-e
    r*r = r ∧ p*r = 0 ∧ r*p = 0 := by
  have h₁ : p*(1-p) = 0 := by rw [mul_sub,mul_one,hp,sub_self]
  have h₂ : (1-p)*p = 0 := by rw [sub_mul,one_mul,hp,sub_self]
  have h₃ : (1-p)*e = e := by rw [sub_mul,one_mul,hl,sub_zero]
  have h₄ : e*(1-p) = e := by rw [mul_sub,mul_one,hr,sub_zero]
  have h₅ : (1-p)*(1-p) = 1-p := by rw [mul_sub,mul_one,h₂,sub_zero]
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [sub_mul,mul_sub,h₅,h₃,mul_sub e,h₄,he,sub_self,sub_zero]
  · rw [mul_sub,h₁,hl,sub_self]
  · rw [sub_mul,h₂,hr,sub_self]

/-- The chosen summand is ker p. Its identity extended by zero is 1-p.
The idempotent criterion says exactly that no further splitting of
this summand by degree-preserving commuting maps is possible. -/
structure BottomSummand (M : CoxeterMatrix S) (p : Module.End ℂ (Free w)) : Prop where
  preserves : Preserves M p
  bottom : p (atom (unitState w)) = 0
  idem : p*p = p
  indecomposable : ∀ e : Module.End ℂ (Free w), Preserves M e → e*e = e →
    p*e = 0 → e*p = 0 → e = 0 ∨ e = 1-p

theorem exists_bottom (M : CoxeterMatrix S) (w : Fin n → S) :
    ∃ p : Module.End ℂ (Free w), BottomSummand M p ∧
      IsCompl p.ker p.range ∧ atom (unitState w) ∈ p.ker ∧ p.ker ≠ ⊥ := by
  let u := Fintype.equivFin (Slot w)
  let := LinearOrder.lift' u u.injective
  obtain ⟨g⟩ := has_choice M w
  obtain ⟨p,hp,hi,hmax⟩ := Projection.maximal (colorMap g)
  obtain ⟨h,h₀⟩ := (mem_colors g _).mp hp
  have he : IsIdempotentElem p := hi
  have hm : atom (unitState w) ∈ p.ker := h₀
  have hn : p.ker ≠ ⊥ := by
    intro hbot
    rw [hbot,Submodule.mem_bot] at hm
    simp [atom] at hm
  refine ⟨p,⟨h,h₀,hi,?_⟩,(LinearMap.IsIdempotentElem.isCompl he).symm,hm,hn⟩
  intro e hE he hl hr
  rcases idempotent_bottom hE he with hz|hz
  · exact Or.inl (hmax e ((mem_colors g e).mpr ⟨hE,hz⟩) he hl hr)
  obtain ⟨hr₁,hr₂,hr₃⟩ := orthogonal_remainder hi he hl hr
  have hk : 1-p-e ∈ (colorMap g).range := by
    refine (mem_colors g _).mpr ⟨((Preserves.one M w).sub h).sub hE,?_⟩
    rw [LinearMap.sub_apply,LinearMap.sub_apply,Module.End.one_apply,h₀,hz,sub_zero,sub_self]
  exact Or.inr (sub_eq_zero.mp (hmax _ hk hr₁ hr₂ hr₃)).symm

end KLMasks.Moves
