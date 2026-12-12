module
public import SolvedProblems.KazhdanLusztigTopCorner

/-! A test for scalar endomorphisms using only the first graph. It is an
equivalence, not a proof that every reduced word passes the test. -/
@[expose] public section
noncomputable section
namespace KLMasks.Moves
open Rule Projection
open scoped Classical
variable {S : Type*} {n : ℕ} {M : CoxeterMatrix S} {w : Fin n → S}
    [LinearOrder (Slot w)] (g : Choice M w)

variable {p : Module.End ℂ (Free w)}

theorem subtract_scalar {V : Type*} [AddCommGroup V] [Module ℂ V]
    {T p : Module.End ℂ V} (hp : p*p = p) (hl : p*T = 0) (hr : T*p = 0) (c : ℂ) :
    (1-p)*(T-c • (1 : Module.End ℂ V))*(1-p) = T-c • (1-p) := by
  have hi : (1-p)*(1-p) = 1-p := IsIdempotentElem.one_sub hp
  rw [mul_sub (1-p) T,sub_mul,supported hl hr,mul_smul_comm,mul_one,smul_mul_assoc,hi]

omit [LinearOrder (Slot w)] in
theorem Preserves.scalar (M : CoxeterMatrix S) (w : Fin n → S) (c : ℂ) :
    Preserves M (c • (1 : Module.End ℂ (Free w))) := by
  refine ⟨fun d _ h => (grade w d).smul_mem c h,?_,?_⟩
  · intro μ
    exact (Commute.one_left _).smul_left c
  intro s
  exact (Commute.one_left _).smul_left c

/-- Every map in the test comes from a color vector, so the obstruction
can be expressed by finitely many quadratic equations on slots. -/
def SquareZeroTest (p : Module.End ℂ (Free w)) : Prop :=
  ∀ x : Color w g → ℂ,
    let T := operator (slotMap g x)
    p*T = 0 → T*p = 0 → T*T = 0 → T = 0

theorem scalar_iff (h : BottomSummand M p) :
    ScalarTop M p ↔ SquareZeroTest g p := by
  have s : Summand (colorMap g) p :=
    ⟨colors_closed g,(mem_colors g _).mpr ⟨h.preserves,h.bottom⟩,h.idem⟩
  constructor
  · intro hs x T hl hr _
    exact (supported hl hr).symm.trans
      (top_vanishes g s hs ((colorMap g) x) (LinearMap.mem_range_self (colorMap g) x))
  intro test
  have hi (k) (hk : k ∈ (colorMap g).range) (hl : p*k = 0) (hr : k*p = 0) (he : k*k = k) :
      k = 0 := by
    obtain ⟨h₁,h₂⟩ := (mem_colors g _).mp hk
    rcases h.indecomposable k h₁ he hl hr with hz|hz
    · exact hz
    rw [hz,LinearMap.sub_apply,Module.End.one_apply,h.bottom,sub_zero] at h₂
    simp [atom] at h₂
  have hv := s.vanishes hi (by
    rintro _ ⟨x,rfl⟩
    exact test x)
  intro T hT hl hr
  obtain ⟨c,hc⟩ := on_bottom hT
  have hk : T - c • (1 : Module.End ℂ (Free w)) ∈ (colorMap g).range := by
    apply (mem_colors g _).mpr
    exact ⟨hT.sub (Preserves.scalar M w c),by
      rw [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,hc,sub_self]⟩
  exact ⟨c,sub_eq_zero.mp ((subtract_scalar h.idem hl hr c).symm.trans (hv _ hk))⟩

end KLMasks.Moves
