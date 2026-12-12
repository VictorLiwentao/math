module
public import SolvedProblems.KazhdanLusztigColorSpace
public import SolvedProblems.KazhdanLusztigGraphMap

/-! The generic complement and the common bases are obtained from the
same rational color vector. The inputs concerning the top summand are
explicit. No claim about an arbitrary Coxeter system providing that
summand is made here. -/
@[expose] public section
noncomputable section
namespace KLMasks.Moves
open Rule Projection
open scoped Classical
variable {S : Type*} {n : ℕ} {M : CoxeterMatrix S} {w : Fin n → S}
    [LinearOrder (Slot w)] (g : Choice M w)

variable {p : Module.End ℂ (Free w)}

theorem generic_complement (hp : Preserves M p) (h₀ : p (atom (unitState w)) = 0)
    (hi : p*p = p) (hs : ScalarTop M p) :
    ∃ P : MvPolynomial (Color w g) ℂ, P ≠ 0 ∧ ∀ x, MvPolynomial.eval x P ≠ 0 →
      IsCompl p.ker (operator (slotMap g x)).range ∧
      ∃ j ∈ (colorMap g).range, IsIdempotentElem j ∧ j.ker = p.ker ∧
        j.range = (operator (slotMap g x)).range := by
  have h : Summand (colorMap g) p :=
    ⟨colors_closed g,(mem_colors g _).mpr ⟨hp,h₀⟩,hi⟩
  exact h.generic (top_vanishes g h hs)

/-- Under the scalar endomorphism assumption on the kernel of the supplied
projection, the very same rational colors split off that kernel and realize
all the selected bases. The resulting projection is itself in the space
of homogeneous commuting operators that kill the unit. -/
theorem splitting {W : Type*} [Group W] (cs : CoxeterSystem M W)
    (hp : Preserves M p) (h₀ : p (atom (unitState w)) = 0) (hi : p*p = p)
    (hs : ScalarTop M p) :
    ∃ x : Color w g → ℚ,
      let z := slotMap g (fun c => (x c : ℂ))
      let T := operator z
      IsCompl p.ker T.range ∧
      (∃ j, Preserves M (w := w) j ∧ j (atom (unitState w)) = 0 ∧
        IsIdempotentElem j ∧ j.ker = p.ker ∧ j.range = T.range) ∧
      ∀ u d, BasisAt cs w g z u d ∧
        (second cs w g u d).evaluated (fun c => (x c : ℂ)) = blocks cs w T u d := by
  obtain ⟨P,hP,h⟩ := generic_complement g hp h₀ hi hs
  obtain ⟨x,hx,_,hb⟩ := common_bases cs w g P hP
  obtain ⟨hc,j,hj,hj',hk,hr⟩ := h _ hx
  obtain ⟨hm,hb'⟩ := (mem_colors g _).mp hj
  exact ⟨x,hc,⟨j,hm,hb',hj',hk,hr⟩,fun u d => ⟨hb u d,evaluated_blocks cs w g _ u d⟩⟩

end KLMasks.Moves
