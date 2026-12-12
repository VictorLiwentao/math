module
public import SolvedProblems.KazhdanLusztigBlockSpan
public import SolvedProblems.KazhdanLusztigSplitting
public import SolvedProblems.KazhdanLusztigObstruction

/-! The matching count computes a graded dimension of the summand containing the unit under the scalar corner condition. -/
@[expose] public section
noncomputable section
namespace KLMasks.Moves
open Rule
open scoped Classical
variable {S W : Type*} [Group W] {n m : ℕ} {M : CoxeterMatrix S}
    (cs : CoxeterSystem M W) (w : Fin n → S)

open Submodule Module Graph
variable [LinearOrder (Slot w)] (g : Choice M w)
    (u : W) (d : ℕ)

theorem count_at {z : Slot w → ℂ} (h : BasisAt cs w g z u d) :
    (maskPolynomial cs w g u).coeff d =
      (finrank ℂ ((bareSpan cs w u d (operator z)).map
        (beforeBare cs w u d (operator z)).mkQ) : ℤ) := by
  rw [count_masks,count_bare]
  unfold BasisAt at h
  rw [slot_blocks] at h
  let b := bareBlock cs w u d
  let P := beforeBare cs w u d (operator z)
  let v := (blocks cs w (operator z) u d).col
  let y := P.mkQ ∘ v ∘ b
  let B := b ⁻¹' (second cs w g u d).basisSet
  let := Fintype.ofFinite B
  obtain ⟨hi,he⟩ := h
  change LinearIndepOn ℂ y B at hi
  change span ℂ (y '' B) = span ℂ (Set.range y) at he
  have hs : (bareSpan cs w u d (operator z)).map P.mkQ = span ℂ (Set.range y) := by
    rw [bareSpan,map_span,←Set.range_comp]
  rw [hs,←he,← Set.range_domRestrict]
  change (Nat.card B : ℤ) = _
  rw [Nat.card_eq_fintype_card]
  exact congrArg Nat.cast (finrank_span_eq_card hi).symm

omit [LinearOrder (Slot w)] in
theorem bare_map_eq (T : Module.End ℂ (Free w)) :
    (bareSpan cs w u d T).map (beforeBare cs w u d T).mkQ =
    (filtration cs w u (d+1)).map (beforeBare cs w u d T).mkQ := by
  have he : (filtration cs w u d).map (beforeBare cs w u d T).mkQ = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr (lower_before cs w u d T hx)
  rw [bare_decomposition cs w u d T,Submodule.map_sup,he,bot_sup_eq]

variable {w} {p : Module.End ℂ (Free w)}

theorem projected_count (g : Choice M w) (hp : Preserves M p)
    (h₀ : p (atom (unitState w)) = 0) (hi : p*p = p) (hs : ScalarTop M p) :
    ∀ u d, (maskPolynomial cs w g u).coeff d = (stalkRank cs w p.ker u d : ℤ) := by
  obtain ⟨x,_,⟨j,hj,_,hj',hk,hr⟩,hb⟩ := splitting g cs hp h₀ hi hs
  let z := slotMap g (fun a => (x a:ℂ))
  have ht : Preserves M (operator z) :=
    ((mem_colors g _).mp ⟨fun a => (x a:ℂ),rfl⟩).1
  intro u d
  rw [count_at cs w g u d (hb u d).1,bare_map_eq,before_eq cs w u d ht,←hk]
  exact congrArg Nat.cast (project_stalk_rank cs u ht hj hr hj' d)

/-- An unconditional indecomposable exists in this model. The square-zero
test suffices for its specialized ranks to compute every graph coefficient
at once, for every choice of order and minor. -/
theorem bottom_comparison (w : Fin n → S) :
    ∃ p : Module.End ℂ (Free w), BottomSummand M p ∧
      ∀ (_ : LinearOrder (Slot w)) (g : Choice M w), SquareZeroTest g p →
        ∀ u d, (maskPolynomial cs w g u).coeff d = (stalkRank cs w p.ker u d : ℤ) := by
  obtain ⟨p,hp,_⟩ := exists_bottom M w
  exact ⟨p,hp,fun _ g h => projected_count cs g hp.preserves hp.bottom hp.idem
    ((scalar_iff g hp).mpr h)⟩

end KLMasks.Moves
