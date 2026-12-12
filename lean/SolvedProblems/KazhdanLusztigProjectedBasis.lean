module
public import SolvedProblems.KazhdanLusztigRankComparison

/-! The projected down-step monomials in the specialized stalk, indexed by
the selected masks themselves. The projection is common to all endpoints
and degrees. -/
@[expose] public section
noncomputable section
namespace KLMasks.Moves
open Rule
open scoped Classical
variable {S W : Type*} [Group W] {n : ℕ} {M : CoxeterMatrix S}
    (cs : CoxeterSystem M W) (w : Fin n → S)
open Submodule Module Graph

/-- Reduce the value of the projection 1 − j at the endpoint modulo lower columns. -/
def projected (u : W) (d : ℕ) (j : Module.End ℂ (Free w)) (a : Mask n) :=
  (filtration cs w u d).mkQ (restrictAt cs w u ((1-j) (downAtom cs w a)))

def reducedImage (u : W) (d : ℕ) (U : Submodule ℂ (Free w)) :=
  (filtration cs w u (d+1) ⊓ U.map (restrictAt cs w u)).map (filtration cs w u d).mkQ

def projectRow (u : W) (d : ℕ) (j : Module.End ℂ (Free w)) :=
  (filtration cs w u d).mkQ.comp (1 - induced cs w u j)

variable {w} (u : W) (d : ℕ) {j T : Module.End ℂ (Free w)}

theorem kills_before (ht : Preserves M T) (hj : Preserves M j) (hr : j.range = T.range) (hi : j*j = j) :
    beforeBare cs w u d T ≤ (projectRow cs w u d j).ker := by
  rw [before_eq cs w u d ht]
  rintro v hv
  obtain ⟨l,hl,_,⟨a,_,rfl⟩,rfl⟩ := mem_sup.mp hv
  rw [LinearMap.mem_ker,projectRow,LinearMap.comp_apply,LinearMap.sub_apply,
    Module.End.one_apply,map_add,project_identity cs u ht hj hr hi,add_sub_add_right_eq_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (sub_mem hl (induced_filtered cs u hj hl))

theorem row_image (hj : Preserves M j) (hi : j*j = j) :
    (filtration cs w u (d+1)).map (projectRow cs w u d j) =
      reducedImage cs w u d j.ker := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨x-induced cs w u j x,⟨sub_mem hx (induced_filtered cs u hj hx),
      induced_proj cs u hj hi x⟩,rfl⟩
  rintro _ ⟨x,⟨hx,hk⟩,rfl⟩
  refine ⟨x,hx,?_⟩
  rw [projectRow,LinearMap.comp_apply,LinearMap.sub_apply,Module.End.one_apply,
    induced_ker cs u hj hk,sub_zero]

variable [LinearOrder (Slot w)] (g : Choice M w)

theorem projected_set (hj : Preserves M j) (T : Module.End ℂ (Free w)) :
    let b := bareBlock cs w u d
    let B := b ⁻¹' (second cs w g u d).basisSet
    let v := (blocks cs w T u d).col
    projected cs w u d j '' {a | Chosen cs w g u d a} =
      (projectRow cs w u d j ∘ v ∘ b) '' B := by
  let G := second cs w g u d
  have h (a : Col cs w u d) (ha : a.block = 2) :
      projectRow cs w u d j ((blocks cs w T u d).col a) = projected cs w u d j a.mask := by
    rw [block_zero cs w u d T a (by rw [ha]; decide),columnAt,projected,projectRow,
      LinearMap.comp_apply,LinearMap.sub_apply,Module.End.one_apply,induced_apply cs u hj,
      LinearMap.sub_apply,Module.End.one_apply]
    simp only [map_sub]
  apply Set.Subset.antisymm
  · rintro _ ⟨a,⟨s,hs,x,hx,hb,rfl⟩,rfl⟩
    have he : s = G.basisSet := (G.selected_iff (even M w) _).mp hs
    subst s
    exact ⟨⟨x,hb⟩,hx,h x hb⟩
  rintro _ ⟨⟨x,hb⟩,hx,rfl⟩
  exact ⟨x.mask,⟨G.basisSet,G.basis_selected (even M w),x,hx,hb,rfl⟩,(h x hb).symm⟩

theorem projected_span {z : Slot w → ℂ} (ht : Preserves M (operator z)) (hj : Preserves M j)
    (hr : j.range = (operator z).range) (hi : j*j = j) (h : BasisAt cs w g z u d) :
    span ℂ (projected cs w u d j '' {a | Chosen cs w g u d a}) =
      reducedImage cs w u d j.ker := by
  let b := bareBlock cs w u d
  let B := b ⁻¹' (second cs w g u d).basisSet
  let v := (blocks cs w (operator z) u d).col
  let P := beforeBare cs w u d (operator z)
  let F := projectRow cs w u d j
  have hk : P ≤ F.ker := kills_before cs u d ht hj hr hi
  have hs : span ℂ ((P.mkQ ∘ v ∘ b) '' B) =
      (filtration cs w u (d+1)).map P.mkQ := by
    unfold BasisAt at h
    rw [slot_blocks] at h
    rw [←bare_map_eq cs w u d (operator z),bareSpan,map_span,←Set.range_comp]
    exact h.2
  have hh := congrArg (Submodule.map (P.liftQ F hk)) hs
  rw [map_span,←Set.image_comp,←map_comp,liftQ_mkQ] at hh
  rw [projected_set cs u d g hj (operator z),←row_image cs u d hj hi]
  exact hh

theorem projected_basis {z : Slot w → ℂ} (ht : Preserves M (operator z)) (hj : Preserves M j)
    (hr : j.range = (operator z).range) (hi : j*j = j) (h : BasisAt cs w g z u d) :
    LinearIndepOn ℂ (projected cs w u d j) {a | Chosen cs w g u d a} ∧
      span ℂ (projected cs w u d j '' {a | Chosen cs w g u d a}) =
        reducedImage cs w u d j.ker := by
  have hs := projected_span cs u d g ht hj hr hi h
  refine ⟨?_,hs⟩
  let C := {a | Chosen cs w g u d a}
  let := Fintype.ofFinite C
  have he := count_at cs w g u d h
  rw [count_masks,bare_map_eq,before_eq cs w u d ht,project_stalk_rank cs u ht hj hr hi] at he
  change LinearIndependent ℂ (C.domRestrict (projected cs w u d j))
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  rw [Set.range_domRestrict]
  change Fintype.card C = finrank ℂ (span ℂ (projected cs w u d j '' C))
  rw [hs,←Nat.card_eq_fintype_card]
  exact Int.ofNat_inj.mp he

/-- A single complement realizes all of the selected mask bases of the
specified summand. The scalar condition concerns its endomorphisms. -/
theorem simultaneous_projected_bases {p : Module.End ℂ (Free w)}
    (hp : BottomSummand M p) (hs : ScalarTop M p) :
    ∃ j : Module.End ℂ (Free w), Preserves M j ∧ j*j = j ∧ j.ker = p.ker ∧
      ∀ u d, LinearIndepOn ℂ (projected cs w u d j) {a | Chosen cs w g u d a} ∧
        span ℂ (projected cs w u d j '' {a | Chosen cs w g u d a}) =
          reducedImage cs w u d p.ker := by
  obtain ⟨x,_,⟨j,hj,_,hi,hk,hr⟩,hb⟩ := splitting g cs hp.preserves hp.bottom hp.idem hs
  refine ⟨j,hj,hi,hk,fun u d => ?_⟩
  have ht : Preserves M (operator (slotMap g (fun c => (x c:ℂ)))) :=
    ((mem_colors g _).mp ⟨_,rfl⟩).1
  rw [←hk]
  exact projected_basis cs u d g ht hj hr hi (hb u d).1

end KLMasks.Moves
