module
public import SolvedProblems.KazhdanLusztigDescent

/-! Passing to a complementary summand on each step of a filtration. -/
@[expose] public section
noncomputable section
namespace KLMasks.Moves
open Rule
open scoped Classical
variable {S W : Type*} [Group W] {n m : ℕ} {M : CoxeterMatrix S}
    (cs : CoxeterSystem M W) (w : Fin n → S)

open Submodule Module

section
variable {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

theorem rank_mod_same (A P Q : Submodule ℂ E)
    (h : ∀ x ∈ A, x ∈ P ↔ x ∈ Q) :
    finrank ℂ (A.map P.mkQ) = finrank ℂ (A.map Q.mkQ) := by
  have he : (P.mkQ.comp A.subtype).ker = (Q.mkQ.comp A.subtype).ker := by
    ext x
    simp only [LinearMap.mem_ker,LinearMap.comp_apply,mkQ_apply,Quotient.mk_eq_zero]
    exact h x x.property
  have a := (P.mkQ.comp A.subtype).finrank_range_add_finrank_ker
  have b := (Q.mkQ.comp A.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,range_subtype,he] at a
  rw [LinearMap.range_comp,range_subtype] at b
  exact Nat.add_right_cancel (a.trans b.symm)

theorem projected_rank (A L K : Submodule ℂ E) (J T : Module.End ℂ E)
    (hL : ∀ x ∈ L, J x ∈ L) (hA : ∀ x ∈ A, J x ∈ A)
    (hK : ∀ x ∈ K, J x = 0) (hπ : ∀ x, x - J x ∈ K)
    (hr : ∀ x ∈ A, J x ∈ A.map T) (hT : ∀ x, J (T x) = T x) :
    finrank ℂ (A.map (L ⊔ A.map T).mkQ) = finrank ℂ ((A ⊓ K).map L.mkQ) := by
  let P := L ⊔ A.map T
  have e : A.map P.mkQ = (A ⊓ K).map P.mkQ := by
    refine le_antisymm ?_ (map_mono inf_le_left)
    rintro _ ⟨x,hx,rfl⟩
    have hz : P.mkQ (J x) = 0 := Quotient.mk_eq_zero P |>.mpr
      (show J x ∈ L ⊔ A.map T from (le_sup_right : A.map T ≤ L ⊔ A.map T) (hr x hx))
    exact ⟨x-J x,⟨A.sub_mem hx (hA x hx),hπ x⟩,by rw [map_sub,hz,sub_zero]⟩
  rw [e]
  apply rank_mod_same
  intro x hx
  refine ⟨?_,fun h => (le_sup_left : L ≤ P) h⟩
  intro h
  obtain ⟨l,hl,_,⟨a,_,rfl⟩,rfl⟩ := mem_sup.mp h
  have hz := hK _ hx.2
  rw [map_add,hT] at hz
  have he : T a = -(J l) := by rw [eq_neg_iff_add_eq_zero,add_comm,hz]
  rw [he]
  exact L.add_mem hl (L.neg_mem (hL l hl))

end

variable (u : W) {w} {T j : Module.End ℂ (Free w)} {d : ℕ}

theorem project_range (ht : Preserves M T) (hj : Preserves M j) (hr : j.range = T.range)
    (x : Fiber cs w u → ℂ) (hx : x ∈ filtration cs w u d) :
    induced cs w u j x ∈ (filtration cs w u d).map (induced cs w u T) := by
  unfold filtration at hx
  induction hx using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨a,ha,rfl⟩ := hv
    have h : j (downAtom cs w a) ∈ T.range := hr ▸ LinearMap.mem_range_self j _
    obtain ⟨v,hv,he⟩ := grade_preimage ht (hj.1 _ _ (down_grade cs w a)) h
    refine ⟨_,grade_filtered cs w u ha hv,?_⟩
    rw [induced_apply cs u ht,he,columnAt,induced_apply cs u hj]
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact smul_mem _ _ hx

theorem project_identity (ht : Preserves M T) (hj : Preserves M j) (hr : j.range = T.range)
    (hi : j*j = j) (x : Fiber cs w u → ℂ) :
    induced cs w u j (induced cs w u T x) = induced cs w u T x := by
  obtain ⟨v,rfl⟩ := restrict_surjective cs w u x
  have h : T v ∈ j.range := hr.symm ▸ LinearMap.mem_range_self T _
  rw [induced_apply cs u ht,induced_apply cs u hj]
  obtain ⟨z,hz⟩ := h
  rw [← hz]
  exact congrArg (restrictAt cs w u) (LinearMap.congr_fun hi z)

/-- Dimension in filtration step d of the specialized image of U modulo
the lower columns. U will be the kernel containing the unit. -/
def stalkRank (w : Fin n → S) (U : Submodule ℂ (Free w)) (u : W) (d : ℕ) :=
  finrank ℂ ((filtration cs w u (d+1) ⊓ U.map (restrictAt cs w u)).map
    (filtration cs w u d).mkQ)

theorem project_stalk_rank (ht : Preserves M T) (hj : Preserves M j)
    (hr : j.range = T.range) (hi : j*j = j) (d : ℕ) :
    let A := filtration cs w u (d+1)
    let L := filtration cs w u d
    finrank ℂ (A.map (L ⊔ A.map (induced cs w u T)).mkQ) = stalkRank cs w j.ker u d :=
  projected_rank _ _ _ (induced cs w u j) _ (fun _ => induced_filtered cs u hj)
    (fun _ => induced_filtered cs u hj) (fun _ => induced_ker cs u hj)
    (induced_proj cs u hj hi) (project_range cs u ht hj hr) (project_identity cs u ht hj hr hi)

end KLMasks.Moves
