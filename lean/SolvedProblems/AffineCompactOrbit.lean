module

public import SolvedProblems.AffineCompactAction
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section
namespace AffineCompact
variable {A : Type u} [LinearOrder A] {P : A → A → Prop} {V : Type v} [MulAction (Aut P) V]

/-- Every variable is fixed by the pointwise stabilizer of some finite set. -/
def Smooth (P : A → A → Prop) (V : Type v) [MulAction (Aut P) V] : Prop :=
  ∀ v : V, ∃ S : Finset A, ∀ g : Aut P, (∀ a ∈ S, g.ord a = a) → g • v = v

theorem Extension.agree_on {S T : Finset A} (h : T ⊆ S) {x y : Extension P} (e : x.val S = y.val S) :
    x.val T = y.val T :=
  (x.property S T h).symm.trans ((congrArg (fun w => w.restrict h) e).trans (y.property S T h))

/-- An assignment fixed by the stabilizer of the distinguished order gives a
locally constant family of assignments on the entire extension space. Each
finite list of values is realized by one translate of the original assignment. -/
theorem HomogeneousExpansion.orbit_family {L : Extension P} (M : HomogeneousExpansion L)
    (smooth : Smooth P V) {B : Type*} (s : V → B)
    (fixed : ∀ k : Aut P, k.pull L = L → ∀ v, s (k • v) = s v) :
    ∃ F : V → LocallyConstant (Extension P) B,
      (∀ (g : Aut P) v x, F (g • v) x = F v (g.pull x)) ∧
      ∀ (D : Finset V) (x : Extension P), ∃ h : Aut P, ∀ v ∈ D, F v x = s (h • v) := by
  classical
  choose supp hs using smooth
  choose witness hw using M.orbit
  have uniform (v : V) (g h : Aut P) (agree : (g.pull L).val (supp v) = (h.pull L).val (supp v)) :
      s (g • v) = s (h • v) := by
    obtain ⟨k,hk,align⟩ := M.align g h (supp v) agree
    have eq : (h⁻¹*k*g) • v = v := hs v _ (fun a ha => by simp [align a ha])
    have mov : k • (g • v) = h • v := by
      calc
        _ = h • ((h⁻¹*k*g) • v) := by simp [mul_smul]
        _ = _ := congrArg _ eq
    exact (fixed k hk _).symm.trans (congrArg s mov)
  let F (v : V) : LocallyConstant (Extension P) B := {
    toFun x := s (witness (supp v) (x.val (supp v)) • v)
    isLocallyConstant := ((IsLocallyConstant.iff_continuous _).mpr (Extension.continuous_project (supp v))).comp
      (fun w => s (witness (supp v) w • v)) }
  have eval (v : V) (x : Extension P) (g : Aut P) (h : (g.pull L).val (supp v) = x.val (supp v)) :
      F v x = s (g • v) := uniform v _ g ((hw _ _).trans h.symm)
  refine ⟨F, ?_, ?_⟩
  · intro g v x
    let S := supp (g • v) ∪ g.image (supp v)
    obtain ⟨h,agree⟩ := M.orbit S (x.val S)
    have left := Extension.agree_on (P := P) (show supp (g • v) ⊆ S from Finset.subset_union_left) agree
    have right := Extension.agree_on (P := P) (show g.image (supp v) ⊆ S from Finset.subset_union_right) agree
    have hr : ((h*g).pull L).val (supp v) = (g.pull x).val (supp v) := by
      rw [Aut.pull_mul]
      exact Aut.pull_at right
    rw [eval _ _ _ left, eval _ _ _ hr, mul_smul]
  · intro D x
    let S := D.biUnion supp
    obtain ⟨h,agree⟩ := M.orbit S (x.val S)
    exact ⟨h,fun v hv => eval _ _ _ (Extension.agree_on (Finset.subset_biUnion_of_mem supp hv) agree)⟩

end AffineCompact
