module
public import SolvedProblems.PowerLociInvariantAtoms
@[expose] public section
noncomputable section
namespace PowerLoci
open Function Classical
variable {B C : Type*} [PartialOrder B] [BoundedOrder B] [PartialOrder C] [BoundedOrder C]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : B→ℝ} {ν : C→ℝ}

def componentMap (e : Iso (meanMass (ι:=ι) μ) (meanMass (ι:=ι) ν)) (i j : ι) (x : B) : C := e (single i x) j

theorem map_single {e : Iso (meanMass (ι:=ι) μ) (meanMass (ι:=ι) ν)} {i j : ι}
    (h : e (single i ⊤)=single j ⊤) (x : B) : e (single i x)=single j (componentMap e i j x) := by
  apply le_single_iff
  rw [←h]
  exact e.toOrderIso.monotone (single_mono _ le_top)

theorem symm_atom {e : Iso (meanMass (ι:=ι) μ) (meanMass (ι:=ι) ν)} {i j : ι}
    (h : e (single i ⊤)=single j ⊤) : e.reverse (single j ⊤)=single i ⊤ := by rw [←h,e.reverse_apply]

theorem component_rev {e : Iso (meanMass (ι:=ι) μ) (meanMass (ι:=ι) ν)} {i j : ι}
    (h : e (single i ⊤)=single j ⊤) (x : B) :
    componentMap e.reverse j i (componentMap e i j x)=x := by
  change e.reverse (single j (componentMap e i j x)) i=x
  rw [←map_single h x,e.reverse_apply,single_at]

def restricted {e : Iso (meanMass (ι:=ι) μ) (meanMass (ι:=ι) ν)} {i j : ι}
    (μ0 : μ ⊥=0) (ν0 : ν ⊥=0) (h : e (single i ⊤)=single j ⊤) : Iso μ ν where
  toOrderIso := {
    toFun := componentMap e i j
    invFun := componentMap e.reverse j i
    left_inv := component_rev h
    right_inv := component_rev (symm_atom h)
    map_rel_iff' := by
      intro a b
      constructor
      · intro le
        have below : e (single i a) ≤ e (single i b) := by rw [map_single h a,map_single h b]; exact single_mono j le
        simpa using (e.toOrderIso.le_iff_le.mp below) i
      · intro le; exact e.toOrderIso.monotone (single_mono i le) j }
  mass := by
    intro x
    letI : Nonempty ι := ⟨i⟩
    have eq := e.mass (single i x)
    change meanMass ν (e (single i x)) = meanMass μ (single i x) at eq
    rw [map_single h,single_mass μ0,single_mass ν0] at eq
    exact mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) eq

theorem restricted_intertwines {e : Iso (meanMass (ι:=ι) μ) (meanMass (ι:=ι) ν)}
    {F : ι→Aut μ} {G : ι→Aut ν} (inter : Intertwines e (diagonal F) (diagonal G))
    (μ0 : μ ⊥=0) (ν0 : ν ⊥=0) {i j : ι} (h : e (single i ⊤)=single j ⊤) :
    Intertwines (restricted μ0 ν0 h) (F i) (G j) := by
  intro x
  have eq := congrFun (inter (single i x)) j
  rw [diagonal_single,diag_apply] at eq
  exact eq

theorem restricted_power {r : Aut (meanMass (ι:=ι) μ)} (μ0 : μ ⊥=0) {i : ι}
    (stay : r (single i ⊤)=single i ⊤) (n : ℕ) (F : ι→Aut μ)
    (root : ∀ x,(r : (ι→B)→_)^[n] x=diagonal F x) : HasRoot n (F i) := by
  let q := restricted μ0 μ0 stay
  refine ⟨q,fun x => ?_⟩
  have inter (x : B) : single i (q x)=r (single i x) := (map_single stay x).symm
  have eq := congrFun (inter_iter inter n x) i
  simpa only [single_at,root,diagonal_single] using eq

end PowerLoci
