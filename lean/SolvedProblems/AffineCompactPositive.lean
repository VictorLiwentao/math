module

public import SolvedProblems.AffineCompactRamsey
public import SolvedProblems.AffineCompactFixed

@[expose] public section
namespace AffineCompact
open TopologicalSpace
variable {A : Type u} [LinearOrder A] {P : A → A → Prop} {V : Type v} [MulAction (Aut P) V]
variable {C B : Type*} [AddCommGroup B] [Fintype B]

/-- Relations can be arbitrary affine cosets, with the arity allowed to vary
from one constraint to another. -/
def Instance.Affine (I : Instance C V B) : Prop :=
  ∀ c, ∃ (H : AddSubgroup (Fin (I.arity c) → B)) (b : Fin (I.arity c) → B),
    ∀ t, t ∈ I.relation c ↔ t-b ∈ H

/-- Over the homogeneous Ramsey expansion, an invariant normalized clopen
charge converts every finitely satisfiable affine instance on a smooth set
into an automorphism-invariant solution. -/
theorem affine_fixed_of_charge {L : Extension P} (expanded : HomogeneousExpansion L)
    (ramsey : RamseyExpansion L) (smooth : Smooth P V) (I : Instance C V B)
    (affine : I.Affine) (inv : I.Invariant (Aut P)) (fin : I.FinSat)
    (μ : SignedCharge (Extension P))
    (invariant : ∀ (g : Aut P) C, μ.value (g.pullClopen C) = μ.value C) :
    ∃ t : V → B, (∀ (g : Aut P) v, t (g • v) = t v) ∧ I.solves t := by
  classical
  obtain ⟨s,sol,fixed⟩ := ramsey.fixed_solution smooth I inv fin
  obtain ⟨F,equiv,finite⟩ := expanded.orbit_family smooth s fixed
  choose H base rel using affine
  have joint (c : C) (x : Extension P) : (fun i => F (I.varAt c i) x) - base c ∈ H c := by
    let D := Finset.univ.image (I.varAt c)
    obtain ⟨h,hh⟩ := finite D x
    have eq : (fun i => F (I.varAt c i) x) = (fun i => s (h • I.varAt c i)) :=
      funext (fun i => hh _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    rw [eq]
    exact (rel c _).mp (inv h s sol c)
  obtain ⟨t,ht,hsol⟩ := μ.fixed_affine_solution Aut.pull Aut.continuous_pull invariant
    (fun g v => g • v) I.arity I.varAt base H F equiv joint
  exact ⟨t,ht,fun c => (rel c _).mpr (hsol c)⟩

/-- The ground-universe fixed-solution property used in the paper holds
whenever the ordered poset has a homogeneous expansion by a linear extension
with its embedding Ramsey property. The normalized charge is constructed. -/
theorem affine_fixed_solution (tr : ∀ {a b c}, P a b → P b c → P a c) (ir : ∀ a, ¬P a a)
    {L : Extension P} (expanded : HomogeneousExpansion L) (ramsey : RamseyExpansion L)
    (smooth : Smooth P V) (I : Instance C V B) (affine : I.Affine)
    (inv : I.Invariant (Aut P)) (fin : I.FinSat) :
    ∃ t : V → B, (∀ (g : Aut P) v, t (g • v) = t v) ∧ I.solves t := by
  obtain ⟨m,h1,h0,ha,hg⟩ := invariant_clopen_charge P tr ir
  exact affine_fixed_of_charge expanded ramsey smooth I affine inv fin ⟨m,h1,h0,ha⟩ hg

end AffineCompact
