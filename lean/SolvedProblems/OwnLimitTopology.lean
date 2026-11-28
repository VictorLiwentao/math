module

public import SolvedProblems.OwnLimit
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Order
public import Mathlib.Order.Filter.Cofinite

@[expose] public section

namespace OwnLimit

open Set Filter Topology

noncomputable def bits (x : Point) : ℕ → Bool := fun j => @decide (j ∈ x) (Classical.propDecidable _)

theorem bits_eq {x y : Point} {j : ℕ} : bits x j = bits y j ↔ (j ∈ x ↔ j ∈ y) := by
  classical
  simp [bits]

def fromBits (x : ℕ → Bool) : Point := {j | x j = true}

@[simp] theorem bits_fromBits (x : ℕ → Bool) : bits (fromBits x) = x := by
  funext j
  cases hx : x j <;> simp [fromBits,bits,hx]

theorem prefix_density {s : ℕ → ℕ → Bool} (dense : DenseRange s) : DenseSequence (fromBits ∘ s) := by
  intro y k
  let U := ⋂ j : Fin k, {x : ℕ → Bool | x j.val = bits y j.val}
  have o : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro j
    change IsOpen ((fun x : ℕ → Bool => x j.val) ⁻¹' {bits y j.val})
    exact (isOpen_discrete _).preimage (continuous_apply j.val)
  have yU : bits y ∈ U := mem_iInter.mpr fun _ => rfl
  obtain ⟨i,hi⟩ := dense.exists_mem_open o ⟨_,yU⟩
  refine ⟨i,fun j hj => bits_eq.mp ?_⟩
  rw [Function.comp_apply,bits_fromBits]
  exact mem_iInter.mp hi ⟨j,hj⟩

theorem convergence_iff {s : ℕ → ℕ → Bool} {B x : Point} :
    Converges (fromBits ∘ s) B x ↔ B.Infinite ∧ Tendsto s (cofinite ⊓ 𝓟 B) (𝓝 (bits x)) := by
  classical
  have unit (j i : ℕ) : (s i j = bits x j) ↔ (j ∈ (fromBits ∘ s) i ↔ j ∈ x) := by
    simpa only [Function.comp_apply,bits_fromBits] using (bits_eq (x := (fromBits ∘ s) i) (y := x) (j := j))
  constructor
  · rintro ⟨inf,h⟩
    refine ⟨inf,tendsto_pi_nhds.mpr (fun j => ?_)⟩
    apply tendsto_nhds_of_eventually_eq
    rw [eventually_inf_principal,eventually_cofinite]
    apply (h (j+1)).subset
    intro i hi
    push Not at hi
    exact ⟨hi.1,fun near => hi.2 ((unit j i).mpr (near j (by omega)))⟩
  · rintro ⟨inf,h⟩
    refine ⟨inf,fun k => ?_⟩
    have ev (j : Fin k) : ∀ᶠ i in cofinite ⊓ 𝓟 B, s i j.val = bits x j.val :=
      (tendsto_pi_nhds.mp h j.val) (isOpen_discrete {bits x j.val} |>.mem_nhds (Set.mem_singleton _))
    have all := (Filter.eventually_all.mpr ev)
    rw [eventually_inf_principal,eventually_cofinite] at all
    apply all.subset
    rintro i ⟨hi,bad⟩ hh
    exact bad (fun j hj => (unit j i).mp (hh hi ⟨j,hj⟩))

/-- Filipów–Kwela–Leonetti's self-realizing ideal for a dense Cantor
sequence. The stronger conclusion permits repetitions in the enumeration. -/
theorem cantor_fixed_ideal (s : ℕ → ℕ → Bool) (dense : DenseRange s) :
    ∃ I : Set (Set ℕ), IsIndexIdeal I ∧
      ∀ x : Set ℕ, x ∈ I ↔ ∃ B : Set ℕ, B ∉ I ∧ B.Infinite ∧ Tendsto s (cofinite ⊓ 𝓟 B) (𝓝 (bits x)) := by
  obtain ⟨I,ideal,e⟩ := fixed_ideal (prefix_density dense)
  refine ⟨I,ideal,fun x => ?_⟩
  calc x ∈ I ↔ x ∈ limits (fromBits ∘ s) I := Set.ext_iff.mp e _
       _ ↔ _ := exists_congr fun _ => and_congr_right fun _ => convergence_iff

end OwnLimit
