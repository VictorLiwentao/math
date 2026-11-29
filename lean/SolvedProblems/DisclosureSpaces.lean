module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace LinearDisclosure
open Module Submodule
variable {K S Z : Type*} [Field K] [AddCommGroup S] [Module K S]
  [AddCommGroup Z] [Module K Z]
abbrev V := Fin 8

/-- Indices 0--3 are Alice's inputs and 4--7 are Bob's inputs. -/
def qualified : Finset (V × V) := {(0,4),(1,4),(1,5),(2,4),(2,5),(2,6),(3,6),(3,7)}
def unqualified : Finset (V × V) := {(0,5),(0,6),(1,6),(1,7),(2,7),(3,4)}

def common (U : V → Submodule K Z) (T : Finset V) : Submodule K Z :=
  { carrier := {z | ∀ v ∈ T,z ∈ U v}
    add_mem' := fun hx hy v hv => (U v).add_mem (hx v hv) (hy v hv)
    zero_mem' := fun v _ => (U v).zero_mem
    smul_mem' := fun r _ hx v hv => (U v).smul_mem r (hx v hv) }

theorem common_le (U : V → Submodule K Z) {A B : Finset V} (h : A ⊆ B) :
    common U B ≤ common U A := fun _ hz i hi => hz i (h hi)

theorem common_at (U : V → Submodule K Z) {A : Finset V} {v : V} (hv : v ∈ A) :
    common U A ≤ U v := fun _ hz => hz v hv

theorem common_union (U : V → Submodule K Z) (A B : Finset V) :
    common U (A ∪ B) = common U A ⊓ common U B := by
  apply le_antisymm (le_inf (common_le U Finset.subset_union_left) (common_le U Finset.subset_union_right))
  exact fun _ hx v hv => (Finset.mem_union.mp hv).elim (hx.1 v) (hx.2 v)

theorem common_singleton (U : V → Submodule K Z) (v : V) : common U {v} = U v := by
  ext z
  change (∀ i ∈ ({v} : Finset V), z ∈ U i) ↔ z ∈ U v
  simp

theorem common_empty (U : V → Submodule K Z) : common U ∅ = ⊤ := by
  ext z
  change (∀ i ∈ (∅ : Finset V), z ∈ U i) ↔ True
  simp

def bits (n : ℕ) : Finset V := Finset.univ.filter fun v => n.testBit v.val

noncomputable def rank (U : V → Submodule K Z) (n : ℕ) := finrank K (common U (bits n))

variable [FiniteDimensional K Z] [FiniteDimensional K S]

theorem rank_mono (U : V → Submodule K Z) (a b : ℕ) (h : bits a ⊆ bits b) :
    rank U b ≤ rank U a := Submodule.finrank_mono (common_le U h)

theorem super (U : V → Submodule K Z) (n a b c : ℕ)
    (ha : bits n ⊆ bits a) (hb : bits n ⊆ bits b) (hc : bits c = bits a ∪ bits b) :
    rank U a + rank U b ≤ rank U n + rank U c := by
  have h := Submodule.finrank_mono (sup_le (common_le U ha) (common_le U hb))
  have e := Submodule.finrank_sup_add_finrank_inf_eq (common U (bits a)) (common U (bits b))
  unfold rank
  rw [hc,common_union,← e]
  exact Nat.add_le_add_right h _

theorem rank_single (U : V → Submodule K Z) (v : V) (n : ℕ) (h : bits n = {v}) :
    rank U n = finrank K (U v) := by
  unfold rank
  rw [h,common_singleton]

theorem rank_zero (U : V → Submodule K Z) : rank U 0 = finrank K Z := by
  have h : bits 0 = ∅ := by decide
  unfold rank
  rw [h,common_empty,finrank_top]

variable (U : V → Submodule K Z) (A : (v : V) → U v →ₗ[K] S)

/-- Restrict the secret coefficient of a message row to noise directions common to T. -/
def coeff (T : Finset V) (v : V) (h : v ∈ T) : common U T →ₗ[K] S :=
  (A v).comp (Submodule.inclusion (common_at U h))

def delta (u v : V) : common U {u,v} →ₗ[K] S :=
  coeff U A {u,v} u (by simp) - coeff U A {u,v} v (by simp)

def Private (u v : V) : Prop := ∀ z (hu : z ∈ U u) (hv : z ∈ U v), A u ⟨z,hu⟩ = A v ⟨z,hv⟩

theorem recovery_rank (u v : V) (m : ℕ) (h : bits m = {u,v})
    (sur : Function.Surjective (delta U A u v)) : finrank K S ≤ rank U m := by
  unfold rank
  rw [h]
  exact LinearMap.finrank_le_finrank_of_surjective (f := delta U A u v) sur

theorem path_rank (i j k l : V) (m n : ℕ) (hm : bits m = {i,l}) (hn : bits n = {i,j,k,l})
    (sur : Function.Surjective (delta U A i l))
    (hij : Private U A i j) (hkj : Private U A k j) (hkl : Private U A k l) :
    finrank K S + rank U n ≤ rank U m := by
  let P := common U {i,j,k,l}
  let E := common U {i,l}
  let D := delta U A i l
  let f : P →ₗ[K] E := Submodule.inclusion (common_le U (by simp : ({i,l} : Finset V) ⊆ {i,j,k,l}))
  have hf (z : P) : D (f z) = 0 := by
    change A i ⟨z.val,_⟩ - A l ⟨z.val,_⟩ = 0
    apply sub_eq_zero.mpr
    have hj : z.val ∈ U j := common_at U (by simp : j ∈ ({i,j,k,l} : Finset V)) z.property
    have hk : z.val ∈ U k := common_at U (by simp : k ∈ ({i,j,k,l} : Finset V)) z.property
    exact (hij _ _ hj).trans ((hkj _ hk hj).symm.trans (hkl _ hk _))
  let g : P →ₗ[K] LinearMap.ker D := f.codRestrict _ hf
  have inj : Function.Injective g := fun x y h => Subtype.ext (congrArg (fun z : LinearMap.ker D => (z.val : Z)) h)
  have hdim := LinearMap.finrank_le_finrank_of_injective (f:=g) inj
  have he := D.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top] at he
  unfold rank
  rw [hm,hn]
  exact (Nat.add_le_add_left hdim _).trans he.le

end LinearDisclosure
