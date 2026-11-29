module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Data.Nat.BinaryRec
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section

section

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

end

section

namespace LinearDisclosure
open Module
variable {K S Z : Type*} [Field K] [AddCommGroup S] [Module K S]
  [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z] [FiniteDimensional K S]

/-- The rational dual certificate for the noise subspace intersection inequalities.
Each line applies one dimension inequality to the explicit access structure. -/
theorem intersection_bound (U : V → Submodule K Z) (A : (v : V) → U v →ₗ[K] S)
    (N : ℕ) (size : ∀ v, finrank K (U v) = N)
    (recovers : ∀ u v, (u,v) ∈ qualified → Function.Surjective (delta U A u v))
    (secure : ∀ u v, (u,v) ∈ unqualified → Private U A u v) :
    9 * finrank K S ≤ 5 * finrank K Z := by
  have c0 := ((rank_single U 0 1 (by decide)).trans (size 0)).symm.le
  have c1 := ((rank_single U 2 4 (by decide)).trans (size 2)).le
  have c2 := ((rank_single U 4 16 (by decide)).trans (size 4)).le
  have c3 := ((rank_single U 5 32 (by decide)).trans (size 5)).le
  have c4 := ((rank_single U 6 64 (by decide)).trans (size 6)).symm.le
  have c5 := ((rank_single U 7 128 (by decide)).trans (size 7)).symm.le
  have c6 := super U 0 1 2 3 (by decide) (by decide) (by decide)
  have c7 := super U 0 1 64 65 (by decide) (by decide) (by decide)
  have c8 := super U 0 4 128 132 (by decide) (by decide) (by decide)
  have c9 := super U 1 3 65 67 (by decide) (by decide) (by decide)
  have c10 := super U 2 3 34 35 (by decide) (by decide) (by decide)
  have c11 := super U 3 35 67 99 (by decide) (by decide) (by decide)
  have c12 := super U 4 5 68 69 (by decide) (by decide) (by decide)
  have c13 := super U 4 6 68 70 (by decide) (by decide) (by decide)
  have c14 := super U 4 68 132 196 (by decide) (by decide) (by decide)
  have c15 := super U 5 37 69 101 (by decide) (by decide) (by decide)
  have c16 := super U 6 22 38 54 (by decide) (by decide) (by decide)
  have c17 := super U 16 17 20 21 (by decide) (by decide) (by decide)
  have c18 := super U 16 18 20 22 (by decide) (by decide) (by decide)
  have c19 := super U 20 21 22 23 (by decide) (by decide) (by decide)
  have c20 := super U 22 23 54 55 (by decide) (by decide) (by decide)
  have c21 := super U 32 34 36 38 (by decide) (by decide) (by decide)
  have c22 := super U 37 53 101 117 (by decide) (by decide) (by decide)
  have c23 := super U 53 55 117 119 (by decide) (by decide) (by decide)
  have c24 := super U 68 70 196 198 (by decide) (by decide) (by decide)
  have c25 := super U 99 107 115 123 (by decide) (by decide) (by decide)
  have c26 := rank_mono U 107 111 (by decide)
  have c27 := rank_mono U 111 127 (by decide)
  have c28 := super U 115 119 123 127 (by decide) (by decide) (by decide)
  have c29 := recovery_rank U A 0 4 17 (by decide) (recovers _ _ (by decide))
  have c30 := recovery_rank U A 1 4 18 (by decide) (recovers _ _ (by decide))
  have c31 := path_rank U A 1 6 0 5 34 99 (by decide) (by decide) (recovers _ _ (by decide)) (secure _ _ (by decide)) (secure _ _ (by decide)) (secure _ _ (by decide))
  have c32 := recovery_rank U A 2 4 20 (by decide) (recovers _ _ (by decide))
  have c33 := recovery_rank U A 2 5 36 (by decide) (recovers _ _ (by decide))
  have c34 := recovery_rank U A 2 6 68 (by decide) (recovers _ _ (by decide))
  have c35 := path_rank U A 2 7 1 6 68 198 (by decide) (by decide) (recovers _ _ (by decide)) (secure _ _ (by decide)) (secure _ _ (by decide)) (secure _ _ (by decide))
  have bound := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 c0) (Nat.mul_le_mul_left 2 c1)) (Nat.add_le_add (Nat.mul_le_mul_left 2 c2) c3)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 c4) c5) (Nat.add_le_add (Nat.mul_le_mul_left 2 c6) (Nat.mul_le_mul_left 2 c7)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add c8 (Nat.mul_le_mul_left 2 c9)) (Nat.add_le_add (Nat.mul_le_mul_left 2 c10) (Nat.mul_le_mul_left 2 c11))) (Nat.add_le_add (Nat.add_le_add c12 c13) (Nat.add_le_add c14 c15)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add c16 c17) (Nat.add_le_add c18 c19)) (Nat.add_le_add (Nat.add_le_add c20 c21) (Nat.add_le_add c22 c23))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add c24 c25) (Nat.add_le_add c26 c27)) (Nat.add_le_add (Nat.add_le_add c28 c29) (Nat.add_le_add c30 (Nat.mul_le_mul_left 3 c31)))))) (Nat.add_le_add (Nat.add_le_add c32 c33) (Nat.add_le_add c34 c35)))
  rw [rank_zero] at bound
  clear c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 c30 c31 c32 c33 c34 c35
  omega

end LinearDisclosure

end

section

namespace LinearDisclosure
open Module Submodule
variable {K S Z : Type*} [Field K] [AddCommGroup S] [Module K S]
  [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z] [FiniteDimensional K S]

/-- The rows of the message matrix are linear forms on the independent secret and
noise coordinates. Recovery means all pure secret rows lie in the joint row
span. Perfect privacy means that the only pure secret row in that span is zero. -/
theorem figure_six_noise_bound (M : V → Submodule K (S × Z)) (N : ℕ)
    (size : ∀ v, finrank K (M v) = N)
    (recovery : ∀ u v, (u,v) ∈ qualified → ∀ s : S, (s, (0 : Z)) ∈ M u ⊔ M v)
    (privacy : ∀ u v, (u,v) ∈ unqualified → ∀ s : S, (s, (0 : Z)) ∈ M u ⊔ M v → s = 0) :
    9 * finrank K S ≤ 5 * finrank K Z := by
  let P (v : V) : M v →ₗ[K] Z := (LinearMap.snd K S Z).comp (M v).subtype
  let U (v : V) := (P v).range
  have local_private (v : V) (s : S) (h : (s, (0 : Z)) ∈ M v) : s = 0 := by
    have around : ∀ v : V, ∃ w : V, (v,w) ∈ unqualified ∨ (w,v) ∈ unqualified := by decide
    obtain ⟨w, hw | hw⟩ := around v
    · exact privacy v w hw s ((le_sup_left : M v ≤ M v ⊔ M w) h)
    · exact privacy w v hw s ((le_sup_right : M v ≤ M w ⊔ M v) h)
  have pinj (v : V) : Function.Injective (P v) := by
    apply (LinearMap.ker_eq_bot).mp
    apply eq_bot_iff.mpr
    intro x hx
    have hx0 : x.val.2 = 0 := hx
    have hm : (x.val.1, (0 : Z)) ∈ M v := hx0 ▸ x.property
    change x = 0
    exact Subtype.ext (Prod.ext (local_private v _ hm) hx0)
  let E (v : V) : M v ≃ₗ[K] U v := LinearEquiv.ofBijective (P v).rangeRestrict
    ⟨fun x y h => pinj _ (congrArg Subtype.val h), (P v).surjective_rangeRestrict⟩
  let A (v : V) : U v →ₗ[K] S := (LinearMap.fst K S Z).comp ((M v).subtype.comp (E v).symm.toLinearMap)
  have graph (v : V) (z : U v) : (A v z, z.val) ∈ M v := by
    have hz := congrArg Subtype.val ((E v).apply_symm_apply z)
    change ((E v).symm z).val.2 = z.val at hz
    exact hz ▸ ((E v).symm z).property
  have coeff_unique (v : V) (s : S) (z : U v) (h : (s,z.val) ∈ M v) : A v z = s := by
    have hsub := (M v).sub_mem (graph v z) h
    apply sub_eq_zero.mp
    apply local_private v
    simpa using hsub
  apply intersection_bound U A N (fun v => (E v).symm.finrank_eq.trans (size v))
  · intro u v huv s
    obtain ⟨⟨a,b⟩,ha,⟨c,d⟩,hc,sum⟩ := Submodule.mem_sup.mp (recovery u v huv s)
    have hab : a+c = s := congrArg Prod.fst sum
    have hbd : b+d = 0 := congrArg Prod.snd sum
    have hd : d = -b := eq_neg_of_add_eq_zero_left (add_comm b d ▸ hbd)
    have hb : b ∈ U u := ⟨⟨_,ha⟩,rfl⟩
    have hn : -(c,d) ∈ M v := (M v).neg_mem hc
    have hn' : (-c,b) ∈ M v := by simpa [hd] using hn
    have hb' : b ∈ U v := ⟨⟨_,hn'⟩,rfl⟩
    have both : b ∈ common U {u,v} := by simp [common,hb,hb']
    refine ⟨⟨b,both⟩,?_⟩
    change A u ⟨b,_⟩ - A v ⟨b,_⟩ = s
    rw [coeff_unique u a _ ha,coeff_unique v (-c) _ hn',sub_neg_eq_add,hab]
  · intro u v huv z hu hv
    have both := (M u ⊔ M v).sub_mem
      ((le_sup_left : M u ≤ M u ⊔ M v) (graph u ⟨z,hu⟩))
      ((le_sup_right : M v ≤ M u ⊔ M v) (graph v ⟨z,hv⟩))
    apply sub_eq_zero.mp
    apply privacy u v huv
    simpa using both

end LinearDisclosure

end

section

namespace LinearDisclosure
open Module
/-- All finite block-length linear rates over the field, with zero included. -/
def rates (K : Type*) [Field K] : Set ℝ :=
  {r | r=0 ∨ ∃ s z N : ℕ, 0<z ∧ r=(s : ℝ)/z ∧
    ∃ M : V → Submodule K ((Fin s → K) × (Fin z → K)),
    (∀ v,finrank K (M v) = N) ∧
    (∀ u v,(u,v) ∈ qualified → ∀ a : Fin s → K,(a,(0 : Fin z → K)) ∈ M u ⊔ M v) ∧
    (∀ u v,(u,v) ∈ unqualified → ∀ a : Fin s → K,(a,(0 : Fin z → K)) ∈ M u ⊔ M v → a=0)}

theorem linear_noise_capacity (K : Type*) [Field K] : sSup (rates K) ≤ 5/9 ∧ (5/9 : ℝ) < 4/7 := by
  refine ⟨csSup_le ⟨0,Or.inl rfl⟩ ?_,by norm_num⟩
  rintro r (rfl | ⟨s,z,N,pos,rfl,M,hM,rec,priv⟩)
  · norm_num
  · have bound := figure_six_noise_bound M N hM rec priv
    simp only [Module.finrank_fin_fun] at bound
    have h : 9*(s:ℝ) ≤ 5*(z:ℝ) := by exact_mod_cast bound
    have zp : 0 < (z:ℝ) := by exact_mod_cast pos
    exact (div_le_iff₀ zp).mpr (by linarith)

end LinearDisclosure

end

section

namespace LinearDisclosure.FigureSix
open LinearDisclosure
abbrev Edge := V × V

def edges : List Edge := [(0,4),(1,4),(1,5),(2,4),(2,5),(2,6),(3,6),(3,7)]

def selectList (es : List Edge) : ℕ → Finset Edge :=
  es.foldr (fun e tail n => if n.testBit 0 then insert e (tail (n/2)) else tail (n/2)) (fun _ => ∅)

/-- One bit selects each of the eight qualified edges in the displayed order. -/
def selected (m : Fin 256) : Finset Edge := selectList edges m.val

def encode (C : Finset Edge) (es : List Edge) : ℕ :=
  es.foldr (fun e n => Nat.bit (decide (e ∈ C)) n) 0

theorem encode_lt (C : Finset Edge) (es : List Edge) : encode C es < 2^es.length := by
  induction es with
  | nil => exact Nat.zero_lt_one
  | cons e es ih => simpa only [encode,List.foldr_cons,List.length_cons,Nat.bit_lt_two_pow_succ_iff] using ih

theorem encode_spec (C : Finset Edge) (es : List Edge) :
    selectList es (encode C es) = es.toFinset ∩ C := by
  induction es with
  | nil => simp [selectList,encode]
  | cons e es ih =>
    change (if (Nat.bit (decide (e ∈ C)) (encode C es)).testBit 0 then
      insert e (selectList es (Nat.bit (decide (e ∈ C)) (encode C es) / 2)) else
      selectList es (Nat.bit (decide (e ∈ C)) (encode C es) / 2)) = _
    rw [Nat.testBit_bit_zero,Nat.bit_div_two,ih]
    ext z
    by_cases eC : e ∈ C <;> simp [eC] <;> grind

def touched (C : Finset Edge) := C.image Prod.fst ∪ C.image Prod.snd

def Adj (C : Finset Edge) (x y : V) := (x,y) ∈ C ∨ (y,x) ∈ C

instance (C : Finset Edge) (x y : V) : Decidable (Adj C x y) := by unfold Adj; infer_instance

def Reach (R : V → V → Prop) := Relation.ReflTransGen R

/-- Endpoint adjacency, connectedness of the selected edges and an unqualified
path inside the set of vertices those edges touch. Loops in a walk can be erased. -/
def Cover (C : Finset Edge) (u v : V) :=
  (u,v) ∈ C ∧
  (∀ x ∈ touched C, ∀ y ∈ touched C, Reach (Adj C) x y) ∧
  Reach (fun x y => x ∈ touched C ∧ y ∈ touched C ∧ Adj unqualified x y) u v

theorem along {R : V → V → Prop} {x y : V} (c : V → ℕ)
    (step : ∀ x y, R x y → c x = c y) (p : Reach R x y) : c x = c y := by
  induction p with
  | refl => rfl
  | tail _ e ih => exact ih.trans (step _ _ e)

def readColor (bits : ℕ) (v : V) := (bits / (8 ^ v.val)) % 8

/-- Connected components of either the selected graph or the restricted
unqualified graph, packed as one three-bit color per vertex. Each certificate
is checked against every edge of the relevant graph. -/
def componentCode (m : Fin 256) : ℕ := (#[
  16434824, 16434824, 16434824, 16434824, 16434824, 16287368, 16434824, 16270984,
  16434824, 16434824, 16434824, 16434824, 16295560, 16295562, 16434824, 16270984,
  16434824, 16320136, 16324232, 16324233, 16434824, 16320144, 16434824, 16270984,
  16434824, 16270984, 16434824, 16270984, 16434824, 16270984, 16434824, 16270984,
  16434824, 15369864, 15373960, 15373961, 15255176, 15238792, 15242888, 15242889,
  16434824, 14861960, 15124104, 15124105, 15246984, 15246986, 15124104, 14993033,
  16434824, 15271560, 15275656, 15275657, 15124104, 15271568, 15124104, 14993033,
  16434824, 14698120, 15124104, 14993033, 15124104, 14993033, 15124104, 14993033,
  16434824, 15632008, 15636104, 15636105, 15517320, 15500936, 15505032, 15505033,
  15640200, 15640202, 15640208, 15640210, 15509128, 15509130, 15541904, 15541906,
  15550088, 15533704, 15537800, 15537801, 15550096, 15533712, 15541904, 15541906,
  15541896, 15541898, 15541904, 15541906, 15541904, 15541906, 15541904, 15541906,
  16434824, 15632072, 15636168, 15636169, 15517384, 15501000, 15505096, 15505097,
  16430728, 14857864, 15120008, 15120009, 15513288, 15513291, 15120008, 14988937,
  16434824, 15566536, 15570632, 15570633, 15124104, 15566552, 15120008, 14988937,
  16430728, 14694024, 15120008, 14988937, 15120008, 14988937, 15120008, 14988937,
  16434824, 8029832, 8033928, 8033929, 7915144, 7898760, 7902856, 7902857,
  8038024, 8038026, 8038032, 8038034, 7906952, 7906954, 7939728, 7939730,
  7947912, 7931528, 7935624, 7935625, 7947920, 7931536, 7939728, 7939730,
  7939720, 7939722, 7939728, 7939730, 7939728, 7939730, 7939728, 7939730,
  6997640, 6981256, 6985352, 6985353, 6866568, 6850184, 6854280, 6854281,
  6989448, 6989450, 6989456, 6989458, 6858376, 6858378, 6891152, 6891154,
  6899336, 6882952, 6887048, 6887049, 6899344, 6882960, 6891152, 6891154,
  6891144, 6891146, 6891152, 6891154, 6891152, 6891154, 6891152, 6891154,
  16434824, 7243400, 7247496, 7247497, 7128712, 7112328, 7116424, 7116425,
  7251592, 7251594, 7251600, 7251602, 7120520, 7120522, 7153296, 7153298,
  7161480, 7145096, 7149192, 7149193, 7161488, 7145104, 7153296, 7153298,
  7153288, 7153290, 7153296, 7153298, 7153296, 7153298, 7153296, 7153298,
  5949064, 7243464, 7247560, 7247561, 7128776, 7112392, 7116488, 7116489,
  5944968, 4372104, 4896400, 4896402, 7124680, 7124683, 4896400, 4798098,
  5949064, 7177928, 7182024, 7182025, 4900496, 7177944, 4896400, 4798098,
  5944968, 4208264, 4896400, 4798098, 4896400, 4798098, 4896400, 4798098] : Array ℕ)[m.val]!

def Cut (C : Finset Edge) (c : V → ℕ) : Prop :=
  ((∀ e ∈ C, c e.1 = c e.2) ∧ ∃ x ∈ touched C, ∃ y ∈ touched C, c x ≠ c y) ∨
  ((∀ e ∈ C, c e.1 ≠ c e.2) ∧
    ∀ e ∈ unqualified, e.1 ∈ touched C → e.2 ∈ touched C → c e.1 = c e.2)

instance (C : Finset Edge) (c : V → ℕ) : Decidable (Cut C c) := by unfold Cut; infer_instance

theorem cut_excludes {C : Finset Edge} {u v : V} {c : V → ℕ} (h : Cut C c) : ¬ Cover C u v := by
  rintro ⟨mem,conn,path⟩
  rcases h with ⟨mono,x,hx,y,hy,ne⟩ | ⟨sep,mono⟩
  · apply ne (along c ?_ (conn x hx y hy))
    rintro i j (ij|ji)
    · exact mono _ ij
    · exact (mono _ ji).symm
  · apply sep _ mem (along c ?_ path)
    rintro i j ⟨hi,hj,ij|ji⟩
    · exact mono _ ij hi hj
    · exact (mono _ ji hj hi).symm

def checked (m : Fin 256) : Prop :=
  (selected m).card ≤ 4 → Cut (selected m) (readColor (componentCode m))

instance (m : Fin 256) : Decidable (checked m) := by unfold checked; infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
theorem block00 : ∀ b : Fin 16, checked ⟨16*0+b.val,by omega⟩ := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
theorem block01 : ∀ b : Fin 16, checked ⟨16*1+b.val,by omega⟩ := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
theorem block02 : ∀ b : Fin 16, checked ⟨16*2+b.val,by omega⟩ := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
theorem block03 : ∀ b : Fin 16, checked ⟨16*3+b.val,by omega⟩ := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
theorem block04 : ∀ b : Fin 16, checked ⟨16*4+b.val,by omega⟩ := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
theorem block05 : ∀ b : Fin 16, checked ⟨16*5+b.val,by omega⟩ := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
theorem block06 : ∀ b : Fin 16, checked ⟨16*6+b.val,by omega⟩ := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
theorem block07 : ∀ b : Fin 16, checked ⟨16*7+b.val,by omega⟩ := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
theorem block08 : ∀ b : Fin 16, checked ⟨16*8+b.val,by omega⟩ := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
theorem block09 : ∀ b : Fin 16, checked ⟨16*9+b.val,by omega⟩ := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
theorem block10 : ∀ b : Fin 16, checked ⟨16*10+b.val,by omega⟩ := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
theorem block11 : ∀ b : Fin 16, checked ⟨16*11+b.val,by omega⟩ := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
theorem block12 : ∀ b : Fin 16, checked ⟨16*12+b.val,by omega⟩ := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
theorem block13 : ∀ b : Fin 16, checked ⟨16*13+b.val,by omega⟩ := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
theorem block14 : ∀ b : Fin 16, checked ⟨16*14+b.val,by omega⟩ := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
theorem block15 : ∀ b : Fin 16, checked ⟨16*15+b.val,by omega⟩ := by decide

theorem all_checked (m : Fin 256) : checked m := by
  have split (a b : Fin 16) : checked ⟨16*a.val+b.val,by omega⟩ := by
    fin_cases a
    · exact block00 b
    · exact block01 b
    · exact block02 b
    · exact block03 b
    · exact block04 b
    · exact block05 b
    · exact block06 b
    · exact block07 b
    · exact block08 b
    · exact block09 b
    · exact block10 b
    · exact block11 b
    · exact block12 b
    · exact block13 b
    · exact block14 b
    · exact block15 b
  have e : (⟨16*(m.val/16)+m.val%16,by omega⟩ : Fin 256) = m := Fin.ext (by dsimp; omega)
  exact e ▸ split ⟨m.val/16,by omega⟩ ⟨m.val%16,by omega⟩

theorem cover_lower (m : Fin 256) (u v : V) (h : Cover (selected m) u v) : 5 ≤ (selected m).card := by
  by_contra! small
  exact cut_excludes (all_checked m (by omega)) h

/-- The five edges 11,21,22,32,33 connect to vertex 1 and cover the
unqualified walk 1,6,0,5. -/
theorem cover_witness : (selected 55).card = 5 ∧ Cover (selected 55) 1 5 := by
  let C := selected 55
  have edge {i j : V} (h : Adj C i j) : Reach (Adj C) i j := Relation.ReflTransGen.single h
  have fromOne (x : V) (hx : x ∈ touched C) : Reach (Adj C) 1 x := by
    fin_cases x
    · exact (edge (j:=4) (by decide)).trans (edge (by decide))
    · exact .refl
    · exact (edge (j:=5) (by decide)).trans (edge (by decide))
    · exact False.elim ((by decide : (3:V) ∉ touched C) hx)
    · exact edge (by decide)
    · exact edge (by decide)
    · exact ((edge (j:=5) (by decide)).trans (edge (j:=2) (by decide))).trans (edge (by decide))
    · exact False.elim ((by decide : (7:V) ∉ touched C) hx)
  have reverse {x y : V} (p : Reach (Adj C) x y) : Reach (Adj C) y x := by
    induction p with
    | refl => exact .refl
    | tail _ e ih => exact (edge (Or.symm e)).trans ih
  have step {i j : V} (hi : i ∈ touched C) (hj : j ∈ touched C) (h : Adj unqualified i j) :
      Reach (fun x y => x ∈ touched C ∧ y ∈ touched C ∧ Adj unqualified x y) i j :=
    Relation.ReflTransGen.single ⟨hi,hj,h⟩
  refine ⟨by decide,by decide,fun x hx y hy => (reverse (fromOne x hx)).trans (fromOne y hy),?_⟩
  exact ((step (j:=6) (by decide) (by decide) (by decide)).trans
    (step (j:=0) (by decide) (by decide) (by decide))).trans (step (by decide) (by decide) (by decide))

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
theorem cover_lower_set (C : Finset Edge) (hc : C ⊆ qualified) (u v : V) (h : Cover C u v) :
    5 ≤ C.card := by
  let m : Fin 256 := ⟨encode C edges,encode_lt C edges⟩
  have all : edges.toFinset = qualified := by decide
  have hm : selected m = C := (encode_spec C edges).trans (all ▸ Finset.inter_eq_right.mpr hc)
  exact hm ▸ cover_lower m u v (hm.symm ▸ h)

inductive Walk : ℕ → V → V → Prop
  | nil (u : V) : Walk 0 u u
  | step {n u v w} : Adj unqualified u v → Walk n v w → Walk (n+1) u w

theorem shortest (n : ℕ) (u v : V) (h : (u,v) ∈ qualified) (w : Walk n u v) : 3 ≤ n := by
  have zero : ∀ i : V, (i,i) ∉ qualified := by decide
  have one : ∀ i j : V, (i,j) ∈ qualified → ¬ Adj unqualified i j := by decide
  have two : ∀ i j k : V, (i,k) ∈ qualified → Adj unqualified i j → ¬ Adj unqualified j k := by decide
  cases w with
  | nil => exact (zero _ h).elim
  | step e w =>
    cases w with
    | nil => exact (one _ _ h e).elim
    | step f w =>
      cases w with
      | nil => exact (two _ _ _ h e f).elim
      | step => omega

theorem distance_attained : (1,5) ∈ qualified ∧ Walk 3 1 5 := by
  exact ⟨by decide,.step (v:=6) (by decide) (.step (v:=0) (by decide) (.step (by decide) (.nil _)))⟩

end LinearDisclosure.FigureSix

end

section

namespace LinearDisclosure
open Module
variable {K S Z : Type*} [Field K] [AddCommGroup S] [Module K S]
  [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z] [FiniteDimensional K S]

/-- A strict converse on the Li–Sun graph, proved directly for every linear
encoder from the linear recovery and privacy conditions on message pairs.
The universal bound is uniform in the field and all finite block lengths. -/
theorem noise_rate_counterexample (M : V → Submodule K (S × Z)) (N : ℕ)
    (size : ∀ v, finrank K (M v) = N)
    (recovery : ∀ u v, (u,v) ∈ qualified → ∀ s : S, (s, (0 : Z)) ∈ M u ⊔ M v)
    (privacy : ∀ u v, (u,v) ∈ unqualified → ∀ s : S, (s, (0 : Z)) ∈ M u ⊔ M v → s = 0)
    (hz : 0 < finrank K Z) :
    (finrank K S : ℚ) / finrank K Z ≤ 5/9 ∧ (5/9 : ℚ) ≤ 14/25 ∧ (14/25 : ℚ) < 4/7 := by
  have bound := figure_six_noise_bound M N size recovery privacy
  have br : 9 * (finrank K S : ℚ) ≤ 5 * (finrank K Z : ℚ) := by exact_mod_cast bound
  have pos : 0 < (finrank K Z : ℚ) := by exact_mod_cast hz
  exact ⟨(div_le_iff₀ pos).mpr (by linarith),by norm_num,by norm_num⟩

/-- The source graph converse has parameters d=3 and ρ=5, with explicit
extremizers and universal lower bounds for walks and connected covers. -/
theorem graph_converse_value :
    (∀ n u v, (u,v) ∈ qualified → FigureSix.Walk n u v → 3 ≤ n) ∧
    ((1,5) ∈ qualified ∧ FigureSix.Walk 3 1 5) ∧
    (∀ C, C ⊆ qualified → ∀ u v, FigureSix.Cover C u v → 5 ≤ C.card) ∧
    (∃ C, C ⊆ qualified ∧ C.card = 5 ∧ FigureSix.Cover C 1 5) ∧
    ((5-1)*(3-1)/(5*3-1) : ℚ) = 4/7 := by
  exact ⟨FigureSix.shortest,FigureSix.distance_attained,FigureSix.cover_lower_set,
    ⟨FigureSix.selected 55,by decide,FigureSix.cover_witness⟩,by norm_num⟩

end LinearDisclosure

end
