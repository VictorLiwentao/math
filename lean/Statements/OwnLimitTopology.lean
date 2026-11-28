module

public import Mathlib.Data.Set.Countable
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.SetTheory.Ordinal.Basic
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Order
public import Mathlib.Order.Filter.Cofinite

@[expose] public section

section

namespace OwnLimit
open Set

abbrev Point := Set ℕ

/-- The basic Cantor cylinder specified by agreement below k. -/
def Near (a b : Point) (k : ℕ) := ∀ j < k, j ∈ a ↔ j ∈ b

theorem near_refl (a : Point) (k : ℕ) : Near a a k := fun _ _ => Iff.rfl

theorem near_mono {a b : Point} {k l : ℕ} (h : Near a b l) (kl : k ≤ l) : Near a b k :=
  fun i hi => h i (hi.trans_le kl)

theorem near_trans {a b c : Point} {k : ℕ} (ab : Near a b k) (bc : Near b c k) :
    Near a c k := fun i hi => (ab i hi).trans (bc i hi)

theorem different_prefix {a b : Point} (ne : a ≠ b) : ∃ k, ¬Near a b k := by
  by_contra! h
  exact ne (Set.ext (fun j => h (j+1) j (Nat.lt_succ_self _)))

def indices (s : ℕ → Point) (a : Point) (x : Point) (k : ℕ) : Set ℕ :=
  {i | i ∈ a ∧ Near (s i) x k}

def cluster (s : ℕ → Point) (a : Point) : Set Point :=
  {x | ∀ k, (indices s a x k).Infinite}

def Converges (s : ℕ → Point) (B x : Point) : Prop :=
  B.Infinite ∧ ∀ k, {i ∈ B | ¬Near (s i) x k}.Finite

theorem cluster_mono (s : ℕ → Point) {a b : Point} (ab : a ⊆ b) :
    cluster s a ⊆ cluster s b := fun _ hx k => (hx k).mono (fun _ h => ⟨ab h.1,h.2⟩)

theorem cluster_union (s : ℕ → Point) (a b : Point) :
    cluster s (a ∪ b) = cluster s a ∪ cluster s b := by
  classical
  apply le_antisymm _ (Set.union_subset (cluster_mono _ subset_union_left) (cluster_mono _ subset_union_right))
  intro x hx
  by_contra ne
  have ha : ¬ ∀ k, (indices s a x k).Infinite := fun h => ne (Or.inl h)
  have hb : ¬ ∀ k, (indices s b x k).Infinite := fun h => ne (Or.inr h)
  push Not at ha hb
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  apply hx (max i j)
  apply (hi.union hj).subset
  intro t ht
  rcases ht.1 with h | h
  · exact Or.inl ⟨h,near_mono ht.2 (le_max_left ..)⟩
  · exact Or.inr ⟨h,near_mono ht.2 (le_max_right ..)⟩

theorem cluster_finite_indices (s : ℕ → Point) {a : Point} (h : a.Finite) : cluster s a = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ hx => hx 0 (h.subset fun _ hi => hi.1)

theorem common_cluster (s : ℕ → Point) {a B y : Point} (inf : (a ∩ B).Infinite)
    (h : Converges s B y) : y ∈ cluster s a := by
  intro k
  exact (inf.sdiff (h.2 k)).mono fun i hi =>
    ⟨hi.1.1,by_contra fun ne => hi.2 ⟨hi.1.2,ne⟩⟩

theorem other_limit {s : ℕ → Point} {B y z : Point} (h : Converges s B y)
    (ne : z ≠ y) : z ∉ cluster s B := by
  obtain ⟨k,hk⟩ := different_prefix ne
  intro hz
  apply hz k
  apply (h.2 k).subset
  rintro i ⟨hi,near⟩
  exact ⟨hi,fun hiy => hk (near_trans (fun j hj => (near j hj).symm) hiy)⟩

theorem cluster_of_converges {s : ℕ → Point} {B y : Point} (h : Converges s B y) :
    cluster s B = {y} := by
  ext z
  constructor
  · intro hz
    by_contra ne
    exact other_limit h ne hz
  · rintro rfl
    exact common_cluster s (by simpa using h.1) h

end OwnLimit

end

section

namespace OwnLimit
open Set

def DenseSequence (s : ℕ → Point) : Prop := ∀ y k, ∃ i, Near (s i) y k

theorem cylinder_infinite (y : Point) (k : ℕ) : {z : Point | Near z y k}.Infinite := by
  let f (n : ℕ) : Point := insert (k+n) (y ∩ Iio k)
  apply (Set.infinite_range_of_injective (f := f) ?_).mono
  · rintro _ ⟨n,rfl⟩ j hj
    change j ∈ insert (k+n) (y ∩ Iio k) ↔ _
    simp [show j ≠ k+n by omega,hj]
  · intro n m eq
    have mem : k+n ∈ f m := eq ▸ Set.mem_insert _ _
    rcases mem with e | h
    · omega
    · have : k+n < k := h.2
      omega

theorem abundant {s : ℕ → Point} (dense : DenseSequence s) (y : Point) (k : ℕ) :
    {i | Near (s i) y k}.Infinite := by
  classical
  intro fin
  let F := fin.toFinset
  obtain ⟨z,zy,out⟩ := (cylinder_infinite y k).exists_notMem_finite (fin.image s)
  have diff (i : F) : ¬ s i.val = z := fun e => out ⟨i,fin.mem_toFinset.mp i.property,e⟩
  choose width hw using fun i : F => different_prefix (diff i)
  let b := max k (Finset.univ.sup width)
  obtain ⟨t,ht⟩ := dense z b
  have good : Near (s t) y k := near_trans (near_mono ht (le_max_left ..)) zy
  let i : F := ⟨t,fin.mem_toFinset.mpr good⟩
  exact hw i (near_mono ht ((Finset.le_sup (Finset.mem_univ i)).trans (le_max_right ..)))

theorem avoid_one {s : ℕ → Point} (dense : DenseSequence s) {a : Point}
    (small : (cluster s a).Finite) (y : Point) (k : ℕ) :
    ∃ i ≥ k, Near (s i) y k ∧ i ∉ a := by
  classical
  obtain ⟨z,hz,hout⟩ := (cylinder_infinite y k).exists_notMem_finite small
  change ¬∀ l, (indices s a z l).Infinite at hout
  push Not at hout
  obtain ⟨l,finite⟩ := hout
  have inf := abundant dense z (max k l)
  obtain ⟨i,hi,avoid⟩ := inf.exists_notMem_finite (finite.union (Set.finite_Iio k))
  refine ⟨i,le_of_not_gt (fun h => avoid (Or.inr h)),near_trans (near_mono hi (le_max_left ..)) hz,?_⟩
  exact fun h => avoid (.inl ⟨h,near_mono hi (le_max_right ..)⟩)

/-- A convergent private subsequence can avoid every member of any countable
family of index sets whose ordinary cluster sets are finite. -/
theorem avoid_family {s : ℕ → Point} (dense : DenseSequence s) (D : Set Point) (ct : D.Countable)
    (small : ∀ a ∈ D, (cluster s a).Finite) (y : Point) :
    ∃ W : Point, Converges s W y ∧ ∀ a ∈ D, (W ∩ a).Finite := by
  classical
  have enum : ∃ f : ℕ → Point, D ⊆ range f ∧ ∀ i, (cluster s (f i)).Finite := by
    rcases D.eq_empty_or_nonempty with rfl | ne
    · exact ⟨fun _ => ∅,empty_subset _,fun _ => by rw [cluster_finite_indices _ finite_empty]; exact finite_empty⟩
    · obtain ⟨f,rfl⟩ := ct.exists_eq_range ne
      exact ⟨f,Subset.rfl,fun i => small _ (mem_range_self i)⟩
  obtain ⟨f,cover,ok⟩ := enum
  let b : ℕ → Point := Nat.rec ∅ (fun n t => f n ∪ t)
  have good (n) : (cluster s (b n)).Finite := by
    induction n with
    | zero => rw [show b 0 = ∅ from rfl,cluster_finite_indices _ finite_empty]; exact finite_empty
    | succ n ih => rw [show b (n+1) = _ from rfl,cluster_union]; exact (ok n).union ih
  have incl {i n} (lt : i < n) : f i ⊆ b n := by
    induction n with
    | zero => omega
    | succ n ih =>
      change _ ⊆ f n ∪ b n
      rcases (Nat.lt_succ_iff.mp lt).eq_or_lt with rfl | h
      · exact subset_union_left
      · exact (ih h).trans subset_union_right
  choose idx late near avoids using fun n => avoid_one dense (good n) y n
  refine ⟨range idx,⟨?_,?_⟩,?_⟩
  · exact Set.infinite_of_forall_exists_gt fun n => ⟨idx (n+1),mem_range_self _,by have := late (n+1); omega⟩
  · intro k
    apply ((Set.finite_Iio k).image idx).subset
    rintro _ ⟨⟨i,rfl⟩,bad⟩
    exact ⟨i,lt_of_not_ge (fun h => bad (near_mono (near i) h)),rfl⟩
  · intro a ha
    obtain ⟨j,rfl⟩ := cover ha
    apply ((Set.finite_Iic j).image idx).subset
    rintro _ ⟨⟨i,rfl⟩,mem⟩
    exact ⟨i,le_of_not_gt (fun h => avoids i (incl h mem)),rfl⟩

end OwnLimit

end

section

namespace OwnLimit
open Set

variable {X : Type*}

/-- Finitely or countably branching reachability, including the starting point. -/
def stepSet (succ : X → Set X) (x : X) : ℕ → Set X :=
  Nat.rec {x} (fun _ t => ⋃ y ∈ t, succ y)

def reach (succ : X → Set X) (x : X) : Set X := ⋃ n, stepSet succ x n

theorem reach_self (succ : X → Set X) (x : X) : x ∈ reach succ x :=
  mem_iUnion.mpr ⟨0,mem_singleton x⟩

theorem reach_step {succ : X → Set X} {a x y : X} (hx : x ∈ reach succ a) (hy : y ∈ succ x) :
    y ∈ reach succ a := by
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨n+1,mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨hn,hy⟩⟩⟩

theorem reach_countable {succ : X → Set X} (hs : ∀ x, (succ x).Countable) (a : X) :
    (reach succ a).Countable := by
  apply countable_iUnion
  intro n
  induction n with
  | zero => exact countable_singleton a
  | succ n ih => exact ih.biUnion (fun y _ => hs y)

noncomputable def serial (x : X) : Ordinal := Ordinal.typein WellOrderingRel x

theorem serial_injective : Function.Injective (serial (X := X)) :=
  Ordinal.typein_injective WellOrderingRel

noncomputable def birth (succ : X → Set X) (x : X) : Ordinal :=
  sInf (serial '' {a | x ∈ reach succ a})

theorem birth_witness (succ : X → Set X) (x : X) :
    ∃ a, x ∈ reach succ a ∧ serial a = birth succ x :=
  csInf_mem (s := serial '' {a | x ∈ reach succ a}) ⟨serial x,x,reach_self succ x,rfl⟩

theorem birth_step (succ : X → Set X) {x y : X} (h : y ∈ succ x) :
    birth succ y ≤ birth succ x := by
  obtain ⟨a,ha,ea⟩ := birth_witness succ x
  rw [← ea]
  exact csInf_le (OrderBot.bddBelow _) ⟨a,reach_step ha h,rfl⟩

theorem layer_countable {succ : X → Set X} (hs : ∀ x, (succ x).Countable) (x : X) :
    {y | birth succ y = birth succ x}.Countable := by
  obtain ⟨a,_,ea⟩ := birth_witness succ x
  apply (reach_countable hs a).mono
  intro z eq
  obtain ⟨b,hb,eb⟩ := birth_witness succ z
  rwa [← serial_injective (eb.trans (eq.trans ea.symm))]

end OwnLimit

end

section

namespace OwnLimit
open Set

def IsIndexIdeal (I : Set Point) : Prop :=
  (∀ a : Point, a.Finite → a ∈ I) ∧ (∀ a ∈ I, ∀ b ⊆ a, b ∈ I) ∧
  (∀ a ∈ I, ∀ b ∈ I, a ∪ b ∈ I) ∧ univ ∉ I

/-- Here x is simultaneously an index set and a point of Cantor space. -/
def limits (s : ℕ → Point) (I : Set Point) : Set Point :=
  {x | ∃ B : Point, B ∉ I ∧ Converges s B x}

theorem fixed_ideal {s : ℕ → Point} (dense : DenseSequence s) :
    ∃ I : Set Point, IsIndexIdeal I ∧ I = limits s I := by
  classical
  let J (x : Point) := (cluster s x).Finite
  let next (x : Point) : Set Point := if J x then cluster s x else ∅
  have small (x : Point) : (next x).Countable := by
    by_cases h : J x
    · simpa [next,h] using h.countable
    · simp [next,h]
  let β := birth next
  let layer (x : Point) := {a : Point | β a = β x ∧ J a}
  have ct (x : Point) : (layer x).Countable :=
    (layer_countable small x).mono (fun _ h => h.1)
  choose W conv avoid using fun x => avoid_family dense (layer x) (ct x) (fun _ h => h.2) x
  let r (z x : Point) := β z < β x
  have wf : WellFounded r := InvImage.wf β wellFounded_lt
  let criteria (x : Point) (prior : ∀ z, r z x → Prop) := J x ∧
    ∀ z (h : r z x), prior z h → (x ∩ W z).Finite
  let T := wf.fix criteria
  have law (x) : T x ↔ J x ∧ ∀ z, β z < β x → T z → (x ∩ W z).Finite := by
    rw [show T x = criteria x (fun z _ => T z) from wf.fix_eq criteria x]
  let I : Set Point := {a | J a ∧ ∀ z, T z → (a ∩ W z).Finite}
  have eq (x) : T x ↔ x ∈ I := by
    constructor
    · intro hx
      obtain ⟨jx,prior⟩ := (law x).mp hx
      refine ⟨jx,fun z hz => ?_⟩
      rcases lt_trichotomy (β z) (β x) with lt | same | gt
      · exact prior z lt hz
      · simpa [inter_comm] using avoid z x ⟨same.symm,jx⟩
      · by_contra large
        have acc := common_cluster s large (conv z)
        have rel : z ∈ next x := by simpa [next,jx] using acc
        exact gt.not_ge (birth_step next rel)
    · rintro ⟨jx,pass⟩
      exact (law x).mpr ⟨jx,fun z _ hz => pass z hz⟩
  have finite_mem (a : Point) (ha : a.Finite) : a ∈ I :=
    ⟨by simp [J,cluster_finite_indices s ha],fun _ _ => ha.inter_of_left _⟩
  refine ⟨I,⟨finite_mem,?_,?_,?_⟩,?_⟩
  · intro a ha b ba
    exact ⟨ha.1.subset (cluster_mono s ba),fun z hz => (ha.2 z hz).subset (inter_subset_inter_left _ ba)⟩
  · intro a ha b hb
    exact ⟨by simpa [J,cluster_union] using ha.1.union hb.1,
      fun z hz => by simpa [union_inter_distrib_right] using (ha.2 z hz).union (hb.2 z hz)⟩
  · intro h
    have hz := (eq ∅).mpr (finite_mem ∅ finite_empty)
    exact (conv ∅).1 (by simpa using h.2 ∅ hz)
  · ext x
    constructor
    · intro hx
      refine ⟨W x,fun h => (conv x).1 ?_,conv x⟩
      simpa using h.2 x ((eq x).mpr hx)
    · rintro ⟨B,pos,hB⟩
      by_contra hx
      apply pos
      refine ⟨by simp [J,cluster_of_converges hB],fun z hz => ?_⟩
      by_contra inf
      have acc := common_cluster s inf (conv z)
      rw [cluster_of_converges hB] at acc
      exact hx (acc ▸ (eq z).mp hz)

end OwnLimit

end

section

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

end
