module

public import Mathlib.Basic.Countable.Defs
public import Mathlib.Data.Nat.Pairing
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Logic.Equiv.Set
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.InitialSeg
public import Mathlib.Order.RelIso.Basic
public import Mathlib.Order.SetNotation
public import Mathlib.Order.WellFounded
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.SetTheory.Cardinal.Order
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace WellOrderUnion

open Equiv

/-- A coloring by natural numbers presents a partition into at most countably many blocks. -/
def Preserves {A : Type u} (P : A → ℕ) (g : Perm A) : Prop := ∀ x, P (g x) = P x

/-- Transport the action on objects to the action on sets by taking their images. -/
def setAction {A : Type u} {X : Type v} (act : Perm A →* Perm X) : Perm A →* Perm (Set X) where
  toFun g := (act g).setCongr
  map_one' := by ext S x; simp
  map_mul' g h := by
    ext S x
    simp only [map_mul, Equiv.Perm.mul_apply, setCongr_apply]
    rw [Set.image_image]
    rfl

/-- Internal well-orderability in the external permutation model. A single countable
partition supports the given well-order on S: each permutation preserving the partition
acts on S by an automorphism of the very same well-order. -/
def WellOrderable {A : Type u} {X : Type v} (act : Perm A →* Perm X) (S : Set X) : Prop :=
  ∃ (P : A → ℕ) (r : S → S → Prop), IsWellOrder S r ∧
    ∀ (g : Perm A), Preserves P g → ∃ e : r ≃r r, ∀ x : S, (e x).val = act g x.val

end WellOrderUnion

end

@[expose] public section
namespace WellOrderUnion
open Set Cardinal

/-- In an uncountable set with countably many colors, there are as many
disjoint monochromatic triples as there are elements, even at singular cardinals. -/
theorem coloredTriples {B : Type u} [Uncountable B] (Q : B → ℕ) :
    ∃ e : B × Fin 3 ↪ B, ∀ x : B, Q (e (x,0)) = Q (e (x,1)) := by
  classical
  let F (j : ℕ) : Set B := {x | Q x = j}
  let bad : Set B := ⋃ j : {n : ℕ // (F n).Finite}, F j.val
  have cb : bad.Countable := countable_iUnion fun j => j.property.countable
  have : Countable bad := countable_coe_iff.mpr cb
  have small : #bad < #B := mk_le_aleph0.trans_lt (aleph0_lt_mk (α := B))
  obtain ⟨g⟩ := Cardinal.eq.mp (mk_compl_of_infinite bad small).symm
  let J := {n : ℕ // (F n).Infinite}
  let cells (j : J) := ↥(F j.val)
  have good (x : ↑badᶜ) : (F (Q x.val)).Infinite := by
    intro h
    exact x.property (mem_iUnion.mpr ⟨⟨Q x.val,h⟩,rfl⟩)
  let encode (x : B) : Σ j : J, cells j :=
    ⟨⟨Q (g x).val,good (g x)⟩, ⟨(g x).val,rfl⟩⟩
  have encInj : Function.Injective encode := by
    intro a b h
    apply g.injective
    exact Subtype.ext (congrArg (fun z : Σ j : J, cells j => z.2.val) h)
  let decode : (Σ j : J, cells j) ↪ B :=
    ((Function.Embedding.subtype _).sigmaMap (fun j : J => Function.Embedding.refl (cells j))).trans
      (Equiv.sigmaFiberEquiv Q).toEmbedding
  have triple (j : J) : Nonempty ((cells j × Fin 3) ↪ cells j) := by
    have : Infinite (cells j) := j.property.to_subtype
    apply (Cardinal.le_def _ _).mp
    rw [Cardinal.mk_prod]
    simpa using (Cardinal.mul_eq_left (Cardinal.aleph0_le_mk (cells j))
      ((Cardinal.natCast_le_aleph0 (n := 3)).trans (Cardinal.aleph0_le_mk (cells j)))
      (show (3 : Cardinal.{u}) ≠ 0 by norm_num)).le
  let trip (j : J) := (triple j).some
  let pack := ((⟨encode,encInj⟩ : B ↪ Σ j : J, cells j).prodMap (Function.Embedding.refl (Fin 3))).trans
    ((Equiv.sigmaProdDistrib cells (Fin 3)).toEmbedding.trans
      (((Function.Embedding.refl J).sigmaMap trip).trans decode))
  refine ⟨pack, fun x => ?_⟩
  change Q (trip (encode x).1 ((encode x).2, 0)).val =
    Q (trip (encode x).1 ((encode x).2, 1)).val
  exact (trip _ ((encode x).2, 0)).property.trans (trip _ ((encode x).2, 1)).property.symm

end WellOrderUnion

end

@[expose] public section
namespace WellOrderUnion

open Equiv Function Cardinal

/-- Encode a point by the lesser member of its orbit under an involution and a bit. -/
private def orbitCode {B} [LinearOrder B] (v : Perm B) (x : B) : B × Bool :=
  if x ≤ v x then (x, false) else (v x, true)

private theorem orbitCode_inj {B} [LinearOrder B] (v : Perm B) :
    Injective (orbitCode v) := by
  intro x y eq
  by_cases hx : x ≤ v x <;> by_cases hy : y ≤ v y <;>
    simp [orbitCode, hx, hy] at eq
  · exact eq
  · exact eq

private theorem orbitCode_flip {B} [LinearOrder B] (v : Perm B) (hv : Involutive v) (x : B) :
    (orbitCode v (v x)).1 = (orbitCode v x).1 := by
  by_cases h : x = v x
  · rw [← h]
  by_cases h' : x ≤ v x
  · have k := (lt_of_le_of_ne h' h).not_ge
    simp [orbitCode, hv x, h', k]
  · have k := le_of_not_ge h'
    simp [orbitCode, hv x, h', k]

/-- Two invariant parts of an infinite set, both large enough to contain a copy of the whole. -/
private theorem split_orbits {B : Type u} [Infinite B] [LinearOrder B]
    (v : Perm B) (hv : Involutive v) :
    ∃ D : B → Prop, (∀ x, D (v x) ↔ D x) ∧
      Nonempty (B ↪ {x // D x}) ∧ Nonempty (B ↪ {x // ¬D x}) := by
  classical
  let b := fun x : B => (orbitCode v x).1
  let R := Set.range b
  let enc : B ↪ R × Bool := ⟨fun x => (⟨b x,x,rfl⟩,(orbitCode v x).2),by
    intro x y h
    exact orbitCode_inj v (Prod.ext (congrArg (fun z : R × Bool => z.1.val) h)
      (congrArg (fun z : R × Bool => z.2) h))⟩
  have : Infinite R := by
    by_contra! h
    let : Finite R := h
    have : Finite B := Finite.of_injective enc enc.injective
    exact not_finite B
  obtain ⟨fold⟩ : Nonempty (R × Bool ↪ R) := by
    apply (Cardinal.le_def _ _).mp
    rw [Cardinal.mk_prod]
    simpa using (Cardinal.mul_eq_left (Cardinal.aleph0_le_mk R)
      ((Cardinal.natCast_le_aleph0 (n := 2)).trans (Cardinal.aleph0_le_mk R))
      (show (2 : Cardinal.{u}) ≠ 0 by simp)).le
  let key (x : B) : R := ⟨b x,x,rfl⟩
  have core (r : R) : b r.val = r.val := by
    obtain ⟨x,hx⟩ := r.prop
    change (orbitCode v r.val).1 = r.val
    rw [← hx]
    by_cases h : x ≤ v x
    · simp [b,orbitCode,h]
    · have h' := le_of_not_ge h
      simp [b,orbitCode,h,h',hv x]
  let D (x : B) := ∃ j : R, fold (j,true) = key x
  have tagged (x : B) (i : Bool) : key (fold (fold (enc x), i)).val = fold (fold (enc x), i) :=
    Subtype.ext (core _)
  have inj (i : Bool) : Injective (fun x : B => (fold (fold (enc x),i)).val) := by
    intro x y h
    exact enc.injective (fold.injective (Prod.mk.inj (fold.injective (Subtype.ext h))).1)
  refine ⟨D, fun x => ?_, ⟨⟨fun x => ⟨_, fold (enc x), (tagged x true).symm⟩,
    fun x y h => inj true (congrArg (fun z : {x // D x} => z.val) h)⟩⟩, ⟨⟨fun x => ⟨(fold (fold (enc x),false)).val,?_⟩,
    fun x y h => inj false (congrArg (fun z : {x // ¬D x} => z.val) h)⟩⟩⟩
  · have e : key (v x) = key x := Subtype.ext (orbitCode_flip v hv x)
    simp only [D,e]
  · rintro ⟨j,hj⟩
    rw [tagged x false] at hj
    exact Bool.noConfusion (Prod.mk.inj (fold.injective hj)).2

/-- Extend an embedding on one part to a permutation using large complements on both sides. -/
private theorem extend_embedding {B : Type u} {D : B → Prop}
    (f : {x // D x} ↪ B) (source : B ↪ {x // ¬D x})
    (target : B ↪ {x // x ∉ Set.range f}) :
    ∃ h : Perm B, ∀ x : {x // D x}, h x = f x := by
  classical
  let P := Set.range f
  obtain ⟨c⟩ := Embedding.antisymm ((Embedding.subtype _).trans target)
    ((Embedding.subtype _).trans source)
  let e := ((sumCompl D).symm.trans ((Equiv.ofInjective f f.injective).sumCongr c)).trans
    (sumCompl (· ∈ P))
  refine ⟨e, fun x => ?_⟩
  simp [e, Equiv.sumCompl_symm_apply_of_pos x.prop]

/-- A restriction of an involution is conjugate into a prescribed coloring stabilizer
when its complement contains a full-size reservoir of points. -/
private theorem hide {B : Type u} [LinearOrder B] (Q : B → ℕ) (e : B × Fin 3 ↪ B)
    (he : ∀ x, Q (e (x,0)) = Q (e (x,1)))
    (v : Perm B) (hv : Involutive v) (D : B → Prop) (hd : ∀ x, D (v x) ↔ D x)
    (reserve : B ↪ {x // ¬D x}) :
    ∃ h : Perm B, ∀ x, D x → Q (h (v x)) = Q (h x) := by
  classical
  let tag : Bool ↪ Fin 3 := ⟨fun b => if b then 1 else 0, by decide⟩
  let f : {x // D x} ↪ B := (Embedding.subtype _).trans
    ((⟨orbitCode v,orbitCode_inj v⟩ : B ↪ B × Bool).trans
      (((Embedding.refl B).prodMap tag).trans e))
  have val (x : {x // D x}) : f x = e ((orbitCode v x).1,tag (orbitCode v x).2) := rfl
  let spare : B ↪ {x // x ∉ Set.range f} :=
    ⟨fun x => ⟨e (x,2), by
      rintro ⟨y,hy⟩
      rw [val] at hy
      have hh := (Prod.mk.inj (e.injective hy)).2
      have impossible : ∀ b : Bool, tag b ≠ 2 := by decide
      exact impossible _ hh⟩, fun x y h =>
      (Prod.mk.inj (e.injective (congrArg Subtype.val h))).1⟩
  obtain ⟨h,hh⟩ := extend_embedding f reserve spare
  refine ⟨h, fun x hx => ?_⟩
  rw [hh ⟨v x,(hd x).mpr hx⟩,hh ⟨x,hx⟩,val,val,orbitCode_flip v hv x]
  cases (orbitCode v (v x)).2 <;> cases (orbitCode v x).2 <;>
    first | rfl | exact he _ | exact (he _).symm

private def clip {B} (v : Perm B) (hv : Involutive v) (D : B → Prop) [DecidablePred D]
    (hd : ∀ x, D (v x) ↔ D x) : Perm B :=
  let f x := if D x then v x else x
  let inv : ∀ x, f (f x) = x := fun x => by
    by_cases h : D x
    · simp [f,h,(hd x).mpr h,hv x]
    · simp [f,h]
  ⟨f,f,inv,inv⟩

@[expose] def Hides {B} (Q : B → ℕ) (v : Perm B) := ∃ h : Perm B, ∀ x, Q (h (v x)) = Q (h x)

private theorem split_hidden {B : Type u} [Infinite B] (Q : B → ℕ) (e : B × Fin 3 ↪ B)
    (he : ∀ x, Q (e (x,0)) = Q (e (x,1))) (v : Perm B) (hv : Involutive v) :
    ∃ a b : Perm B, Hides Q a ∧ Hides Q b ∧ v = a * b := by
  classical
  let := linearOrderOfSTO (WellOrderingRel : B → B → Prop)
  obtain ⟨D,hd,⟨one⟩,⟨two⟩⟩ := split_orbits v hv
  let E x := ¬ D x
  have hE x : E (v x) ↔ E x := not_congr (hd x)
  let a := clip v hv D hd
  let b := clip v hv E hE
  obtain ⟨s,hs⟩ := hide Q e he v hv D hd two
  let reserveE : B ↪ {x // ¬E x} := one.trans
    ⟨fun x => ⟨x.val,fun h => h x.prop⟩,fun _ _ h => Subtype.ext (congrArg (fun z : {x // ¬E x} => z.val) h)⟩
  obtain ⟨t,ht⟩ := hide Q e he v hv E hE reserveE
  refine ⟨a,b,⟨s,fun x => ?_⟩,⟨t,fun x => ?_⟩,?_⟩
  · by_cases h : D x <;> simp [a,clip,h,hs x]
  · by_cases h : E x <;> simp [b,clip,h,ht x]
  · ext x
    by_cases hx : D x
    · simp [Perm.mul_apply,a,b,clip,E,hx]
    · simp [Perm.mul_apply,a,b,clip,E,hx,show ¬D (v x) from mt (hd x).mp hx]

/-- Pick an origin on each cycle and reflect the integer coordinate about it. The
reflection is independent of the coordinate even on a finite cycle. -/
private theorem cycle_reflection {B : Type u} (p : Perm B) :
    ∃ r : Perm B, (∀ x, r (r x) = x) ∧ (∀ x, r (p x) = p.symm (r x)) ∧
      ∀ x, p.SameCycle x (r x) := by
  classical
  let cls (x : B) := Quotient.mk (Perm.SameCycle.setoid p) x
  let base (x : B) := (cls x).out
  have repr (x : B) : p.SameCycle (base x) x := Quotient.exact (cls x).out_eq
  let idx (x : B) := (repr x).choose
  have atIdx (x : B) : (p ^ idx x) (base x) = x := (repr x).choose_spec
  have origin {x y : B} (h : p.SameCycle x y) : base x = base y :=
    congrArg Quotient.out (show cls x = cls y from Quotient.sound h)
  let rev (x : B) := (p ^ (-idx x)) (base x)
  have atNeg (x : B) (j : ℤ) : rev ((p^j) (base x)) = (p^(-j)) (base x) := by
    let y := (p^j) (base x)
    have common : base y = base x := (origin ((repr x).symm.trans ⟨j,rfl⟩)).symm
    have h := atIdx y
    rw [common] at h
    change (p ^ idx y) (base x) = (p ^ j) (base x) at h
    have eq := congrArg (fun t : B => (p ^ (-idx y-j)) t) h
    change (p ^ (-idx y)) (base y) = _
    rw [common]
    simpa only [← Perm.mul_apply, ← zpow_add, sub_add_cancel,
      show -idx y-j+idx y = -j by omega] using eq.symm
  have inv (x : B) : rev (rev x) = x := by
    calc
      rev (rev x) = (p ^ (-(-idx x))) (base x) := atNeg x (-idx x)
      _ = x := by simpa using atIdx x
  let r : Perm B := ⟨rev,rev,inv,inv⟩
  refine ⟨r, inv, fun x => ?_, fun x => (repr x).symm.trans ⟨-idx x,rfl⟩⟩
  change rev (p x) = p.symm ((p ^ (-idx x)) (base x))
  have step : p x = (p ^ (1 + idx x)) (base x) := by simp [zpow_add, atIdx]
  rw [step, atNeg]
  change (p ^ (-(1+idx x))) (base x) = (p⁻¹ * p ^ (-idx x)) (base x)
  rw [show -(1+idx x) = -1 + (-idx x) by omega, zpow_add, zpow_neg_one]

/-- A uniform bound of four conjugates works on every infinite block admitting the
same-color matching and hence on unrestricted products of such blocks. -/
theorem four_hidden {B : Type u} [Infinite B] (Q : B → ℕ) (e : B × Fin 3 ↪ B)
    (he : ∀ x, Q (e (x,0)) = Q (e (x,1))) (p : Perm B) :
    ∃ a b c d : Perm B, Hides Q a ∧ Hides Q b ∧ Hides Q c ∧ Hides Q d ∧
      p = (a*b)*(c*d) := by
  obtain ⟨r,hinv,hrev,_⟩ := cycle_reflection p
  have hi : Involutive (p*r) := fun x => by
    simp only [Perm.mul_apply,hrev,hinv,p.apply_symm_apply]
  obtain ⟨a,b,ha,hb,eq⟩ := split_hidden Q e he (p*r) hi
  obtain ⟨c,d,hc,hd,eq'⟩ := split_hidden Q e he r hinv
  refine ⟨a,b,c,d,ha,hb,hc,hd,?_⟩
  rw [← eq,← eq']
  ext x
  simp [hinv]

end WellOrderUnion

end

@[expose] public section
namespace WellOrderUnion

open Equiv Function

private abbrev Cell {A : Type u} (P : A → ℕ) (i : ℕ) := {x // P x = i}

private def assemble {A : Type u} {P : A → ℕ} (v : ∀ i, Perm (Cell P i)) : Perm A :=
  (sigmaFiberEquiv P).permCongr (sigmaCongrRight v)

private theorem assemble_at {A : Type u} {P : A → ℕ} (v : ∀ i, Perm (Cell P i))
    {i : ℕ} (x : Cell P i) : assemble v x.val = (v i x).val := by
  obtain ⟨x,rfl⟩ := x
  rfl

private theorem assemble_preserves {A : Type u} {P : A → ℕ} (v : ∀ i, Perm (Cell P i)) :
    Preserves P (assemble v) :=
  fun x => (v (P x) ⟨x,rfl⟩).prop

private def restrict {A : Type u} {P : A → ℕ} (g : Perm A) (hg : Preserves P g) (i : ℕ) :
    Perm (Cell P i) := g.subtypePerm (fun x => by rw [hg x])

private theorem restrict_val {A : Type u} {P : A → ℕ} (g : Perm A) (hg : Preserves P g)
    {i : ℕ} (x : Cell P i) : (restrict g hg i x).val = g x.val := rfl

/-- This second color singles out every atom in every countable block simultaneously. -/
private noncomputable def label {A : Type u} (P : A → ℕ) (i : ℕ) : Cell P i → ℕ :=
  open Classical in
  if h : Countable (Cell P i) then (@Countable.exists_injective_nat (Cell P i) h).choose
    else fun _ => 0

private theorem label_inj {A : Type u} {P : A → ℕ} {i : ℕ} (h : Countable (Cell P i)) :
    Injective (label P i) := by
  simpa only [label, dite_eq_left h] using (@Countable.exists_injective_nat (Cell P i) h).choose_spec

private def Hidden {A : Type u} (P Q : A → ℕ) (g : Perm A) : Prop :=
  ∃ s : Perm A, Preserves P s ∧ ∀ x, Q (s (g x)) = Q (s x)

/-- Conjugators can be chosen in every block in the ambient universe and assembled
into one permutation. The number of factors is uniform across the blocks. -/
private theorem assemble_hidden {A : Type u} {P Q : A → ℕ} (v : ∀ i, Perm (Cell P i))
    (hv : ∀ i, Hides (fun x : Cell P i => Q x.val) (v i)) : Hidden P Q (assemble v) := by
  classical
  simp only [Hides] at hv
  choose h hh using hv
  refine ⟨assemble h,assemble_preserves h, fun x => ?_⟩
  let y : Cell P (P x) := ⟨x,rfl⟩
  change Q (assemble h (assemble v y.val)) = Q (assemble h y.val)
  rw [assemble_at, assemble_at, assemble_at]
  exact hh _ _

/-- The refinement depends only on P. For every further coloring Q its stabilizer
is large enough, after taking conjugates inside the original block stabilizer,
to generate every permutation preserving the refinement. -/
private theorem common_support {A : Type u} (P : A → ℕ) :
    ∃ R : A → ℕ, ∀ (g : Perm A), Preserves R g → ∀ Q : A → ℕ,
      ∃ a b c d : Perm A, Hidden P Q a ∧ Hidden P Q b ∧ Hidden P Q c ∧ Hidden P Q d ∧
        g = (a*b)*(c*d) := by
  classical
  let R (x : A) := Nat.pair (P x) (label P (P x) ⟨x,rfl⟩)
  refine ⟨R,fun g hr Q => ?_⟩
  have pieces (x : A) := Nat.pair_eq_pair.mp (hr x)
  have hg : Preserves P g := fun x => (pieces x).1
  let p := restrict g hg
  have pin (i : ℕ) (h : Countable (Cell P i)) : p i = 1 := by
    apply Equiv.ext
    intro y
    apply label_inj h
    change label P i (p i y) = label P i y
    obtain ⟨x,rfl⟩ := y
    have aux (j : ℕ) (z : Cell P j) : label P (P z.val) ⟨z.val,rfl⟩ = label P j z := by
      obtain ⟨u,rfl⟩ := z
      rfl
    exact (aux _ (p _ ⟨x,rfl⟩)).symm.trans (pieces x).2
  have parts (i : ℕ) :
      ∃ a b c d : Perm (Cell P i), Hides (fun x => Q x.val) a ∧ Hides (fun x => Q x.val) b ∧
       Hides (fun x => Q x.val) c ∧ Hides (fun x => Q x.val) d ∧ p i = (a*b)*(c*d) := by
    by_cases h : Countable (Cell P i)
    · have one : Hides (fun x : Cell P i => Q x.val) 1 := ⟨1,fun _ => rfl⟩
      exact ⟨1,1,1,1,one,one,one,one,by simp [pin i h]⟩
    · have : Uncountable (Cell P i) := not_countable_iff.mp h
      obtain ⟨e,he⟩ := coloredTriples (fun x : Cell P i => Q x.val)
      exact four_hidden _ e he _
  choose a b c d ha hb hc hd factor using parts
  refine ⟨assemble a,assemble b,assemble c,assemble d,assemble_hidden _ ha,
    assemble_hidden _ hb,assemble_hidden _ hc,assemble_hidden _ hd,?_⟩
  ext x
  let y : Cell P (P x) := ⟨x,rfl⟩
  change (p _ y).val = (assemble a * assemble b * (assemble c * assemble d)) y.val
  rw [factor (P x)]
  simp only [Perm.mul_apply,assemble_at]

theorem simultaneous_fixing {A : Type u} {X : Type v} (act : Perm A →* Perm X) (P : A → ℕ) :
    ∃ R : A → ℕ, ∀ S : Set X,
      (∀ g : Perm A, Preserves P g → act g '' S = S) →
      (∃ Q : A → ℕ, ∀ g : Perm A, Preserves Q g → ∀ x ∈ S, act g x = x) →
        ∀ g : Perm A, Preserves R g → ∀ x ∈ S, act g x = x := by
  obtain ⟨R,hr⟩ := common_support P
  refine ⟨R, fun S closed ⟨Q,hQ⟩ g hg => ?_⟩
  have fixes (v : Perm A) (good : Hidden P Q v) (x : X) (hx : x ∈ S) : act v x = x := by
    obtain ⟨s,hp,hs⟩ := good
    have hq : Preserves Q (s*v*s⁻¹) := by
      intro y
      obtain ⟨z,rfl⟩ := s.surjective y
      simpa using hs z
    have mem : act s x ∈ S := closed s hp ▸ Set.mem_image_of_mem (act s) hx
    have fixed := hQ _ hq _ mem
    apply (act s).injective
    simpa using fixed
  obtain ⟨a,b,c,d,ha,hb,hc,hd,hg'⟩ := hr g hg Q
  intro x hx
  rw [hg']
  simp only [map_mul, Perm.mul_apply, fixes d hd x hx, fixes c hc x hx, fixes b hb x hx,
    fixes a ha x hx]

end WellOrderUnion

end

@[expose] public section
namespace WellOrderUnion

open Equiv

/-- Rigidity identifies an internal well-order with a single pointwise support for
its carrier. The converse uses an ambient well-order under that same support. -/
private theorem order_iff {A : Type u} {X : Type v} (act : Perm A →* Perm X) (S : Set X) :
    WellOrderable act S ↔ ∃ P : A → ℕ, ∀ g : Perm A, Preserves P g →
      ∀ x ∈ S, act g x = x := by
  constructor
  · rintro ⟨P,r,well,h⟩
    let : IsWellOrder S r := well
    refine ⟨P, fun g hg x hx => ?_⟩
    obtain ⟨e,he⟩ := h g hg
    let y : S := ⟨x,hx⟩
    have unique := (InitialSeg.refl r).eq_relIso e y
    exact (he y).symm.trans (congrArg Subtype.val unique)
  · rintro ⟨P,h⟩
    exact ⟨P,WellOrderingRel,inferInstance, fun g hg =>
      ⟨RelIso.refl _,fun x => (h _ hg _ x.prop).symm⟩⟩

/-- In the countable partition model, the union of an internally well-orderable family
of internally well-orderable sets admits an internal well-order. The uncountable
atom type can have arbitrary cofinality. -/
theorem unionTheorem {A : Type u} [Uncountable A] {X : Type v}
    (act : Equiv.Perm A →* Equiv.Perm X) (W : Set (Set X))
    (family : WellOrderable (setAction act) W) (members : ∀ S ∈ W, WellOrderable act S) :
    WellOrderable act (Set.sUnion W) := by
  obtain ⟨P,hP⟩ := (order_iff _ _).mp family
  obtain ⟨R,uniform⟩ := simultaneous_fixing act P
  apply (order_iff _ _).mpr
  refine ⟨R, fun g hg x hx => ?_⟩
  obtain ⟨S,hS,hs⟩ := Set.mem_sUnion.mp hx
  exact uniform S (fun f hf => hP _ hf _ hS) ((order_iff _ _).mp (members S hS)) g hg x hs

end WellOrderUnion

end
