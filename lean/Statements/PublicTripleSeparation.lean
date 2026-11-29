module
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Data.Finset.Prod
public import Mathlib.Logic.Encodable.Pi
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Order.CountableDenseLinearOrder
public import Mathlib.Tactic.FinCases
@[expose] public section
noncomputable section
namespace PublicTripleWitness

namespace TripleCanon
structure Pair (X : Type*) [LT X] where
  lo : X
  hi : X
  valid : lo < hi
  deriving DecidableEq
abbrev Edges (X : Type*) := X → X → X → Bool
def Pair.map {X Y : Type*} [LinearOrder X] [LinearOrder Y] (f : X ↪o Y) (p : Pair X) : Pair Y :=
  ⟨f p.lo, f p.hi, f.strictMono p.valid⟩
def four {X : Type*} (H : Edges X) (a b c d : X) : Nat :=
  (H a b c).toNat + 2 * (H a b d).toNat + 4 * (H a c d).toNat + 8 * (H b c d).toNat
def disjointCode {X : Type*} [LinearOrder X] (H : Edges X) (a b c d : X) : Nat :=
  if b < c then 7 + four H a b c d
  else if b < d then 23 + four H a c b d
  else 39 + four H a c d b
/-- The complete ordered induced triple-system type of an unordered pair of increasing pairs.
Zero is coincidence, 1–2 a common first endpoint, 3–4 a common last endpoint,
5–6 a cross-role overlap, and 7–54 the three disjoint order patterns. -/
def code {X : Type*} [LinearOrder X] (H : Edges X) (p q : Pair X) : Nat :=
  if p.lo = q.lo then
    if p.hi = q.hi then 0 else 1 + (H p.lo (min p.hi q.hi) (max p.hi q.hi)).toNat
  else if p.hi = q.hi then 3 + (H (min p.lo q.lo) (max p.lo q.lo) p.hi).toNat
  else if p.hi = q.lo then 5 + (H p.lo p.hi q.hi).toNat
  else if q.hi = p.lo then 5 + (H q.lo q.hi p.hi).toNat
  else if p.lo < q.lo then disjointCode H p.lo p.hi q.lo q.hi
  else disjointCode H q.lo q.hi p.lo p.hi
theorem smallBit (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
theorem disjointBound {X} [LinearOrder X] (H : Edges X) (a b c d : X) :
    7 ≤ disjointCode H a b c d ∧ disjointCode H a b c d ≤ 54 := by
  have bound (w x y z : X) : four H w x y z ≤ 15 := by
    unfold four
    have := smallBit (H w x y); have := smallBit (H w x z)
    have := smallBit (H w y z); have := smallBit (H x y z)
    omega
  unfold disjointCode
  split
  · have := bound a b c d; omega
  split
  · have := bound a c b d; omega
  · have := bound a c d b; omega
theorem codeShape {X} [LinearOrder X] (H : Edges X) (p q : Pair X) :
    let c := code H p q
    c ≤ 54 ∧ (c = 0 ↔ p = q) ∧ (1 ≤ c ∧ c ≤ 2 ↔ p.lo = q.lo ∧ p ≠ q) ∧
    (3 ≤ c ∧ c ≤ 4 ↔ p.hi = q.hi ∧ p ≠ q) := by
  have ext : p = q ↔ p.lo = q.lo ∧ p.hi = q.hi := by
    cases p; cases q; simp
  simp only [code,ext]
  split <;> rename_i e
  · split <;> rename_i f
    · exact ⟨by decide,⟨fun _ => ⟨e,f⟩,fun _ => rfl⟩,by simp [ext.mpr ⟨e,f⟩],by simp [ext.mpr ⟨e,f⟩]⟩
    · have := smallBit (H q.lo (min p.hi q.hi) (max p.hi q.hi))
      have ne : p ≠ q := fun h => f (congrArg Pair.hi h)
      simp [e,f,ne]; omega
  · split <;> rename_i f
    · have := smallBit (H (min p.lo q.lo) (max p.lo q.lo) q.hi)
      have ne : p ≠ q := fun h => e (congrArg Pair.lo h)
      simp [e,f,ne]; omega
    · simp only [e,f,false_and,iff_false]
      split
      · have := smallBit (H p.lo p.hi q.hi); omega
      split
      · have := smallBit (H q.lo q.hi p.hi); omega
      split
      · have := disjointBound H p.lo p.hi q.lo q.hi; omega
      · have := disjointBound H q.lo q.hi p.lo p.hi; omega
theorem mapCode {X Y} [LinearOrder X] [LinearOrder Y] (H : Edges X) (K : Edges Y)
    (f : X ↪o Y) (h : ∀ a b c, K (f a) (f b) (f c) = H a b c) (p q : Pair X) :
    code K (p.map f) (q.map f) = code H p q := by
  simp only [code,Pair.map,disjointCode,four,f.injective.eq_iff,f.lt_iff_lt,← f.monotone.map_min,
    ← f.monotone.map_max,h]
def samplePair : Fin 10 → Pair (Fin 5) :=
  ![⟨0,1,by decide⟩,⟨0,2,by decide⟩,⟨0,3,by decide⟩,⟨0,4,by decide⟩,
    ⟨1,2,by decide⟩,⟨1,3,by decide⟩,⟨1,4,by decide⟩,
    ⟨2,3,by decide⟩,⟨2,4,by decide⟩,⟨3,4,by decide⟩]
/-- Only the values on increasing triples are used. -/
def sampleGraph (mask : Nat) : Edges (Fin 5) := fun a b c =>
  if a = b ∨ b = c ∨ c = a then false else
    let lo := min a.val (min b.val c.val)
    let hi := max a.val (max b.val c.val)
    let mid := a.val + b.val + c.val - lo - hi
    mask.testBit (lo + mid * (mid - 1) / 2 + hi * (hi - 1) * (hi - 2) / 6)
structure Diagram where
  mask : Nat
  left : Fin 10
  center : Fin 10
  right : Fin 10
/-- Each shape of source diagram and each shared-endpoint target have fixed
placements. The five weights mark the independent target triple and four source triples. -/
structure Recipe where
  left : Fin 10
  center : Fin 10
  right : Fin 10
  target : Nat
  abc : Nat
  abd : Nat
  acd : Nat
  bcd : Nat
def recipes : Array Recipe := #[
  ⟨0,0,0,0,0,0,0,0⟩, ⟨0,0,0,0,0,0,0,0⟩,
  ⟨0,1,2,2,5,0,0,0⟩, ⟨0,0,0,0,0,0,0,0⟩,
  ⟨0,0,0,0,0,0,0,0⟩, ⟨2,5,7,4,10,0,0,0⟩,
  ⟨4,0,5,8,3,0,0,0⟩, ⟨1,7,4,1,12,0,0,0⟩,
  ⟨0,9,1,1,6,48,128,768⟩, ⟨1,9,4,1,12,96,384,512⟩,
  ⟨1,6,2,4,3,16,160,320⟩, ⟨2,8,5,2,12,96,384,512⟩,
  ⟨2,4,3,128,1,18,36,72⟩, ⟨3,7,6,16,12,96,384,512⟩]

def witness (c : Fin 55) (d : Fin 4) : Diagram :=
  let shape := if c.val = 0 then 0 else if c.val < 7 then 1 + (c.val-1)/2 else 4 + (c.val-7)/16
  let bits := if c.val < 7 then (c.val-1)%2 else (c.val-7)%16
  let p := recipes[2*shape + d.val/2]?.getD ⟨0,0,0,0,0,0,0,0⟩
  let mask := (d.val%2)*p.target + (bits.testBit 0).toNat*p.abc + (bits.testBit 1).toNat*p.abd +
    (bits.testBit 2).toNat*p.acd + (bits.testBit 3).toNat*p.bcd
  ⟨mask,p.left,p.center,p.right⟩
def Wanted (c d : Nat) : Prop := c ≠ 0 ∧ (c ≤ 2 → d ≤ 2) ∧ (3 ≤ c ∧ c ≤ 4 → 3 ≤ d)
instance (c d : Nat) : Decidable (Wanted c d) := by unfold Wanted; infer_instance
/-- Every permissible implication has an explicit five-point certificate.
The kernel checks all triple patterns in this finite table. -/
theorem checkDiagrams : ∀ (c : Fin 55) (d : Fin 4), Wanted c.val (d.val+1) →
    let w := witness c d
    let p := samplePair w.left
    let q := samplePair w.center
    let r := samplePair w.right
    code (sampleGraph w.mask) p q = c.val ∧ code (sampleGraph w.mask) r q = c.val ∧
      code (sampleGraph w.mask) p r = d.val+1 := by
  set_option maxRecDepth 32768 in
  set_option maxHeartbeats 0 in
  decide +kernel
section
variable {X : Type*} [LinearOrder X]
/-- The age realizes every ordered triple system on five points. -/
def RealizesFive (H : Edges X) : Prop :=
  ∀ mask, ∃ f : Fin 5 ↪o X, ∀ a b c, H (f a) (f b) (f c) = sampleGraph mask a b c
/-- Ultrahomogeneity on induced diagrams containing two pairs. An automorphism
may exchange the two pairs since the four-point code forgets their ordering. -/
def PairHomogeneous (H : Edges X) : Prop := ∀ a b p q : Pair X, code H a b = code H p q →
  ∃ f : X ≃o X, (∀ i j k, H (f i) (f j) (f k) = H i j k) ∧
    ((a.map f.toOrderEmbedding = p ∧ b.map f.toOrderEmbedding = q) ∨
     (a.map f.toOrderEmbedding = q ∧ b.map f.toOrderEmbedding = p))
def Invariant (H : Edges X) (E : Pair X → Pair X → Prop) : Prop :=
  ∀ f : X ≃o X, (∀ i j k, H (f i) (f j) (f k) = H i j k) →
    ∀ a b, E a b → E (a.map f.toOrderEmbedding) (b.map f.toOrderEmbedding)
theorem transfer {H : Edges X} {E : Pair X → Pair X → Prop} (hom : PairHomogeneous H)
    (inv : Invariant H E) (equ : Equivalence E) {a b p q} (same : code H a b = code H p q)
    (h : E a b) : E p q := by
  obtain ⟨f,pres,hits⟩ := hom a b p q same
  have hh := inv f pres a b h
  rcases hits with ⟨u,v⟩ | ⟨u,v⟩
  · rwa [u,v] at hh
  · rw [u,v] at hh
    exact equ.symm hh
theorem bridge {H : Edges X} {E : Pair X → Pair X → Prop} (age : RealizesFive H)
    (hom : PairHomogeneous H) (inv : Invariant H E) (equ : Equivalence E)
    {a b p q} (ab : E a b) (lo : 1 ≤ code H p q) (hi : code H p q ≤ 4)
    (want : Wanted (code H a b) (code H p q)) : E p q := by
  let c : Fin 55 := ⟨code H a b,by have := (codeShape H a b).1; omega⟩
  let d : Fin 4 := ⟨code H p q - 1,by omega⟩
  have hd : d.val+1 = code H p q := by dsimp [d]; omega
  have checks := checkDiagrams c d (hd ▸ want)
  let w := witness c d
  obtain ⟨f,hf⟩ := age w.mask
  let l := (samplePair w.left).map f
  let z := (samplePair w.center).map f
  let r := (samplePair w.right).map f
  have left : code H l z = code H a b := (mapCode _ _ f hf _ _).trans checks.1
  have right : code H r z = code H a b := (mapCode _ _ f hf _ _).trans checks.2.1
  have target : code H l r = code H p q := (mapCode _ _ f hf _ _).trans (checks.2.2.trans hd)
  exact transfer hom inv equ target (equ.trans (transfer hom inv equ left.symm ab)
    (equ.symm (transfer hom inv equ right.symm ab)))

theorem canonize [NoMaxOrder X] (H : Edges X) (age : RealizesFive H) (hom : PairHomogeneous H)
    (E : Pair X → Pair X → Prop) (equ : Equivalence E) (inv : Invariant H E) :
    (∀ p q, E p q) ∨ (∀ p q, E p q ↔ p = q) ∨
    (∀ p q, E p q ↔ p.lo = q.lo) ∨ (∀ p q, E p q ↔ p.hi = q.hi) := by
  classical
  let F := ∀ p q : Pair X, p.lo = q.lo → E p q
  let L := ∀ p q : Pair X, p.hi = q.hi → E p q
  have forceF {a b : Pair X} (e : E a b) (nz : a ≠ b) (diff : a.hi ≠ b.hi) : F := by
    intro p q same
    by_cases ne : p = q
    · exact ne ▸ equ.refl _
    have src := codeShape H a b
    have tgt := ((codeShape H p q).2.2.1).mpr ⟨same,ne⟩
    apply bridge age hom inv equ e tgt.1 (by omega)
    unfold Wanted
    have zero : code H a b ≠ 0 := fun h => nz (src.2.1.mp h)
    have nong : ¬(3 ≤ code H a b ∧ code H a b ≤ 4) := fun h => diff ((src.2.2.2.mp h).1)
    exact ⟨zero,fun _ => tgt.2,fun h => (nong h).elim⟩
  have forceL {a b : Pair X} (e : E a b) (nz : a ≠ b) (diff : a.lo ≠ b.lo) : L := by
    intro p q same
    by_cases ne : p = q
    · exact ne ▸ equ.refl _
    have src := codeShape H a b
    have tgt := ((codeShape H p q).2.2.2).mpr ⟨same,ne⟩
    apply bridge age hom inv equ e (by omega) tgt.2
    unfold Wanted
    have zero : code H a b ≠ 0 := fun h => nz (src.2.1.mp h)
    have nong : ¬(1 ≤ code H a b ∧ code H a b ≤ 2) := fun h => diff ((src.2.2.1.mp h).1)
    exact ⟨zero,fun h => by omega,fun _ => tgt.1⟩
  by_cases fs : F
  · by_cases ls : L
    · left
      intro p q
      obtain ⟨z,hz⟩ := exists_gt (max p.hi q.hi)
      let a : Pair X := ⟨p.lo,z,p.valid.trans ((le_max_left _ _).trans_lt hz)⟩
      let b : Pair X := ⟨q.lo,z,q.valid.trans ((le_max_right _ _).trans_lt hz)⟩
      exact equ.trans (fs p a rfl) (equ.trans (ls a b rfl) (fs b q rfl))
    · right; right; left; intro p q
      refine ⟨?_,fs p q⟩
      intro h
      by_contra d
      exact ls (forceL h (fun e => d (congrArg Pair.lo e)) d)
  · by_cases ls : L
    · right; right; right; intro p q
      refine ⟨?_,ls p q⟩
      intro h
      by_contra d
      exact fs (forceF h (fun e => d (congrArg Pair.hi e)) d)
    · right; left; intro p q
      constructor
      · intro h
        by_contra ne
        have le : p.lo = q.lo := by
          by_contra d
          exact ls (forceL h ne d)
        have he : p.hi = q.hi := by
          by_contra d
          exact fs (forceF h ne d)
        cases p; cases q; simp_all
      · rintro rfl
        exact equ.refl _
end
open Set
variable {X : Type*} [LinearOrder X]
abbrev Aut (H : Edges X) := {f : X ≃o X // ∀ i j k, H (f i) (f j) (f k) = H i j k}
def idAut (H : Edges X) : Aut H := ⟨OrderIso.refl _,fun _ _ _ => rfl⟩
abbrev Atom (X : Type*) := Nat × X
def act {H : Edges X} (g : Nat → Aut H) : Atom X ↪ Atom X where
  toFun p := (p.1,(g p.1).val p.2)
  inj' := by
    rintro ⟨r,x⟩ ⟨s,y⟩ h
    obtain rfl : r = s := congrArg Prod.fst h
    exact Prod.ext rfl ((g r).val.injective (congrArg Prod.snd h))
def Fix {H : Edges X} (S : Finset (Atom X)) (g : Nat → Aut H) :=
  ∀ a ∈ S, act g a = a
def SubsetSupported (H : Edges X) (Y : Set (Atom X)) :=
  ∃ S : Finset (Atom X), ∀ g : Nat → Aut H, Fix S g → ∀ y ∈ Y, act g y ∈ Y
def EqSupported (H : Edges X) (E : Finset (Atom X) → Finset (Atom X) → Prop) :=
  ∃ S : Finset (Atom X), ∀ g : Nat → Aut H, Fix S g → ∀ s t,
    E s t → E (s.map (act g)) (t.map (act g))
def assignOne {H : Edges X} (r : Nat) (f : Aut H) (i : Nat) : Aut H :=
  if i = r then f else idAut H
def slice (S : Finset (Atom X)) (r : Nat) : Finset X :=
  (S.filter (fun z => z.1 = r)).image Prod.snd
theorem memSlice {S : Finset (Atom X)} {r x} : x ∈ slice S r ↔ (r,x) ∈ S := by
  constructor
  · intro h
    obtain ⟨⟨i,y⟩,hy,e⟩ := Finset.mem_image.mp h
    obtain ⟨hs,hi⟩ := Finset.mem_filter.mp hy
    simpa using (show (r,x) = (i,y) from Prod.ext hi.symm e.symm) ▸ hs
  · exact fun h => Finset.mem_image.mpr ⟨(r,x),Finset.mem_filter.mpr ⟨h,rfl⟩,rfl⟩
theorem fixesOne {H : Edges X} {S : Finset (Atom X)} {r : Nat} {f : Aut H}
    (fix : ∀ x ∈ slice S r, f.val x = x) : Fix S (assignOne r f) := by
  rintro ⟨i,x⟩ hx
  by_cases e : i = r
  · subst i
    simpa [act,assignOne] using fix x (memSlice.mpr hx)
  · simp [act,assignOne,e,idAut]
def copyPair (r : Nat) (p : Pair X) : Finset (Atom X) := {(r,p.lo),(r,p.hi)}
theorem mapCopy {H : Edges X} (r : Nat) (f : Aut H) (p : Pair X) :
    (copyPair r p).map (act (assignOne r f)) = copyPair r (p.map f.val.toOrderEmbedding) := by
  simp [copyPair,act,assignOne,Pair.map]

def CanonicalOnRow (E : Finset (Atom X) → Finset (Atom X) → Prop) (r : Nat) :=
  let R := fun p q : Pair X => E (copyPair r p) (copyPair r q)
  (∀ p q, R p q) ∨ (∀ p q, R p q ↔ p = q) ∨
  (∀ p q, R p q ↔ p.lo = q.lo) ∨ (∀ p q, R p q ↔ p.hi = q.hi)
theorem canonicalRow [NoMaxOrder X] (H : Edges X) (age : RealizesFive H)
    (hom : PairHomogeneous H) (E : Finset (Atom X) → Finset (Atom X) → Prop)
    (equ : Equivalence E) (supp : EqSupported H E) : ∃ r, CanonicalOnRow E r := by
  obtain ⟨S,hs⟩ := supp
  obtain ⟨r,hr⟩ := Finset.exists_nat_subset_range (S.image Prod.fst)
  have fresh (x : X) : (r,x) ∉ S := by
    intro h
    have lt := Finset.mem_range.mp (hr (Finset.mem_image.mpr ⟨(r,x),h,rfl⟩))
    exact Nat.lt_irrefl _ lt
  refine ⟨r,canonize H age hom _ ⟨fun _ => equ.refl _,fun h => equ.symm h,fun a b => equ.trans a b⟩ ?_⟩
  intro f pres a b ab
  let g : Aut H := ⟨f,pres⟩
  have fix : Fix S (assignOne r g) := fixesOne (fun x hx => (fresh x (memSlice.mp hx)).elim)
  simpa only [mapCopy] using hs (assignOne r g) fix _ _ ab

/-- This is the induced one-point type over a finite parameter set.
The triple predicate is read on unordered triples (hence symmetric). -/
def SameOne (H : Edges X) (F : Finset X) (x y : X) :=
  (∀ a ∈ F, (a < x ↔ a < y) ∧ (x < a ↔ y < a)) ∧
    (∀ a ∈ F, ∀ b ∈ F, H x a b = H y a b)
def OneHomogeneous (H : Edges X) : Prop := ∀ (F : Finset X) (x y : X), x ∉ F → y ∉ F →
  SameOne H F x y → ∃ f : Aut H, (∀ a ∈ F, f.val a = a) ∧ f.val x = y
/-- The finite-extension property restricted to copies of a single one-point
type: add n ordered vertices in that cut with arbitrary internal edge pattern.
Only the edges involving two old vertices are constrained by the one-point type. -/
def CloneAge (H : Edges X) : Prop := ∀ (F : Finset X) (x : X), x ∉ F → ∀ n (edge : Edges (Fin n)),
  ∃ f : Fin n ↪o X, (∀ i, f i ∉ F ∧ SameOne H F x (f i)) ∧
    ∀ i j k, i < j → j < k → H (f i) (f j) (f k) = edge i j k
def HasTriple (H : Edges X) (s : Finset (Atom X)) :=
  ∃ r a b c, (r,a) ∈ s ∧ (r,b) ∈ s ∧ (r,c) ∈ s ∧ a < b ∧ b < c ∧ H a b c = true
noncomputable def tripleColor (H : Edges X) (s : Finset (Atom X)) : Bool :=
  open Classical in decide (HasTriple H s)
theorem tripleTrue {H : Edges X} {s : Finset (Atom X)} : tripleColor H s = true ↔ HasTriple H s := by
  classical
  simp [tripleColor]
theorem colorInvariant (H : Edges X) (g : Nat → Aut H) (s : Finset (Atom X)) :
    tripleColor H (s.map (act g)) = tripleColor H s := by
  apply Bool.eq_iff_iff.mpr
  rw [tripleTrue,tripleTrue]
  constructor
  · rintro ⟨r,a,b,c,ha,hb,hc,ab,bc,edge⟩
    obtain ⟨⟨ra,x⟩,hx,ex⟩ := Finset.mem_map.mp ha
    obtain ⟨⟨rb,y⟩,hy,ey⟩ := Finset.mem_map.mp hb
    obtain ⟨⟨rc,z⟩,hz,ez⟩ := Finset.mem_map.mp hc
    obtain rfl : ra = r := congrArg Prod.fst ex
    obtain rfl : rb = ra := congrArg Prod.fst ey
    obtain rfl : rc = rb := congrArg Prod.fst ez
    obtain rfl : (g rc).val x = a := congrArg Prod.snd ex
    obtain rfl : (g rc).val y = b := congrArg Prod.snd ey
    obtain rfl : (g rc).val z = c := congrArg Prod.snd ez
    exact ⟨rc,x,y,z,hx,hy,hz,(g rc).val.lt_iff_lt.mp ab,(g rc).val.lt_iff_lt.mp bc,
      (g rc).property x y z ▸ edge⟩
  · rintro ⟨r,a,b,c,ha,hb,hc,ab,bc,edge⟩
    exact ⟨r,(g r).val a,(g r).val b,(g r).val c,Finset.mem_map.mpr ⟨_,ha,rfl⟩,
      Finset.mem_map.mpr ⟨_,hb,rfl⟩,Finset.mem_map.mpr ⟨_,hc,rfl⟩,
      (g r).val.strictMono ab,(g r).val.strictMono bc,((g r).property _ _ _).trans edge⟩
def sampled {n : Nat} (r : Nat) (f : Fin n ↪o X) : Finset (Atom X) :=
  Finset.univ.map ⟨fun i => (r,f i),fun _ _ h => f.injective (congrArg Prod.snd h)⟩

theorem patternOnSubset (H : Edges X) (age : CloneAge H) (hom : OneHomogeneous H)
    (Y : Set (Atom X)) (inf : Y.Infinite) (hs : SubsetSupported H Y) (n : Nat) (hn : 3 ≤ n)
    (color : Bool) : ∃ s : Finset (Atom X), (s : Set (Atom X)) ⊆ Y ∧ s.card = n ∧ tripleColor H s = color := by
  classical
  obtain ⟨S,stable⟩ := hs
  obtain ⟨⟨r,x⟩,hx,out⟩ := (inf.sdiff S.finite_toSet).nonempty
  have fresh : x ∉ slice S r := fun h => out (memSlice.mp h)
  obtain ⟨f,types,pat⟩ := age (slice S r) x fresh n (fun _ _ _ => color)
  have inside (i : Fin n) : (r,f i) ∈ Y := by
    obtain ⟨e,fix,move⟩ := hom _ _ _ fresh (types i).1 (types i).2
    simpa [act,assignOne,move] using stable (assignOne r e) (fixesOne fix) (r,x) hx
  let s := sampled r f
  refine ⟨s,?_,by simp [s,sampled],?_⟩
  · intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz
    exact inside i
  have mem (i : Fin n) : (r,f i) ∈ s := Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  cases color with
  | true =>
    apply tripleTrue.mpr
    let i : Fin n := ⟨0,by omega⟩
    let j : Fin n := ⟨1,by omega⟩
    let k : Fin n := ⟨2,by omega⟩
    have ij : i < j := Nat.zero_lt_one
    have jk : j < k := by change 1 < (2 : Nat); decide
    exact ⟨r,f i,f j,f k,mem i,mem j,mem k,f.strictMono ij,f.strictMono jk,pat i j k ij jk⟩
  | false =>
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨r',a,b,c,ha,hb,hc,ab,bc,edge⟩ := tripleTrue.mp h
    obtain ⟨i,_,ei⟩ := Finset.mem_map.mp ha
    obtain ⟨j,_,ej⟩ := Finset.mem_map.mp hb
    obtain ⟨k,_,ek⟩ := Finset.mem_map.mp hc
    obtain rfl : f i = a := congrArg Prod.snd ei
    obtain rfl : f j = b := congrArg Prod.snd ej
    obtain rfl : f k = c := congrArg Prod.snd ek
    rw [pat i j k (f.lt_iff_lt.mp ab) (f.lt_iff_lt.mp bc)] at edge
    contradiction
/-- Every row is an infinite internally linearly ordered subset. The empty
support preserves its membership and its induced order. -/
theorem orderedRows [Infinite X] (H : Edges X) (r : Nat) :
    {a : Atom X | a.1 = r}.Infinite ∧ SubsetSupported H {a : Atom X | a.1 = r} ∧
    ∀ g : Nat → Aut H, ∀ x y : X, (act g (r,x)).2 < (act g (r,y)).2 ↔ x < y := by
  have inf := Set.infinite_range_of_injective (f := fun x : X => (r,x))
    (fun _ _ e => congrArg Prod.snd e)
  exact ⟨inf.mono (by rintro _ ⟨x,rfl⟩; rfl),⟨∅,fun _ _ _ hx => hx⟩,
    fun g _ _ => (g r).val.lt_iff_lt⟩

def Separation (H : Edges X) : Prop :=
    (∀ E, Equivalence E → EqSupported H E → ∃ r, CanonicalOnRow E r ∧
      {a : Atom X | a.1 = r}.Infinite ∧ SubsetSupported H {a : Atom X | a.1 = r} ∧
      ∀ g : Nat → Aut H, ∀ x y : X, (act g (r,x)).2 < (act g (r,y)).2 ↔ x < y) ∧
    (∀ g : Nat → Aut H, ∀ s, tripleColor H (s.map (act g)) = tripleColor H s) ∧
    (∀ n ≥ 3, ∀ Y : Set (Atom X), Y.Infinite → SubsetSupported H Y → ∀ color : Bool,
      ∃ s : Finset (Atom X), (s : Set (Atom X)) ⊆ Y ∧ s.card = n ∧ tripleColor H s = color)
/-- A single finite-support model has canonical pairs but fails every finite
higher-arity binary Ramsey property on its atom carrier. -/
theorem simultaneousSeparation [NoMaxOrder X] [Infinite X] (H : Edges X)
    (five : RealizesFive H) (pairs : PairHomogeneous H) (age : CloneAge H) (one : OneHomogeneous H) :
    Separation H := by
  refine ⟨?_,colorInvariant H,fun n hn Y hi hs col => patternOnSubset H age one Y hi hs n hn col⟩
  intro E eq supp
  obtain ⟨r,hr⟩ := canonicalRow H five pairs E eq supp
  exact ⟨r,hr,orderedRows H r⟩
end TripleCanon

namespace GenericTripleWitness
open Set Function
abbrev Request := ℚ × ℚ × Finset (Finset ℕ)
noncomputable def req (n : ℕ) : Request := by
  letI := Encodable.ofCountable Request
  exact (Encodable.decode (α := Request) n.unpair.1).getD default
theorem requestsLate (R : Request) (bound : ℕ) : ∃ n > bound, req n = R := by
  letI := Encodable.ofCountable Request
  let id := Encodable.encode R
  refine ⟨Nat.pair id (bound+1),(Nat.lt_succ_self _).trans_le (Nat.right_le_pair ..),?_⟩
  simp [req,Nat.unpair_pair,id]
def lower (n : ℕ) := if (req n).1 < (req n).2.1 then (req n).1 else 0
def upper (n : ℕ) := if (req n).1 < (req n).2.1 then (req n).2.1 else 1
theorem gap (n : ℕ) : lower n < upper n := by
  unfold lower upper
  split <;> simp_all
theorem pick (n : ℕ) (past : Fin n → ℚ) :
    ∃ q : ℚ, q ∈ Ioo (lower n) (upper n) ∧ q ∉ Set.range past :=
  ((Set.Ioo_infinite (gap n)).sdiff (Set.finite_range past)).nonempty
noncomputable def loc (n : ℕ) : ℚ := n.strongRecOn fun n old => (pick n (fun i => old i.val i.isLt)).choose
theorem loc_conditions (n : ℕ) : loc n ∈ Ioo (lower n) (upper n) ∧
    loc n ∉ Set.range (fun i : Fin n => loc i.val) := by
  have eq : loc n = (pick n (fun i : Fin n => loc i.val)).choose := Nat.strongRecOn_eq _ _
  rw [eq]
  exact (pick n _).choose_spec
theorem loc_injective : Function.Injective loc := by
  intro i j e
  rcases lt_trichotomy i j with h|h|h
  · exact ((loc_conditions j).2 ⟨⟨i,h⟩,e⟩).elim
  · exact h
  · exact ((loc_conditions i).2 ⟨⟨j,h⟩,e.symm⟩).elim
structure Vertex where
  serial : ℕ
  deriving DecidableEq, Inhabited
def serialMap : Vertex ↪ ℕ := ⟨Vertex.serial,by rintro ⟨a⟩ ⟨b⟩ e; exact congrArg Vertex.mk e⟩
instance : Countable Vertex := serialMap.injective.countable
instance : Infinite Vertex := Infinite.of_injective Vertex.mk (fun _ _ e => congrArg Vertex.serial e)
def position (x : Vertex) := loc x.serial
instance : LinearOrder Vertex := LinearOrder.lift' position (loc_injective.comp serialMap.injective)

def edgeOf (s : Finset ℕ) : Bool :=
  if h : s.card = 3 then
    let m := s.max' (Finset.card_pos.mp (h ▸ by decide))
    decide (s.erase m ∈ (req m).2.2)
  else false
def edge (u v w : Vertex) := edgeOf {u.serial,v.serial,w.serial}
theorem edgeLate {n i j : ℕ} (hi : i < n) (hj : j < n) (ne : i ≠ j) :
    edgeOf {n,i,j} = decide ({i,j} ∈ (req n).2.2) := by
  classical
  let s : Finset ℕ := {n,i,j}
  have size : s.card = 3 := by simp [s,ne,hi.ne',hj.ne']
  have maxEq (h : s.Nonempty) : s.max' h = n := by
    apply le_antisymm _ (Finset.le_max' _ _ (by simp [s]))
    apply Finset.max'_le
    intro x hx
    simp only [s,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> omega
  change edgeOf s = _
  have absent : n ∉ ({i,j} : Finset ℕ) := by simp [hi.ne',hj.ne']
  simp [edgeOf,size,maxEq,s,Finset.erase_eq_of_notMem absent]

theorem extend (L U : Finset Vertex) (sep : ∀ l ∈ L, ∀ u ∈ U, l < u)
    (edges : Finset (Finset Vertex)) :
    ∃ z : Vertex, (∀ l ∈ L, l < z) ∧ (∀ u ∈ U, z < u) ∧
      ∀ x ∈ L ∪ U, ∀ y ∈ L ∪ U, x ≠ y → edge z x y = decide ({x,y} ∈ edges) := by
  classical
  let V := L ∪ U
  obtain ⟨a,ha,au⟩ := Order.exists_between_finsets (L.image position) (U.image position)
    (by rintro _ h _ hh; obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hh; exact sep l hl u hu)
  obtain ⟨b,ab,bu⟩ := Order.exists_between_finsets {a} (U.image position) (by simpa using au)
  have ab' : a < b := ab _ (by simp)
  let R : Request := (a,b,edges.image (fun s => s.map serialMap))
  obtain ⟨n,hn,hreq⟩ := requestsLate R (V.sup Vertex.serial)
  have q := (loc_conditions n).1
  simp [lower,upper,hreq,R,ab'] at q
  refine ⟨⟨n⟩,fun l hl => (ha _ (Finset.mem_image_of_mem _ hl)).trans q.1,
    fun u hu => q.2.trans (bu _ (Finset.mem_image_of_mem _ hu)),?_⟩
  intro x hx y hy ne
  have sm (w : Vertex) (hw : w ∈ V) : w.serial < n := (Finset.le_sup hw).trans_lt hn
  rw [edge,edgeLate (sm x hx) (sm y hy) (fun e => ne (serialMap.injective e)),hreq]
  have iff : {x.serial,y.serial} ∈ R.2.2 ↔ {x,y} ∈ edges := by
    change {x.serial,y.serial} ∈ edges.image (fun s => s.map serialMap) ↔ _
    rw [show ({x.serial,y.serial} : Finset ℕ) = ({x,y} : Finset Vertex).map serialMap by simp [serialMap]]
    constructor
    · intro h
      obtain ⟨s,hs,eq⟩ := Finset.mem_image.mp h
      exact (Finset.map_injective serialMap eq) ▸ hs
    · exact fun h => Finset.mem_image_of_mem _ h
  exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using iff)
theorem edgeSwap (x y z : Vertex) : edge x y z = edge y x z := by
  simp only [edge,Finset.insert_comm x.serial y.serial]
theorem edgeLast (x y z : Vertex) : edge x y z = edge x z y := by
  simp only [edge,Finset.pair_comm y.serial z.serial]
theorem edgeRepeat (x y : Vertex) : edge x x y = false := by
  by_cases e : x.serial = y.serial
  · simp [edge,edgeOf,e]
  · simp [edge,edgeOf,e]
theorem extendColor (L U : Finset Vertex) (sep : ∀ l ∈ L, ∀ u ∈ U, l < u)
    (c : Vertex → Vertex → Bool) (symm : ∀ x y, c x y = c y x) (ir : ∀ x, c x x = false) :
    ∃ z : Vertex, (∀ l ∈ L, l < z) ∧ (∀ u ∈ U, z < u) ∧
      ∀ x ∈ L ∪ U, ∀ y ∈ L ∪ U, edge z x y = c x y := by
  classical
  let V := L ∪ U
  let tuples := (V ×ˢ V).filter (fun p => c p.1 p.2 = true)
  let E := tuples.image (fun p => ({p.1,p.2} : Finset Vertex))
  obtain ⟨z,lo,hi,pat⟩ := extend L U sep E
  refine ⟨z,lo,hi,?_⟩
  intro x hx y hy
  by_cases eq : x = y
  · subst y; rw [ir,edgeSwap z x x,edgeLast x z x,edgeRepeat]
  rw [pat _ hx _ hy eq]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,mem,sets⟩ := Finset.mem_image.mp h
    have ok := (Finset.mem_filter.mp mem).2
    have ha : a ∈ ({x,y} : Finset Vertex) := sets ▸ (by simp : a ∈ ({a,b} : Finset Vertex))
    have hb : b ∈ ({x,y} : Finset Vertex) := sets ▸ (by simp : b ∈ ({a,b} : Finset Vertex))
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · simp [ir] at ok
    · exact ok
    · exact (symm _ _).trans ok
    · simp [ir] at ok
  · exact fun h => Finset.mem_image.mpr ⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,h⟩,rfl⟩
instance : NoMaxOrder Vertex where
  exists_gt x := by
    obtain ⟨z,h,_,_⟩ := extend {x} ∅ (by simp) ∅
    exact ⟨z,h _ (by simp)⟩
open Set Function Order

def Good (s : Finset (Vertex × Vertex)) : Prop :=
  (∀ p ∈ s, ∀ q ∈ s, cmp p.1 q.1 = cmp p.2 q.2) ∧
    ∀ p ∈ s, ∀ q ∈ s, ∀ r ∈ s, edge p.1 q.1 r.1 = edge p.2 q.2 r.2
abbrev Partial := {s : Finset (Vertex × Vertex) // Good s}
theorem reverseGood {s : Finset (Vertex × Vertex)} (h : Good s) :
    Good (s.map (Equiv.prodComm Vertex Vertex).toEmbedding) := by
  constructor
  · simp only [Finset.forall_mem_map]
    exact fun p hp q hq => (h.1 p hp q hq).symm
  · simp only [Finset.forall_mem_map]
    exact fun p hp q hq r hr => (h.2 p hp q hq r hr).symm
theorem insertGood (f : Partial) (a b : Vertex)
    (ordered : ∀ p ∈ f.val, cmp p.1 a = cmp p.2 b)
    (newEdge : ∀ p q, p ∈ f.val → q ∈ f.val → edge a p.1 q.1 = edge b p.2 q.2) :
    Good (insert (a,b) f.val) := by
  constructor
  · intro p hp q hq
    rcases Finset.mem_insert.mp hp with rfl|hp <;> rcases Finset.mem_insert.mp hq with rfl|hq
    · simp
    · exact (cmp_swap _ _).symm.trans ((congrArg Ordering.swap (ordered _ hq)).trans (cmp_swap _ _))
    · exact ordered _ hp
    · exact f.property.1 _ hp _ hq
  · intro p hp q hq r hr
    rcases Finset.mem_insert.mp hp with rfl|hp <;> rcases Finset.mem_insert.mp hq with rfl|hq <;>
      rcases Finset.mem_insert.mp hr with rfl|hr
    · simp [edgeRepeat]
    · simp [edgeRepeat]
    · simp only [edgeLast a _ a,edgeLast b _ b,edgeRepeat]
    · exact newEdge q r hq hr
    · simp only [edgeSwap _ a a,edgeSwap _ b b,edgeLast a _ a,edgeLast b _ b,edgeRepeat]
    · rw [edgeSwap p.1 a,edgeSwap p.2 b]; exact newEdge p r hp hr
    · rw [edgeLast p.1 q.1 a,edgeSwap p.1 a,edgeLast p.2 q.2 b,edgeSwap p.2 b]
      exact newEdge p q hp hq
    · exact f.property.2 _ hp _ hq _ hr
theorem partialForth (f : Partial) (a : Vertex) :
    ∃ (s : Partial), f ≤ s ∧ ∃ b, (a,b) ∈ s.val := by
  classical
  by_cases found : ∃ b, (a,b) ∈ f.val
  · exact ⟨f,le_rfl,found⟩
  have fresh (p : Vertex × Vertex) (hp : p ∈ f.val) : p.1 ≠ a := fun h => found ⟨p.2,h ▸ hp⟩
  let L := (f.val.filter (fun p => p.1 < a)).image Prod.snd
  let U := (f.val.filter (fun p => a < p.1)).image Prod.snd
  have lh (p : Vertex × Vertex) (hp : p ∈ f.val) (lt : p.1 < a) : p.2 ∈ L :=
    Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,lt⟩,rfl⟩
  have uh (p : Vertex × Vertex) (hp : p ∈ f.val) (lt : a < p.1) : p.2 ∈ U :=
    Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,lt⟩,rfl⟩
  have sep : ∀ x ∈ L, ∀ y ∈ U, x < y := by
    rintro _ hx _ hy
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hp,pa⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq,aq⟩ := Finset.mem_filter.mp hq
    exact (lt_iff_lt_of_cmp_eq_cmp (f.property.1 _ hp _ hq)).mp (pa.trans aq)
  let back (y : Vertex) := if h : ∃ v, (v,y) ∈ f.val then h.choose else a
  have read (p : Vertex × Vertex) (hp : p ∈ f.val) : back p.2 = p.1 := by
    have e : ∃ v, (v,p.2) ∈ f.val := ⟨p.1,hp⟩
    simp only [back,e,dite_eq_left]
    exact (eq_iff_eq_of_cmp_eq_cmp (f.property.1 (e.choose,p.2) e.choose_spec p hp)).mpr rfl
  let c (u v : Vertex) := edge a (back u) (back v)
  obtain ⟨b,lo,hi,pat⟩ := extendColor L U sep c (fun u v => edgeLast _ _ _)
    (fun u => (edgeSwap _ _ _).trans ((edgeLast _ _ _).trans (edgeRepeat _ _)))
  have ordered (p : Vertex × Vertex) (hp : p ∈ f.val) : cmp p.1 a = cmp p.2 b := by
    rcases lt_or_gt_of_ne (fresh p hp) with lt|gt
    · exact ((cmp_eq_lt_iff _ _).mpr lt).trans ((cmp_eq_lt_iff _ _).mpr (lo _ (lh _ hp lt))).symm
    · exact ((cmp_eq_gt_iff _ _).mpr gt).trans ((cmp_eq_gt_iff _ _).mpr (hi _ (uh _ hp gt))).symm
  have inUnion (p : Vertex × Vertex) (hp : p ∈ f.val) : p.2 ∈ L ∪ U := by
    rcases lt_or_gt_of_ne (fresh p hp) with lt|gt
    · exact Finset.mem_union_left _ (lh p hp lt)
    · exact Finset.mem_union_right _ (uh p hp gt)
  have newEdge (p q : Vertex × Vertex) (hp : p ∈ f.val) (hq : q ∈ f.val) :
      edge a p.1 q.1 = edge b p.2 q.2 := by
    rw [pat _ (inUnion p hp) _ (inUnion q hq)]
    simp [c,read _ hp,read _ hq]
  let s := insert (a,b) f.val
  have ok := insertGood f a b ordered newEdge
  exact ⟨⟨s,ok⟩,Finset.subset_insert _ _,b,Finset.mem_insert_self ..⟩
def leftDense (a : Vertex) : Cofinal Partial :=
  ⟨{s | ∃ b, (a,b) ∈ s.val},fun s => by
    obtain ⟨t,le,b,mem⟩ := partialForth s a
    exact ⟨t,⟨b,mem⟩,le⟩⟩
def rightDense (b : Vertex) : Cofinal Partial :=
  ⟨{s | ∃ a, (a,b) ∈ s.val},fun s => by
    let rev := (Equiv.prodComm Vertex Vertex).toEmbedding
    obtain ⟨t,le,a,mem⟩ := partialForth ⟨s.val.map rev,reverseGood s.property⟩ b
    refine ⟨⟨t.val.map rev,reverseGood t.property⟩,⟨a,Finset.mem_map.mpr ⟨_,mem,rfl⟩⟩,?_⟩
    exact fun p hp => Finset.mem_map.mpr ⟨(p.2,p.1),le (Finset.mem_map.mpr ⟨p,hp,rfl⟩),rfl⟩⟩

theorem extendPartial (s : Partial) : ∃ f : Vertex ≃o Vertex,
    (∀ a b c, edge (f a) (f b) (f c) = edge a b c) ∧ ∀ p ∈ s.val, f p.1 = p.2 := by
  classical
  let _ := Encodable.ofCountable Vertex
  let sets : Vertex ⊕ Vertex → Cofinal Partial := Sum.elim leftDense rightDense
  let I := idealOfCofinals s sets
  have ff (a : Vertex) : ∃ b, ∃ p ∈ I, (a,b) ∈ p.val := by
    obtain ⟨t,⟨b,mem⟩,hi⟩ := cofinal_meets_idealOfCofinals s sets (Sum.inl a)
    exact ⟨b,t,hi,mem⟩
  have bb (b : Vertex) : ∃ a, ∃ p ∈ I, (a,b) ∈ p.val := by
    obtain ⟨t,⟨a,mem⟩,hi⟩ := cofinal_meets_idealOfCofinals s sets (Sum.inr b)
    exact ⟨a,t,hi,mem⟩
  choose F fd using ff
  choose B bd using bb
  let f := OrderIso.ofCmpEqCmp F B (fun a b => by
    obtain ⟨p,hp,pa⟩ := fd a
    obtain ⟨q,hq,qb⟩ := bd b
    obtain ⟨t,_,pt,qt⟩ := I.directed _ hp _ hq
    exact t.property.1 _ (pt pa) _ (qt qb))
  refine ⟨f,?_,?_⟩
  · intro a b c
    obtain ⟨p,hp,pa⟩ := fd a
    obtain ⟨q,hq,qb⟩ := fd b
    obtain ⟨r,hr,rc⟩ := fd c
    obtain ⟨t,ht,pt,qt⟩ := I.directed _ hp _ hq
    obtain ⟨u,_,tu,ru⟩ := I.directed _ ht _ hr
    exact (u.property.2 _ (tu (pt pa)) _ (tu (qt qb)) _ (ru rc)).symm
  · intro a ha
    obtain ⟨p,hp,pa⟩ := fd a.1
    obtain ⟨t,_,pt,st⟩ := I.directed _ hp _ (mem_idealOfCofinals s sets)
    exact (eq_iff_eq_of_cmp_eq_cmp (t.property.1 _ (pt pa) a (st ha))).mp rfl
open TripleCanon

def pair4 : Fin 6 → Pair (Fin 4) :=
  ![⟨0,1,by decide⟩,⟨0,2,by decide⟩,⟨0,3,by decide⟩,⟨1,2,by decide⟩,⟨1,3,by decide⟩,⟨2,3,by decide⟩]
theorem allPairs (p : Pair (Fin 4)) : ∃ i, pair4 i = p := by
  rcases p with ⟨a,b,h⟩
  fin_cases a <;> fin_cases b <;> first | contradiction | decide +revert
abbrev Bits := Fin 4 → Bool
def evaluate (bits : Bits) (i j k : Fin 4) : Bool :=
  if i = j ∨ i = k ∨ j = k then false
  else if i ≠ 3 ∧ j ≠ 3 ∧ k ≠ 3 then bits 0
  else if i ≠ 2 ∧ j ≠ 2 ∧ k ≠ 2 then bits 1
  else if i ≠ 1 ∧ j ≠ 1 ∧ k ≠ 1 then bits 2
  else bits 3
def encodeBits (f : Fin 4 ↪o Vertex) : Bits :=
  ![edge (f 0) (f 1) (f 2),edge (f 0) (f 1) (f 3),edge (f 0) (f 2) (f 3),edge (f 1) (f 2) (f 3)]
set_option maxHeartbeats 1000000 in
theorem evalPull (f : Fin 4 ↪o Vertex) (i j k : Fin 4) :
    edge (f i) (f j) (f k) = evaluate (encodeBits f) i j k := by
  have rep (x y : Vertex) : edge x y y = false := by rw [edgeSwap x y y,edgeLast y x y,edgeRepeat]
  have rep' (x y : Vertex) : edge x y x = false := by rw [edgeLast,edgeRepeat]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [evaluate,encodeBits,edgeRepeat,rep,rep'] <;>
    apply congrArg edgeOf <;> ext z <;>
    simp only [Finset.mem_insert,Finset.mem_singleton] <;> tauto
def used (p q : Fin 6) (i : Fin 4) :=
  i = (pair4 p).lo ∨ i = (pair4 p).hi ∨ i = (pair4 q).lo ∨ i = (pair4 q).hi
def Packed (p q : Fin 6) := ∀ i j : Fin 4, i < j → used p q j → used p q i
instance (p q : Fin 6) (i : Fin 4) : Decidable (used p q i) := by unfold used; infer_instance
instance (p q : Fin 6) : Decidable (Packed p q) := by unfold Packed; infer_instance
def pairIds (c : Nat) : Fin 6 × Fin 6 :=
  if c = 0 then (0,0) else if c < 3 then (0,1) else if c < 5 then (1,3)
  else if c < 7 then (0,3) else if c < 23 then (0,5)
  else if c < 39 then (1,4) else (2,3)
def decoded (c : Nat) : Bits := fun i =>
  if c = 0 then false
  else if c < 7 then (c-1).testBit 0
  else ((c-7)%16).testBit i.val

def CorrectDecoder (p q : Fin 6) (v : Bits) :=
    let c := code (evaluate v) (pair4 p) (pair4 q)
    ((p,q) = pairIds c ∨ (q,p) = pairIds c) ∧
    ∀ i j k, used p q i → used p q j → used p q k →
      evaluate v i j k = evaluate (decoded c) i j k
/-- Recovering coordinates and all induced triples from the numeric diagram type. -/
theorem unpackFixed : ∀ (p q : Fin 6) (a b d e : Bool), let v : Bits := ![a,b,d,e]; Packed p q →
    CorrectDecoder p q v := by
  unfold CorrectDecoder
  set_option maxRecDepth 32768 in
  set_option maxHeartbeats 0 in
  decide +kernel
theorem unpack : ∀ (p q : Fin 6) (v : Bits), Packed p q →
    CorrectDecoder p q v := by
  intro p q v
  have eq : v = ![v 0,v 1,v 2,v 3] := by funext i; fin_cases i <;> rfl
  exact eq.symm ▸ unpackFixed p q (v 0) (v 1) (v 2) (v 3)
def endpoints (p q : Pair Vertex) : Finset Vertex := {p.lo,p.hi,q.lo,q.hi}

theorem addTail (U : Finset Vertex) (hn : U.card ≤ 4) :
    ∃ V : Finset Vertex, V.card = 4 ∧ U ⊆ V ∧
      ∀ x ∈ V, ∀ y ∈ U, x ≤ y → x ∈ U := by
  classical
  have aux (d : ℕ) : ∃ V : Finset Vertex, V.card = U.card+d ∧ U ⊆ V ∧
      ∀ x ∈ V, ∀ y ∈ U, x ≤ y → x ∈ U := by
    induction d with
    | zero => exact ⟨U,by simp,Finset.Subset.rfl,fun _ hx _ _ _ => hx⟩
    | succ d ih =>
      obtain ⟨V,sz,uv,low⟩ := ih
      have fresh : ∃ b : Vertex, ∀ x ∈ V, x < b := by
        by_cases h : V.Nonempty
        · obtain ⟨b,hb⟩ := exists_gt (V.max' h)
          exact ⟨b,fun x hx => (Finset.le_max' _ _ hx).trans_lt hb⟩
        · simp [Finset.not_nonempty_iff_eq_empty.mp h]
      obtain ⟨b,hb⟩ := fresh
      have out : b ∉ V := fun e => lt_irrefl _ (hb _ e)
      refine ⟨insert b V,by rw [Finset.card_insert_of_notMem out,sz]; omega,uv.trans (Finset.subset_insert ..),?_⟩
      intro x hx y hy le
      rcases Finset.mem_insert.mp hx with rfl|h
      · exact (not_lt_of_ge le (hb y (uv hy))).elim
      · exact low _ h _ hy le
  obtain ⟨V,sz,uv,lo⟩ := aux (4-U.card)
  exact ⟨V,by omega,uv,lo⟩
theorem represent (p q : Pair Vertex) :
    ∃ (f : Fin 4 ↪o Vertex) (i j : Fin 6), Packed i j ∧
      (pair4 i).map f = p ∧ (pair4 j).map f = q := by
  let U := endpoints p q
  have pu : p.lo ∈ U ∧ p.hi ∈ U ∧ q.lo ∈ U ∧ q.hi ∈ U := by simp [U,endpoints]
  have cnt : U.card ≤ 4 := by
    have a := Finset.card_insert_le p.lo ({p.hi,q.lo,q.hi} : Finset Vertex)
    have b := Finset.card_insert_le p.hi ({q.lo,q.hi} : Finset Vertex)
    have c := Finset.card_insert_le q.lo ({q.hi} : Finset Vertex)
    simp only [Finset.card_singleton] at c
    dsimp [U,endpoints]; omega
  obtain ⟨V,size,uv,low⟩ := addTail U cnt
  let e := V.orderIsoOfFin size
  let f := V.orderEmbOfFin size
  let point (x : Vertex) (hx : x ∈ U) := e.symm ⟨x,uv hx⟩
  have reads (x hx) : f (point x hx) = x := congrArg Subtype.val (e.apply_symm_apply ⟨x,uv hx⟩)
  let P : Pair (Fin 4) := ⟨point p.lo pu.1,point p.hi pu.2.1,
    f.lt_iff_lt.mp (by rw [reads p.lo pu.1,reads p.hi pu.2.1]; exact p.valid)⟩
  let Q : Pair (Fin 4) := ⟨point q.lo pu.2.2.1,point q.hi pu.2.2.2,
    f.lt_iff_lt.mp (by rw [reads q.lo pu.2.2.1,reads q.hi pu.2.2.2]; exact q.valid)⟩
  obtain ⟨i,pi⟩ := allPairs P
  obtain ⟨j,qj⟩ := allPairs Q
  have key (k : Fin 4) : used i j k ↔ f k ∈ U := by
    have each (z hz) : k = point z hz ↔ f k = z := by rw [← f.injective.eq_iff,reads z hz]
    simp only [used,pi,qj,P,Q,U,endpoints,Finset.mem_insert,Finset.mem_singleton,each]
  refine ⟨f,i,j,?_,?_,?_⟩
  · exact fun x y xy hy => (key x).mpr (low _ (e x).property _ ((key y).mp hy) (f.monotone xy.le))
  · rw [pi]
    exact Pair.mk.injEq .. |>.mpr ⟨reads p.lo pu.1,reads p.hi pu.2.1⟩
  · rw [qj]
    exact Pair.mk.injEq .. |>.mpr ⟨reads q.lo pu.2.2.1,reads q.hi pu.2.2.2⟩

theorem cloneAge : CloneAge edge := by
  classical
  intro F x outside n
  induction n with
  | zero =>
    exact fun pat => ⟨OrderEmbedding.ofStrictMono Fin.elim0 (fun i => i.elim0),fun i => i.elim0,fun i => i.elim0⟩
  | succ n ih =>
    intro pat
    obtain ⟨f,types,old⟩ := ih (fun i j k => pat i.castSucc j.castSucc k.castSucc)
    let L := (F.filter (· < x)) ∪ Finset.univ.image f
    let U := F.filter (x < ·)
    have inL (i : Fin n) : f i ∈ L := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have inLU (z) (hz : z ∈ F) : z ∈ L ∪ U := by
      have ne : z ≠ x := fun e => outside (e ▸ hz)
      rcases lt_or_gt_of_ne ne with h|h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,h⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,h⟩)
    have sep : ∀ a ∈ L, ∀ b ∈ U, a < b := by
      intro a ha b hb
      obtain ⟨hb,xb⟩ := Finset.mem_filter.mp hb
      rcases Finset.mem_union.mp ha with h|h
      · exact (Finset.mem_filter.mp h).2.trans xb
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
        exact ((types i).2.1 b hb).2.mp xb
    let both (i j : Fin n) := if i < j then pat i.castSucc j.castSucc (Fin.last n)
      else if j < i then pat j.castSucc i.castSucc (Fin.last n) else false
    have bs (i j) : both i j = both j i := by
      rcases lt_trichotomy i j with h|h|h <;> simp_all [both,lt_asymm]
    let c (a b : Vertex) : Bool :=
      if a ∈ F ∧ b ∈ F then edge x a b else
        decide (∃ i j, f i = a ∧ f j = b ∧ both i j = true)
    have cs (a b) : c a b = c b a := by
      by_cases h : a ∈ F ∧ b ∈ F
      · simp [c,h,edgeLast x a b]
      · have h' : ¬(b ∈ F ∧ a ∈ F) := fun e => h e.symm
        simp only [c,h,h',ite_false]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        exact ⟨fun ⟨i,j,fi,fj,ok⟩ => ⟨j,i,fj,fi,bs i j ▸ ok⟩,
          fun ⟨i,j,fi,fj,ok⟩ => ⟨j,i,fj,fi,bs i j ▸ ok⟩⟩
    have ci (a) : c a a = false := by
      by_cases h : a ∈ F
      · simp only [c,h,and_self,ite_true]
        rw [edgeSwap x a a,edgeLast a x a,edgeRepeat]
      · simp only [c,h,false_and,ite_false,decide_eq_false_iff_not]
        rintro ⟨i,j,eq,eq',b⟩
        obtain rfl := f.injective (eq.trans eq'.symm)
        simp [both] at b
    obtain ⟨y,lo,hi,hit⟩ := extendColor L U sep c cs ci
    have base (z) (hz : z ∈ F) : (z < x ↔ z < y) ∧ (x < z ↔ y < z) := by
      have ne : z ≠ x := fun e => outside (e ▸ hz)
      rcases lt_or_gt_of_ne ne with a|a
      · have zy := lo z (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,a⟩))
        simp [a,zy,a.not_gt,zy.not_gt]
      · have yz := hi z (Finset.mem_filter.mpr ⟨hz,a⟩)
        simp [a,yz,a.not_gt,yz.not_gt]
    have fy (i : Fin n) : f i < y := lo _ (inL i)
    let fn : Fin (n+1) → Vertex := Fin.snoc f y
    have mono : StrictMono fn := by
      intro i j h
      obtain ⟨i,rfl⟩ := Fin.exists_castSucc_eq.mpr (Fin.ne_last_of_lt h)
      rcases j.eq_castSucc_or_eq_last with ⟨j,rfl⟩ | rfl
      · simpa [fn] using f.strictMono (Fin.castSucc_lt_castSucc_iff.mp h)
      · simpa [fn] using fy i
    let f' := OrderEmbedding.ofStrictMono fn mono
    have oldAt (i : Fin n) : f' i.castSucc = f i := by
      change Fin.snoc (α := fun _ : Fin (n+1) => Vertex) (fun t => f t) y i.castSucc = f i
      exact Fin.snoc_castSucc _ _ _
    have newAt : f' (Fin.last n) = y := by
      change Fin.snoc (α := fun _ : Fin (n+1) => Vertex) (fun t => f t) y (Fin.last n) = y
      exact Fin.snoc_last _ _
    refine ⟨f',?_,?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [newAt]
        refine ⟨?_,base,?_⟩
        · intro hy
          have h := base y hy
          have ne : y ≠ x := fun e => outside (e ▸ hy)
          rcases lt_or_gt_of_ne ne with lt|lt
          · exact lt_irrefl _ (h.1.mp lt)
          · exact lt_irrefl _ (h.2.mp lt)
        · intro a ha b hb
          rw [hit a (inLU _ ha) b (inLU _ hb)]
          simp [c,ha,hb]
      · simpa only [oldAt] using types j
    · intro i j k ij jk
      obtain ⟨i,rfl⟩ := Fin.exists_castSucc_eq.mpr (Fin.ne_last_of_lt ij)
      obtain ⟨j,rfl⟩ := Fin.exists_castSucc_eq.mpr (Fin.ne_last_of_lt jk)
      have lt := Fin.castSucc_lt_castSucc_iff.mp ij
      rcases k.eq_castSucc_or_eq_last with ⟨k,rfl⟩ | rfl
      · simpa only [oldAt] using old i j k lt (Fin.castSucc_lt_castSucc_iff.mp jk)
      · rw [oldAt,oldAt,newAt,edgeLast _ _ y,edgeSwap _ y,hit _ (Finset.mem_union_left _ (inL i))
          _ (Finset.mem_union_left _ (inL j))]
        simp only [c,(types i).1,false_and,ite_false,f.injective.eq_iff,exists_eq_left',
          both,lt,ite_true,decide_eq_true_eq]
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_eq]
        constructor
        · rintro ⟨_,_,rfl,rfl,h⟩; simpa [lt] using h
        · exact fun h => ⟨i,j,rfl,rfl,by simpa [lt] using h⟩

theorem oneHomogeneous : OneHomogeneous edge := by
  classical
  intro F x y xf yf same
  let pairs := F.image (fun z => (z,z))
  let s := insert (x,y) pairs
  have eqCmp (t) (ht : t ∈ F) : cmp t x = cmp t y := by
    rcases lt_or_gt_of_ne (fun e : t = x => xf (e ▸ ht)) with a|a
    · exact ((cmp_eq_lt_iff ..).mpr a).trans ((cmp_eq_lt_iff ..).mpr ((same.1 t ht).1.mp a)).symm
    · exact ((cmp_eq_gt_iff ..).mpr a).trans ((cmp_eq_gt_iff ..).mpr ((same.1 t ht).2.mp a)).symm
  have base : Good pairs := by simp [Good,pairs]
  have ok : Good s := by
    apply insertGood ⟨pairs,base⟩ x y
    · intro p hp
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
      exact eqCmp u hu
    · intro p q hp hq
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hq
      exact same.2 u hu v hv
  obtain ⟨f,pres,agrees⟩ := extendPartial ⟨s,ok⟩
  exact ⟨⟨f,pres⟩,fun p hp => agrees (p,p) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp)),
    agrees (x,y) (Finset.mem_insert_self ..)⟩
theorem realizesFive : RealizesFive edge := by
  intro mask
  obtain ⟨f,_,pat⟩ := cloneAge ∅ default (by simp) 5 (sampleGraph mask)
  refine ⟨f,?_⟩
  let P (a b c : Fin 5) := edge (f a) (f b) (f c) = sampleGraph mask a b c
  have s12 (a b c : Fin 5) : sampleGraph mask a b c = sampleGraph mask b a c := by
    simp [sampleGraph,or_comm,or_left_comm,or_assoc,eq_comm,min_comm,min_left_comm,min_assoc,
      max_comm,max_left_comm,max_assoc,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]
  have s23 (a b c : Fin 5) : sampleGraph mask a b c = sampleGraph mask a c b := by
    simp [sampleGraph,or_comm,or_left_comm,or_assoc,eq_comm,min_comm,min_left_comm,min_assoc,
      max_comm,max_left_comm,max_assoc,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]
  have left {a b c} (h : P a b c) : P b a c :=
    (edgeSwap _ _ _).trans (h.trans (s12 _ _ _))
  have right {a b c} (h : P a b c) : P a c b :=
    (edgeLast _ _ _).trans (h.trans (s23 _ _ _))
  have rep (i j) : P i i j := by simp [P,edgeRepeat,sampleGraph]
  have ordered (i j k) (ij : i < j) : P i j k := by
    rcases lt_trichotomy j k with a|a|a
    · exact pat i j k ij a
    · subst k; exact left (right (rep j i))
    · rcases lt_trichotomy i k with b|b|b
      · exact right (pat i k j b a)
      · subst k; exact right (rep i j)
      · exact right (left (pat k i j b ij))
  intro i j k
  rcases lt_trichotomy i j with h|h|h
  · exact ordered i j k h
  · subst j; exact rep i k
  · exact left (ordered j i k h)

theorem pairHomogeneous : PairHomogeneous edge := by
  classical
  intro p q p' q' eq
  obtain ⟨f,i,j,pack,pi,qj⟩ := represent p q
  obtain ⟨g,l,m,pack',pl,qm⟩ := represent p' q'
  let v := encodeBits f
  let w := encodeBits g
  let c := code (evaluate v) (pair4 i) (pair4 j)
  have cf : code edge p q = c := by
    simpa only [pi,qj] using mapCode _ _ f (evalPull f) (pair4 i) (pair4 j)
  have cg : code edge p' q' = code (evaluate w) (pair4 l) (pair4 m) := by
    simpa only [pl,qm] using mapCode _ _ g (evalPull g) (pair4 l) (pair4 m)
  have cc : c = code (evaluate w) (pair4 l) (pair4 m) := cf.symm.trans (eq.trans cg)
  obtain ⟨labels,edges⟩ := unpack i j v pack
  obtain ⟨labels',edges'⟩ := unpack l m w pack'
  change (i,j) = pairIds c ∨ (j,i) = pairIds c at labels
  rw [←cc] at labels' edges'
  have aligned : (i = l ∧ j = m) ∨ (i = m ∧ j = l) := by
    rcases labels with a|a <;> rcases labels' with b|b
    · exact Or.inl (Prod.mk.inj (a.trans b.symm))
    · exact Or.inr (Prod.mk.inj (a.trans b.symm))
    · exact Or.inr (Prod.mk.inj (a.trans b.symm)).symm
    · exact Or.inl (Prod.mk.inj (a.trans b.symm)).symm
  have same (t : Fin 4) : used i j t ↔ used l m t := by
    rcases aligned with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [used,or_assoc,or_left_comm,or_comm]
  let s := (Finset.univ.filter (used i j)).image (fun t => (f t,g t))
  have good : Good s := by
    constructor
    · intro a ha b hb
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hb
      exact (f.strictMono.cmp_map_eq _ _).trans (g.strictMono.cmp_map_eq _ _).symm
    · intro a ha b hb d hd
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hd
      have h₁ := (Finset.mem_filter.mp hu).2
      have h₂ := (Finset.mem_filter.mp hz).2
      have h₃ := (Finset.mem_filter.mp hk).2
      exact (evalPull f u z k).trans ((edges u z k h₁ h₂ h₃).trans
        ((edges' u z k ((same _).mp h₁) ((same _).mp h₂) ((same _).mp h₃)).symm.trans (evalPull g u z k).symm))
  obtain ⟨aut,pres,acts⟩ := extendPartial ⟨s,good⟩
  have act (t : Fin 4) (ht : used i j t) : aut (f t) = g t :=
    acts _ (Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩,rfl⟩)
  have hit (z : Fin 6) (hz : z = i ∨ z = j) :
      ((pair4 z).map f).map aut.toOrderEmbedding = (pair4 z).map g := by
    cases h : pair4 z with
    | mk a b valid =>
      apply (Pair.mk.injEq ..).mpr
      constructor <;> apply act <;> rcases hz with rfl|rfl <;> simp [used,h]
  refine ⟨aut,pres,?_⟩
  rw [←pi,←qj,←pl,←qm]
  rcases aligned with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl ⟨hit _ (Or.inl rfl),hit _ (Or.inr rfl)⟩
  · exact Or.inr ⟨hit _ (Or.inl rfl),hit _ (Or.inr rfl)⟩

/-- All host data for the ordered triple-system permutation model are constructed. -/
theorem concreteSeparation : Separation edge :=
  simultaneousSeparation edge realizesFive pairHomogeneous cloneAge oneHomogeneous
end GenericTripleWitness
end PublicTripleWitness
