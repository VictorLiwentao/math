module

public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Combinatorics.Hindman
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Finset.SymmDiff

@[expose] public section
noncomputable section
namespace BooleanSunflowers

section
namespace SunflowerHindman
open Equiv Function
abbrev Point := ℕ × ℕ
abbrev Atom := ℕ × Point
abbrev RowGroup := ℕ → Perm Point

def diag (p : Perm ℕ) : Perm Point := p.prodCongr p
def Low (m : ℕ) (p : Perm ℕ) := ∀ i < m, p i = i
def Nom (g : Perm Point) := ∃ m, ∀ p : Perm ℕ, Low m p → Commute g (diag p)

theorem lowMono {i j p} (le : i ≤ j) (h : Low j p) : Low i p := fun k hk => h k (hk.trans_le le)

def nominal : Subgroup (Perm Point) where
  carrier := Nom
  one_mem' := ⟨0,fun _ _ => Commute.one_left _⟩
  mul_mem' := by
    rintro g h ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨max a b,fun p hp => (ha p (lowMono (le_max_left ..) hp)).mul_left
      (hb p (lowMono (le_max_right ..) hp))⟩
  inv_mem' := by
    rintro g ⟨a,h⟩
    exact ⟨a,fun p hp => (h p hp).inv_left⟩

def Ground (g : RowGroup) := ∀ r, g r ∈ nominal
def Basic (n m : ℕ) (g : RowGroup) :=
  Ground g ∧ ∀ r < n, ∃ p : Perm ℕ, Low m p ∧ g r = diag p

theorem basicMono {i j m k : ℕ} (hi : i ≤ j) (hm : m ≤ k) {g} (hg : Basic j k g) : Basic i m g := by
  refine ⟨hg.1,?_⟩
  intro r hr
  obtain ⟨p,hp,eq⟩ := hg.2 r (hr.trans_le hi)
  exact ⟨p,lowMono hm hp,eq⟩

def baseSubgroup (n m : ℕ) : Subgroup RowGroup where
  carrier := Basic n m
  one_mem' := ⟨fun _ => nominal.one_mem,fun _ _ => ⟨1,fun _ _ => rfl,rfl⟩⟩
  mul_mem' := by
    rintro g h ⟨hg,ag⟩ ⟨hh,ah⟩
    refine ⟨fun r => nominal.mul_mem (hg r) (hh r),?_⟩
    intro r hr
    obtain ⟨p,fp,ep⟩ := ag r hr
    obtain ⟨q,fq,eq⟩ := ah r hr
    exact ⟨p*q,fun i hi => by simp [Perm.mul_apply,fq i hi,fp i hi],by
      change g r * h r = _
      rw [ep,eq]; rfl⟩
  inv_mem' := by
    rintro g ⟨hg,ag⟩
    refine ⟨fun r => nominal.inv_mem (hg r),?_⟩
    intro r hr
    obtain ⟨p,fp,ep⟩ := ag r hr
    exact ⟨p⁻¹,fun i hi => p.injective (by simpa using (fp i hi).symm),by
      change (g r)⁻¹ = _
      rw [ep]; rfl⟩

/-- The directed family of stabilizers is conjugation-invariant in the ground
group. Thus it generates a normal filter of subgroups. -/
theorem normalBasis (n m : ℕ) (h : RowGroup) (ground : Ground h) :
    ∃ k ≥ m, ∀ g, Basic n k g → Basic n m (h⁻¹ * g * h) := by
  classical
  choose bound good using (show ∀ r, Nom (h r) from ground)
  let k := max m ((Finset.range n).sup bound)
  refine ⟨k,le_max_left ..,?_⟩
  intro g hg
  refine ⟨fun r => nominal.mul_mem (nominal.mul_mem (nominal.inv_mem (ground r)) (hg.1 r)) (ground r),?_⟩
  intro r hr
  obtain ⟨p,fp,hp⟩ := hg.2 r hr
  have br : bound r ≤ k := (Finset.le_sup (Finset.mem_range.mpr hr)).trans (le_max_right ..)
  have com := good r p (lowMono br fp)
  refine ⟨p,lowMono (le_max_left ..) fp,?_⟩
  change (h r)⁻¹ * g r * h r = diag p
  rw [hp,mul_assoc,← com.eq,← mul_assoc,inv_mul_cancel,one_mul]

theorem finitelyMoved {g : Perm Point} (u : Finset Point) (fixed : ∀ x ∉ u, g x = x) : g ∈ nominal := by
  obtain ⟨m,hm⟩ := Finset.exists_nat_subset_range (u.image Prod.fst ∪ u.image Prod.snd)
  refine ⟨m,?_⟩
  intro p hp
  have hu (x : Point) (hx : x ∈ u) : diag p x = x := by
    exact Prod.ext (hp _ (Finset.mem_range.mp (hm (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩)))))
      (hp _ (Finset.mem_range.mp (hm (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩)))))
  apply Equiv.ext
  intro x
  change g (diag p x) = diag p (g x)
  by_cases hx : x ∈ u
  · have gx : g x ∈ u := by
      by_contra hh
      have e : g x = x := g.injective (fixed _ hh)
      exact hh (e.symm ▸ hx)
    rw [hu _ hx,hu _ gx]
  · have dx : diag p x ∉ u := fun h => hx (((diag p).injective (hu _ h)) ▸ h)
    rw [fixed _ dx,fixed _ hx]

theorem coordSwap (a b : ℕ) : diag (swap a b) ∈ nominal := by
  refine ⟨max a b + 1,?_⟩
  intro p hp
  have pa := hp a (Nat.lt_succ_of_le (le_max_left ..))
  have pb := hp b (Nat.lt_succ_of_le (le_max_right ..))
  have each (x : ℕ) : swap a b (p x) = p (swap a b x) := by
    by_cases ax : x = a
    · simp [ax,pa,pb]
    by_cases bx : x = b
    · simp [bx,pa,pb]
    have xa : p x ≠ a := fun e => ax (p.injective (e.trans pa.symm))
    have xb : p x ≠ b := fun e => bx (p.injective (e.trans pb.symm))
    simp [swap_apply_of_ne_of_ne,ax,bx,xa,xb]
  exact Equiv.ext (fun x => Prod.ext (each x.1) (each x.2))

theorem atomSwap (a b : Point) : swap a b ∈ nominal := by
  apply finitelyMoved {a,b}
  intro z hz
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hz
  exact swap_apply_of_ne_of_ne hz.1 hz.2

def single (r : ℕ) (f : Perm Point) : RowGroup := fun i => if i = r then f else 1

theorem singleGround {r f} (hf : f ∈ nominal) : Ground (single r f) := by
  intro i
  by_cases h : i = r <;> simp [single,h,hf]

def pointAct (g : RowGroup) : Atom ↪ Atom :=
  ⟨fun a => (a.1,g a.1 a.2),by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    obtain rfl : i = j := congrArg Prod.fst h
    exact Prod.ext rfl ((g i).injective (congrArg Prod.snd h))⟩

theorem finiteTransport (s t : Finset Point) (h : s.card = t.card) :
    ∃ g ∈ nominal, s.map g.toEmbedding = t := by
  classical
  let u := s ∪ t
  let e := s.equivOfCardEq h
  let a (x : s) : u := ⟨x.val,Finset.mem_union_left _ x.property⟩
  let b (x : s) : u := ⟨(e x).val,Finset.mem_union_right _ (e x).property⟩
  have ai : Injective a := fun _ _ h => Subtype.ext (congrArg (fun x : u => x.val) h)
  have bi : Injective b := fun _ _ h => e.injective (Subtype.ext (congrArg (fun x : u => x.val) h))
  obtain ⟨q,hq⟩ := Perm.exists_extending_pair a b ai bi
  let g : Perm Point := q.extendDomain (Equiv.refl u)
  refine ⟨g,finitelyMoved u (fun x hx => Perm.extendDomain_apply_not_subtype _ _ hx),?_⟩
  apply Finset.eq_of_subset_of_card_le _ (by simp [h])
  intro z hz
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hz
  have eq : g x = (e ⟨x,hx⟩).val := by
    have step := Perm.extendDomain_apply_image q (Equiv.refl u) (a ⟨x,hx⟩)
    exact step.trans (congrArg Subtype.val (hq ⟨x,hx⟩))
  exact eq ▸ (e ⟨x,hx⟩).property

end SunflowerHindman
end

section
namespace SunflowerHindman
open Equiv Function Set

def supportedSequence (f : ℕ → Finset Atom) := ∃ n m, ∀ g, Basic n m g → ∀ i, (f i).map (pointAct g) = f i

def square (n m : ℕ) : Finset Atom := Finset.range n ×ˢ (Finset.range m ×ˢ Finset.range m)

theorem freshMove {r : ℕ} {p : Perm Point} {n m : ℕ} (hr : n ≤ r) (hp : p ∈ nominal) :
    Basic n m (single r p) := by
  refine ⟨singleGround hp,?_⟩
  intro i hi
  exact ⟨1,fun _ _ => rfl,by simp [single,ne_of_lt (hi.trans_le hr)]; rfl⟩

theorem axisMove (r n m x y : ℕ) (hx : m ≤ x) (hy : m ≤ y) : Basic n m (single r (diag (swap x y))) := by
  refine ⟨singleGround (coordSwap x y),?_⟩
  intro i hi
  by_cases ir : i = r
  · exact ⟨swap x y,fun a ha => swap_apply_of_ne_of_ne (ne_of_lt (ha.trans_le hx)) (ne_of_lt (ha.trans_le hy)),
      by simp [single,ir]⟩
  · exact ⟨1,fun _ _ => rfl,by simp [single,ir]; rfl⟩

theorem sequenceBounded (f : ℕ → Finset Atom) (h : supportedSequence f) :
    ∃ n m, ∀ i, f i ⊆ square n m := by
  obtain ⟨n,m,stable⟩ := h
  refine ⟨n,m,?_⟩
  rintro i ⟨r,x,y⟩ mem
  obtain ⟨t,ht⟩ := Finset.exists_nat_subset_range
    ((f i).image (fun a => a.2.1) ∪ (f i).image (fun a => a.2.2))
  let z := max m t
  have bounds (a : Atom) (ha : a ∈ f i) : a.2.1 < z ∧ a.2.2 < z :=
    ⟨(Finset.mem_range.mp (ht (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a,ha,rfl⟩)))).trans_le (le_max_right ..),
     (Finset.mem_range.mp (ht (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a,ha,rfl⟩)))).trans_le (le_max_right ..)⟩
  have moved (g : RowGroup) (hg : Basic n m g) : pointAct g (r,x,y) ∈ f i :=
    stable g hg i ▸ Finset.mem_map.mpr ⟨_,mem,rfl⟩
  have rm : r < n := by
    by_contra! hr
    let w := swap (x,y) (z,z)
    have hm := (bounds _ (moved (single r w) (freshMove hr (atomSwap _ _)))).1
    simpa [pointAct,single,w] using hm
  have xm : x < m := by
    by_contra! hx
    have hm := (bounds _ (moved _ (axisMove r n m x z hx (le_max_left ..)))).1
    simpa [pointAct,single,diag] using hm
  have ym : y < m := by
    by_contra! hy
    have hm := (bounds _ (moved _ (axisMove r n m y z hy (le_max_left ..)))).2
    simpa [pointAct,single,diag] using hm
  simpa [square] using And.intro rm (And.intro xm ym)

theorem dedekindFinite : ¬ ∃ f : ℕ → Finset Atom, Injective f ∧ supportedSequence f := by
  rintro ⟨f,inj,supp⟩
  obtain ⟨n,m,small⟩ := sequenceBounded f supp
  apply (Set.infinite_range_of_injective inj)
  exact ((square n m).powerset.finite_toSet).subset (by
    rintro _ ⟨i,rfl⟩
    exact Finset.mem_powerset.mpr (small i))

end SunflowerHindman
end

section
namespace SunflowerHindman
open Equiv Function Set
open scoped symmDiff

def SupportedColor {C : Type*} (c : Finset Atom → C) :=
  ∃ n m, ∀ g, Basic n m g → ∀ s, c (s.map (pointAct g)) = c s

def SupportedFamily (Y : Set (Finset Atom)) :=
  ∃ n m, ∀ g, Basic n m g → ∀ s ∈ Y, s.map (pointAct g) ∈ Y

def liftRow (r : ℕ) (s : Finset Point) : Finset Atom :=
  s.map ⟨fun x => (r,x),fun _ _ h => congrArg Prod.snd h⟩

theorem liftMap (r : ℕ) (s : Finset Point) (g : RowGroup) :
    (liftRow r s).map (pointAct g) = liftRow r (s.map (g r).toEmbedding) := by
  simp only [liftRow,Finset.map_map]
  rfl

def root (a : ℕ) : Finset Point := (Finset.range a).map
  ⟨fun i => (i,i),fun _ _ h => congrArg Prod.fst h⟩

def column (k j : ℕ) : Finset Point := (Finset.range k).map
  ⟨fun i => (i,j),fun _ _ h => congrArg Prod.fst h⟩

theorem inRoot {x y a : ℕ} : (x,y) ∈ root a ↔ x < a ∧ x = y := by
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := Finset.mem_map.mp h
    obtain rfl : i = x := congrArg Prod.fst he
    exact ⟨Finset.mem_range.mp hi,congrArg Prod.snd he⟩
  · rintro ⟨h,rfl⟩
    exact Finset.mem_map.mpr ⟨x,Finset.mem_range.mpr h,rfl⟩

theorem inColumn {x y k j : ℕ} : (x,y) ∈ column k j ↔ x < k ∧ y = j := by
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := Finset.mem_map.mp h
    obtain rfl : i = x := congrArg Prod.fst he
    exact ⟨Finset.mem_range.mp hi,(congrArg Prod.snd he).symm⟩
  · rintro ⟨h,rfl⟩
    exact Finset.mem_map.mpr ⟨x,Finset.mem_range.mpr h,rfl⟩

theorem rootDisjoint (a k j : ℕ) (aj : a ≤ j) : Disjoint (root a) (column k j) := by
  apply Finset.disjoint_left.mpr
  rintro ⟨x,y⟩ h e
  have := inRoot.mp h
  have := inColumn.mp e
  omega

theorem columnsDisjoint {k i j : ℕ} (ne : i ≠ j) : Disjoint (column k i) (column k j) := by
  apply Finset.disjoint_left.mpr
  rintro ⟨x,y⟩ h e
  exact ne ((inColumn.mp h).2.symm.trans (inColumn.mp e).2)

theorem mapRoot (a : ℕ) (p : Perm ℕ) (h : Low a p) :
    (root a).map (diag p).toEmbedding = root a := by
  apply Finset.eq_of_subset_of_card_le _ (by simp)
  intro z hz
  obtain ⟨⟨x,y⟩,mem,rfl⟩ := Finset.mem_map.mp hz
  obtain ⟨hx,rfl⟩ := inRoot.mp mem
  exact inRoot.mpr ⟨by simpa only [h _ hx] using hx,rfl⟩

theorem mapColumn (k j : ℕ) (p : Perm ℕ) (h : Low k p) :
    (column k j).map (diag p).toEmbedding = column k (p j) := by
  apply Finset.eq_of_subset_of_card_le _ (by simp [column])
  intro z hz
  obtain ⟨⟨x,y⟩,mem,rfl⟩ := Finset.mem_map.mp hz
  obtain ⟨hx,rfl⟩ := inColumn.mp mem
  exact inColumn.mpr ⟨by simpa only [h _ hx] using hx,rfl⟩

def family (r a k : ℕ) : Set (Finset Atom) :=
  {s | ∃ j ≥ max a k, s = liftRow r (root a ∪ column k j)}

theorem familySupported (r a k : ℕ) : SupportedFamily (family r a k) := by
  refine ⟨r+1,max a k,?_⟩
  rintro g hg _ ⟨j,hj,rfl⟩
  obtain ⟨p,fp,eq⟩ := hg.2 r (Nat.lt_succ_self _)
  have big : max a k ≤ p j := by
    by_contra! h
    have same := p.injective (fp _ h)
    omega
  refine ⟨p j,big,?_⟩
  rw [liftMap,eq,Finset.map_union,mapRoot _ _ (lowMono (le_max_left ..) fp),
    mapColumn _ _ _ (lowMono (le_max_right ..) fp)]

theorem petalUnique (r a : ℕ) {k i j : ℕ} (hk : 0 < k) (hi : max a k ≤ i)
    (eq : liftRow r (root a ∪ column k i) = liftRow r (root a ∪ column k j)) : i = j := by
  have h : (0,i) ∈ root a ∪ column k i := Finset.mem_union_right _ (inColumn.mpr ⟨hk,rfl⟩)
  have hh : (r,(0,i)) ∈ liftRow r (root a ∪ column k j) := eq ▸ Finset.mem_map.mpr ⟨(0,i),h,rfl⟩
  obtain ⟨x,hx,e⟩ := Finset.mem_map.mp hh
  obtain rfl : x = (0,i) := congrArg Prod.snd e
  rcases Finset.mem_union.mp hx with mem|mem
  · have := (inRoot.mp mem).2
    omega
  · exact (inColumn.mp mem).2

theorem familyInfinite (r a : ℕ) {k : ℕ} (hk : 0 < k) : (family r a k).Infinite := by
  let f (i : ℕ) := liftRow r (root a ∪ column k (max a k+i))
  have inj : Injective f := fun _ _ h => Nat.add_left_cancel (petalUnique _ _ hk (by omega) h)
  exact (Set.infinite_range_of_injective inj).mono (by
    rintro _ ⟨i,rfl⟩
    exact ⟨_,Nat.le_add_right _ _,rfl⟩)

theorem sizeColor {C : Type*} (c : Finset Atom → C) (sc : SupportedColor c) :
    ∃ (r : ℕ) (d : ℕ → C), ∀ s : Finset Point, c (liftRow r s) = d s.card := by
  obtain ⟨r,m,stable⟩ := sc
  refine ⟨r,fun j => c (liftRow r (root j)),?_⟩
  intro s
  obtain ⟨g,ng,eq⟩ := finiteTransport s (root s.card) (by simp [root])
  have h := stable _ (freshMove (r := r) (n := r) (m := m) le_rfl ng) (liftRow r s)
  rw [liftMap,show single r g r = g by simp [single],eq] at h
  exact h.symm

theorem schur {C : Type*} [Finite C] (d : ℕ → C) :
    ∃ (a k : ℕ), 0 < k ∧ d (a+k) = d (2*k) ∧ d (a+3*k) = d (2*k) := by
  let f (x : ℕ+) := d (2*x.val)
  let covers := Set.range (fun c : C => {x : ℕ+ | f x = c})
  obtain ⟨s,hs,z,hz⟩ := Hindman.exists_FS_of_finite_cover covers (Set.finite_range _)
    (fun x _ => Set.mem_sUnion.mpr ⟨_,⟨f x,rfl⟩,rfl⟩)
  obtain ⟨color,rfl⟩ := hs
  have u : d (2*z.head.val) = color := hz _ (.head _)
  have v : d (2*z.tail.head.val) = color := hz _ (.of_tail _ _ (.head _))
  have w : d (2*(z.head.val+z.tail.head.val)) = color := hz _ (.cons _ _ (.head _))
  let p := z.head.val
  let q := z.tail.head.val
  have pos₁ : 0 < p := z.head.property
  have pos₂ : 0 < q := z.tail.head.property
  change d (2*p) = color at u
  change d (2*q) = color at v
  change d (2*(p+q)) = color at w
  by_cases h : p ≤ q
  · refine ⟨2*q-p,p,?_,?_,?_⟩
    · omega
    · rw [show 2*q-p+p=2*q by omega,v,u]
    · rw [show 2*q-p+3*p=2*(p+q) by omega,w,u]
  · refine ⟨2*p-q,q,?_,?_,?_⟩
    · omega
    · rw [show 2*p-q+q=2*p by omega,u,v]
    · rw [show 2*p-q+3*q=2*(p+q) by omega,w,v]

theorem liftDiff (r : ℕ) (s t : Finset Point) :
    liftRow r s ∆ liftRow r t = liftRow r (s ∆ t) := by
  have mem {i x} {u : Finset Point} : (i,x) ∈ liftRow r u ↔ i = r ∧ x ∈ u := by
    constructor
    · intro h
      obtain ⟨y,hy,e⟩ := Finset.mem_map.mp h
      have hyx : y = x := congrArg Prod.snd e
      exact ⟨(congrArg Prod.fst e).symm,hyx ▸ hy⟩
    · rintro ⟨rfl,hx⟩
      exact Finset.mem_map.mpr ⟨x,hx,rfl⟩
  ext ⟨i,x⟩
  simp only [Finset.mem_symmDiff,mem]
  tauto

theorem diffSun {R A B : Finset Point} (ra : Disjoint R A) (rb : Disjoint R B) (ab : Disjoint A B) :
    (R ∪ A) ∆ (R ∪ B) = A ∪ B := by
  ext x
  have h₁ : x ∈ R → x ∉ A := fun h => Finset.disjoint_left.mp ra h
  have h₂ : x ∈ R → x ∉ B := fun h => Finset.disjoint_left.mp rb h
  have h₃ : x ∈ A → x ∉ B := fun h => Finset.disjoint_left.mp ab h
  simp only [Finset.mem_symmDiff,Finset.mem_union]
  tauto

theorem threeSummands {C : Type*} [Finite C] (c : Finset Atom → C) (sc : SupportedColor c) :
    ∃ Y : Set (Finset Atom), Y.Infinite ∧ SupportedFamily Y ∧ ∃ color,
      (∀ A ∈ Y, c A = color) ∧
      (∀ A ∈ Y, ∀ B ∈ Y, A ≠ B → c (A ∆ B) = color) ∧
      (∀ A ∈ Y, ∀ B ∈ Y, ∀ D ∈ Y, A ≠ B → A ≠ D → B ≠ D → c ((A ∆ B) ∆ D) = color) := by
  obtain ⟨r,d,hc⟩ := sizeColor c sc
  obtain ⟨a,k,hk,one,three⟩ := schur d
  let Y := family r a k
  refine ⟨Y,familyInfinite _ _ hk,familySupported _ _ _,d (2*k),?_,?_,?_⟩
  · rintro _ ⟨i,hi,rfl⟩
    rw [hc,Finset.card_union_of_disjoint (rootDisjoint _ _ _ ((le_max_left ..).trans hi))]
    simpa [root,column] using one
  · rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ ne
    have ij : i ≠ j := fun h => ne (h ▸ rfl)
    rw [liftDiff,diffSun (rootDisjoint _ _ _ ((le_max_left ..).trans hi))
      (rootDisjoint _ _ _ ((le_max_left ..).trans hj)) (columnsDisjoint ij),hc,
      Finset.card_union_of_disjoint (columnsDisjoint ij)]
    simp [column,two_mul]
  · rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ _ ⟨l,hl,rfl⟩ ne₁ ne₂ ne₃
    have ij : i ≠ j := fun h => ne₁ (h ▸ rfl)
    have il : i ≠ l := fun h => ne₂ (h ▸ rfl)
    have jl : j ≠ l := fun h => ne₃ (h ▸ rfl)
    have ri := rootDisjoint a k i ((le_max_left ..).trans hi)
    have rj := rootDisjoint a k j ((le_max_left ..).trans hj)
    have rl := rootDisjoint a k l ((le_max_left ..).trans hl)
    have disj : Disjoint (column k i ∪ column k j) (root a ∪ column k l) :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨ri.symm,columnsDisjoint il⟩,
        Finset.disjoint_union_right.mpr ⟨rj.symm,columnsDisjoint jl⟩⟩
    rw [liftDiff,diffSun ri rj (columnsDisjoint ij),liftDiff,Finset.symmDiff_eq_union disj,hc,
      Finset.card_union_of_disjoint disj,Finset.card_union_of_disjoint (columnsDisjoint ij),
      Finset.card_union_of_disjoint rl]
    simp only [column,root,Finset.card_map,Finset.card_range]
    rwa [show k+k+(a+k) = a+3*k by omega]

theorem supportsEveryAtom (a : Atom) : ∃ n m, ∀ g, Basic n m g → pointAct g a = a := by
  refine ⟨a.1+1,max a.2.1 a.2.2+1,?_⟩
  intro g hg
  obtain ⟨p,fix,eq⟩ := hg.2 a.1 (Nat.lt_succ_self _)
  refine Prod.ext (show ((pointAct g) a).1 = a.1 from rfl) ?_
  change g a.1 a.2 = a.2
  rw [eq]
  exact Prod.ext (fix _ (Nat.lt_succ_of_le (le_max_left ..))) (fix _ (Nat.lt_succ_of_le (le_max_right ..)))

end SunflowerHindman
end

end BooleanSunflowers
