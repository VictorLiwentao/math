module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section
namespace RainbowPentagons
noncomputable section
open Classical
abbrev F := ZMod 5
abbrev Atom := ℕ × F
abbrev Edge := Finset Atom

def edge (i : ℕ) (a b : F) : Edge := {(i,a),(i,b)}
def mate (i : ℕ) (a b : F) : Edge := edge i (2*a-b) (2*b-a)

theorem swap_mate (i : ℕ) (a b : F) : mate i a b = mate i b a := Finset.pair_comm ..

/-- In F₅ the second application interchanges the original endpoints. -/
theorem twice : ∀ a b : F, 2*(2*a-b)-(2*b-a) = b := by decide

theorem four_points : ∀ a b : F, a ≠ b → 2*a-b ≠ a ∧ 2*a-b ≠ b ∧ 2*b-a ≠ a ∧
    2*b-a ≠ b ∧ 2*a-b ≠ 2*b-a := by decide

/-- Distinct paired edges have no common vertex. -/
def Matched (p q : Edge) : Prop := ∃ i a b, a ≠ b ∧ p = edge i a b ∧ q = mate i a b

theorem matched_symm {p q : Edge} : Matched p q → Matched q p := by
  rintro ⟨i,a,b,ne,rfl,rfl⟩
  refine ⟨i,2*a-b,2*b-a,(four_points _ _ ne).2.2.2.2,rfl,?_⟩
  simp only [mate,twice,edge,Finset.pair_comm (i,b) (i,a)]

theorem matched_unique {p q r : Edge} (a : Matched p q) (b : Matched p r) : q = r := by
  obtain ⟨i,x,y,ne,rfl,rfl⟩ := a
  obtain ⟨j,u,v,uv,eq,rfl⟩ := b
  have hx : (i,x) ∈ edge j u v := eq ▸ Finset.mem_insert_self _ _
  have hy : (i,y) ∈ edge j u v := eq ▸ (by simp [edge] : (i,y) ∈ edge i x y)
  simp only [edge,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hx hy
  rcases hx with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases hy with ⟨_,rfl⟩|⟨_,rfl⟩ <;>
    first | contradiction | rfl | exact swap_mate .. 

theorem matched_disjoint {p q : Edge} (h : Matched p q) : Disjoint p q := by
  obtain ⟨i,a,b,ne,rfl,rfl⟩ := h
  obtain ⟨e,f,k,l,_⟩ := four_points a b ne
  rw [Finset.disjoint_left]
  rintro z hz hq
  simp only [edge,mate,Finset.mem_insert,Finset.mem_singleton] at hz hq
  grind

theorem matched_size {p q : Edge} (h : Matched p q) : p.card = 2 ∧ q.card = 2 := by
  obtain ⟨i,a,b,ne,rfl,rfl⟩ := h
  have n := (four_points _ _ ne).2.2.2.2
  simp [edge,mate,ne,n]

def classOf (p : Edge) : Set Edge := {q | q = p ∨ Matched p q}

theorem color_character {p q : Edge} : classOf p = classOf q ↔ p = q ∨ Matched p q := by
  constructor
  · intro eq
    have mem : q ∈ classOf p := eq.symm ▸ Or.inl rfl
    exact mem.imp_left Eq.symm
  · rintro (rfl | h)
    · rfl
    · ext z
      change (_ ∨ _) ↔ (_ ∨ _)
      constructor
      · rintro (rfl|k)
        · exact Or.inr (matched_symm h)
        · exact Or.inl (matched_unique k h)
      · rintro (rfl|k)
        · exact Or.inr h
        · exact Or.inl (matched_unique k (matched_symm h))

def edgeMap (g : Equiv.Perm Atom) (F : Edge) : Edge := F.map g.toEmbedding

theorem edge_one (p : Edge) : edgeMap 1 p = p := by
  change p.map (Function.Embedding.refl Atom) = p
  exact Finset.map_refl

theorem edge_mul (g h : Equiv.Perm Atom) (p : Edge) :
    edgeMap (g*h) p = edgeMap g (edgeMap h p) := by
  unfold edgeMap; rw [Finset.map_map]; rfl

/-- Use the group preserving the matching. This gives one concrete
finite-support interpretation on atoms, with all permutations bijective. -/
def symmetries : Subgroup (Equiv.Perm Atom) where
  carrier := {g | ∀ p q, Matched (edgeMap g p) (edgeMap g q) ↔ Matched p q}
  one_mem' := by intro p q; rw [edge_one,edge_one]
  mul_mem' := by
    intro g h hg hh p q
    rw [edge_mul,edge_mul]
    exact (hg _ _).trans (hh _ _)
  inv_mem' := by
    intro g hg p q
    have eq := hg (edgeMap g⁻¹ p) (edgeMap g⁻¹ q)
    have cancel (p : Edge) : edgeMap g (edgeMap g⁻¹ p) = p := by rw [←edge_mul,mul_inv_cancel,edge_one]
    rw [cancel,cancel] at eq
    exact eq.symm

abbrev G := ↥symmetries

def Fixes (E : Finset Atom) (g : G) := ∀ a ∈ E, g.val a = a

def SupportedSet (Y : Set Atom) := ∃ E : Finset Atom, ∀ g : G, Fixes E g → ∀ a ∈ Y, g.val a ∈ Y

/-- A bounded coloring may have arbitrary moving color names; finite support
is required only of the partition into color classes. -/
def SupportedColor {C : Type*} (c : Edge → C) := ∃ E : Finset Atom, ∀ g : G, Fixes E g →
  ∀ p q : Edge, p.card = 2 → q.card = 2 → c p = c q → c (edgeMap g.val p) = c (edgeMap g.val q)

def TwoBounded {C : Type*} (c : Edge → C) :=
  ∀ p q r : Edge, p.card = 2 → q.card = 2 → r.card = 2 → c p = c q → c p = c r →
    p = q ∨ p = r ∨ q = r

def Rainbow {C : Type*} (c : Edge → C) (Y : Set Atom) := ∀ p q : Edge, p.card = 2 → q.card = 2 →
  (p : Set Atom) ⊆ Y → (q : Set Atom) ⊆ Y → c p = c q → p = q

def Incidence {C : Type*} (j : ℕ) (c : Edge → C) := ∀ p q : Edge, p.card = 2 → q.card = 2 →
  p ≠ q → c p = c q → (p ∩ q).card = j

theorem class_bounded : TwoBounded classOf := by
  intro p q r _ _ _ a b
  rcases color_character.mp a with e|a
  · exact Or.inl e
  rcases color_character.mp b with e|b
  · exact Or.inr (Or.inl e)
  exact Or.inr (Or.inr (matched_unique a b))

theorem class_supported : SupportedColor classOf := by
  refine ⟨∅,fun g _ p q _ _ e => ?_⟩
  rcases color_character.mp e with rfl|h
  · rfl
  · exact color_character.mpr (Or.inr ((g.property p q).mpr h))

theorem class_disjoint : Incidence 0 classOf := by
  intro p q _ _ ne eq
  obtain h := (color_character.mp eq).resolve_left ne
  simp [Finset.disjoint_iff_inter_eq_empty.mp (matched_disjoint h)]

/-- An affine reflection, possibly between two five-point blocks. Every
point outside the displayed block indices is fixed. -/
def reflect (i j : ℕ) (k : F) : Equiv.Perm Atom where
  toFun z := (Equiv.swap i j z.1, if z.1 = i ∨ z.1 = j then k-z.2 else z.2)
  invFun z := (Equiv.swap i j z.1, if z.1 = i ∨ z.1 = j then k-z.2 else z.2)
  left_inv := by
    rintro ⟨n,a⟩
    by_cases u : n = i
    · subst n; simp [sub_sub_cancel]
    · by_cases v : n = j
      · subst n; simp
      · simp [Equiv.swap_apply_of_ne_of_ne u v,u,v]
  right_inv := by
    rintro ⟨n,a⟩
    by_cases u : n = i
    · subst n; simp
    · by_cases v : n = j
      · subst n; simp
      · simp [Equiv.swap_apply_of_ne_of_ne u v,u,v]

theorem refl_pair {i j n : ℕ} {k : F} (a b : F) :
    edgeMap (reflect i j k) (edge n a b) = edge (Equiv.swap i j n)
      (if n=i ∨ n=j then k-a else a) (if n=i ∨ n=j then k-b else b) := by
  simp [edgeMap,reflect,edge]

theorem refl_matched {i j : ℕ} {k : F} {p q : Edge} (h : Matched p q) :
    Matched (edgeMap (reflect i j k) p) (edgeMap (reflect i j k) q) := by
  obtain ⟨n,a,b,ne,rfl,rfl⟩ := h
  simp only [mate,refl_pair]
  by_cases loc : n=i ∨ n=j
  · simp only [if_pos loc]
    refine ⟨_,_,_,sub_right_inj.ne.mpr ne,rfl,?_⟩
    unfold mate; congr 1 <;> ring
  · simp only [if_neg loc]
    exact ⟨_,a,b,ne,rfl,rfl⟩

theorem reflect_ok (i j : ℕ) (k : F) : reflect i j k ∈ symmetries := by
  intro p q
  constructor
  · intro h
    have twice (p : Edge) : edgeMap (reflect i j k) (edgeMap (reflect i j k) p) = p := by
      change edgeMap (reflect i j k).symm (edgeMap (reflect i j k) p) = p
      ext z; simp [edgeMap]
    simpa only [twice] using refl_matched (i := i) (j := j) (k := k) h
  · exact refl_matched

def transposition (a b : Atom) : G := ⟨reflect a.1 b.1 (a.2+b.2),reflect_ok a.1 b.1 (a.2+b.2)⟩

@[simp] theorem transposition_left (a b : Atom) : (transposition a b).val a = b := by
  obtain ⟨i,x⟩ := a; obtain ⟨j,y⟩ := b
  simp [transposition,reflect]
@[simp] theorem transposition_right (a b : Atom) : (transposition a b).val b = a := by
  obtain ⟨i,x⟩ := a; obtain ⟨j,y⟩ := b
  simp [transposition,reflect]

def fresh (E : Finset Atom) : Set Atom := {a | a.1 ∉ E.image Prod.fst}

theorem fresh_inf (E : Finset Atom) : (fresh E).Infinite := by
  have finite : (fresh E)ᶜ.Finite := by
    classical
    have sup : (fresh E)ᶜ ⊆ ((E.image Prod.fst : Finset ℕ) : Set ℕ) ×ˢ (Set.univ : Set F) := by
      rintro ⟨i,a⟩ h
      exact ⟨not_not.mp h,Set.mem_univ _⟩
    exact ((E.image Prod.fst).finite_toSet.prod Set.finite_univ).subset sup
  exact Set.infinite_of_finite_compl finite

theorem fresh_fixes {E : Finset Atom} {a b : Atom} (ha : a ∈ fresh E) (hb : b ∈ fresh E) :
    Fixes E (transposition a b) := by
  intro x hx
  have ni : x.1 ≠ a.1 := fun e => ha (e ▸ Finset.mem_image_of_mem Prod.fst hx)
  have nj : x.1 ≠ b.1 := fun e => hb (e ▸ Finset.mem_image_of_mem Prod.fst hx)
  simp [transposition,reflect,ni,nj,Equiv.swap_apply_of_ne_of_ne ni nj]

theorem outside_finite (E : Finset Atom) : (fresh E)ᶜ.Finite := by
  have inc : (fresh E)ᶜ ⊆ ((E.image Prod.fst : Finset ℕ) : Set ℕ) ×ˢ (Set.univ : Set F) := by
    rintro ⟨i,a⟩ h
    exact ⟨not_not.mp h,Set.mem_univ _⟩
  exact ((E.image Prod.fst).finite_toSet.prod Set.finite_univ).subset inc

theorem fresh_supported (E : Finset Atom) : SupportedSet (fresh E) := by
  let F := (outside_finite E).toFinset
  refine ⟨F,fun g fixed x hx => ?_⟩
  by_contra no
  have old : g.val x ∈ F := (outside_finite E).mem_toFinset.mpr no
  have eq := g.val.injective (fixed _ old)
  exact no (eq.symm ▸ hx)

theorem disjoint_obstruction {Y : Set Atom} (inf : Y.Infinite) (sym : SupportedSet Y) :
    ¬ Rainbow classOf Y := by
  obtain ⟨E,he⟩ := sym
  have exists' : ∃ z ∈ Y, z ∈ fresh E := by
    by_contra! h
    exact inf ((outside_finite E).subset h)
  obtain ⟨⟨i,a⟩,ha,clear⟩ := exists'
  have block (b : F) : (i,b) ∈ Y := by
    have freshb : (i,b) ∈ fresh E := clear
    simpa only [transposition_left] using
      he (transposition (i,a) (i,b)) (fresh_fixes clear freshb) (i,a) ha
  let p := edge i 0 1
  let q := mate i 0 1
  have match' : Matched p q := ⟨i,0,1,by decide,rfl,rfl⟩
  have sizes := matched_size match'
  have subset (a b : F) : (edge i a b : Set Atom) ⊆ Y := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|h
    · exact block _
    · obtain rfl := Finset.mem_singleton.mp h; exact block _
  intro rain
  have eq := rain p q sizes.1 sizes.2 (subset _ _) (subset _ _) (color_character.mpr (Or.inr match'))
  have bad := matched_disjoint match'
  rw [eq,disjoint_self] at bad
  simpa [bad] using sizes.2

theorem meet_one_rainbow {C : Type*} (c : Edge → C) (small : TwoBounded c)
    (sup : SupportedColor c) (inc : Incidence 1 c) :
    ∃ Y : Set Atom, Y.Infinite ∧ SupportedSet Y ∧ Rainbow c Y := by
  obtain ⟨E,stable⟩ := sup
  refine ⟨fresh E,fresh_inf E,fresh_supported E,?_⟩
  intro p q hp hq sub _ col
  by_contra ne
  obtain ⟨a,b,ab,edgep⟩ := Finset.card_eq_two.mp hp
  have ha := sub (edgep ▸ Finset.mem_insert_self _ _ : a ∈ p)
  have hb := sub (edgep ▸ (by simp : b ∈ ({a,b} : Finset Atom)) : b ∈ p)
  let g := transposition a b
  have flip : edgeMap g.val p = p := by
    rw [edgep]
    simp [edgeMap,g,Finset.map_insert,Finset.map_singleton,Finset.pair_comm b a]
  have qcol := stable g (fresh_fixes ha hb) p q hp hq col
  rw [flip] at qcol
  have neq : p ≠ edgeMap g.val q := by
    intro e
    exact ne (Finset.map_injective g.val.toEmbedding (flip.trans e))
  have fixedq : q = edgeMap g.val q :=
    ((small p q _ hp hq (by simpa [edgeMap] using hq) col qcol).resolve_left ne).resolve_left neq
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp (inc p q hp hq ne col)
  have hzmem : z ∈ p ∩ q := hz ▸ Finset.mem_singleton_self _
  obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hzmem
  have h1' : g.val z ∈ p := flip ▸ Finset.mem_map_of_mem _ h1
  have h2' : g.val z ∈ q := fixedq.symm ▸ Finset.mem_map_of_mem _ h2
  have fz := Finset.mem_singleton.mp (hz ▸ Finset.mem_inter.mpr ⟨h1',h2'⟩)
  rw [edgep] at h1
  rcases Finset.mem_insert.mp h1 with rfl|h
  · exact ab (by simpa [g] using fz.symm)
  · obtain rfl := Finset.mem_singleton.mp h
    exact ab (by simpa [g] using fz)

/-- A single supported interpretation distinguishes the two natural
incidence restrictions of Venkataramani's question at arity two. -/
theorem distinct_classes :
    (∃ c : Edge → Set Edge, TwoBounded c ∧ SupportedColor c ∧ Incidence 0 c ∧
      ∀ (Y : Set Atom), Y.Infinite → SupportedSet Y → ¬Rainbow c Y) ∧
    (∀ (C : Type) (c : Edge → C), TwoBounded c → SupportedColor c → Incidence 1 c →
      ∃ Y : Set Atom, Y.Infinite ∧ SupportedSet Y ∧ Rainbow c Y) :=
  ⟨⟨classOf,class_bounded,class_supported,class_disjoint,fun _ => disjoint_obstruction⟩,
   fun _ => meet_one_rainbow⟩

end
end RainbowPentagons
