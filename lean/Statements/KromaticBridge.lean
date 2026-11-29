module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Sum

@[expose] public section

section

namespace KromaticBridge
open Finset
variable {A B : Type*} [DecidableEq A] [DecidableEq B]

def sideAdj (G : SimpleGraph A) (H : SimpleGraph B) (u : A) (v : B) : A⊕B → A⊕B → Prop
  | .inl x,.inl y => G.Adj x y
  | .inr x,.inr y => H.Adj x y
  | .inl x,.inr y | .inr y,.inl x => x≠u ∨ y≠v

def nearGraph (G : SimpleGraph A) (H : SimpleGraph B) (u : A) (v : B) : SimpleGraph (A⊕B) where
  Adj := sideAdj G H u v
  symm := ⟨by
    rintro (x|x) (y|y) h
    · exact (show G.Adj x y from h).symm
    · exact h
    · exact h
    · exact (show H.Adj x y from h).symm⟩
  loopless := ⟨by rintro (x|x) <;> first | exact G.loopless.irrefl x | exact H.loopless.irrefl x⟩

def independent {U : Type*} (G : SimpleGraph U) (s : Finset U) := ∀ x∈s, ∀ y∈s, ¬G.Adj x y

/-- One support per color. The supports are independent, cover all
vertices, and their cardinalities are precisely the monomial exponents. -/
def valid {U : Type*} (G : SimpleGraph U) {m} (w : Fin m→ℕ) (s : Fin m→Finset U) :=
  (∀ i, independent G (s i)) ∧ (∀ x, ∃ i, x∈s i) ∧ ∀ i, (s i).card = w i

abbrev Colorings {U : Type*} (G : SimpleGraph U) {m} (w : Fin m→ℕ) :=
  {s : Fin m→Finset U // valid G w s}

noncomputable def kromatic {U : Type*} (G : SimpleGraph U) {m} (w : Fin m→ℕ) := Nat.card (Colorings G w)

def across (u : A) (v : B) (s : Finset A) (t : Finset B) :=
  ∀ x∈s, ∀ y∈t, x=u ∧ y=v

theorem split_independent {G : SimpleGraph A} {H : SimpleGraph B} {u v} {s : Finset A} {t : Finset B} :
    independent (nearGraph G H u v) (s.disjSum t) ↔ independent G s ∧ independent H t ∧ across u v s t := by
  constructor
  · intro h
    refine ⟨fun x hx y hy => h (.inl x) (by simp [hx]) (.inl y) (by simp [hy]),
      fun x hx y hy => h (.inr x) (by simp [hx]) (.inr y) (by simp [hy]),?_⟩
    intro x hx y hy
    have no := h (.inl x) (by simp [hx]) (.inr y) (by simp [hy])
    change ¬(x≠u ∨ y≠v) at no
    simpa using no
  · rintro ⟨a,b,c⟩ (x|x) hx (y|y) hy <;> simp only [Finset.inl_mem_disjSum,Finset.inr_mem_disjSum] at hx hy
    · exact a _ hx _ hy
    · obtain ⟨rfl,rfl⟩ := c x hx y hy
      simp [nearGraph,sideAdj]
    · obtain ⟨rfl,rfl⟩ := c y hy x hx
      simp [nearGraph,sideAdj]
    · exact b _ hx _ hy

/-- An independent color either uses vertices in a single side (possibly
none) or is exactly the two distinguished endpoints. -/
inductive Atom (A B : Type*) where
  | pure (s : Finset A) (t : Finset B)
  | both
deriving DecidableEq

def Atom.read (u : A) (v : B) : Atom A B → Finset (A⊕B)
  | .pure s t => s.disjSum t
  | .both => ({u}:Finset A).disjSum {v}

def Atom.encode (s : Finset (A⊕B)) : Atom A B :=
  if s.toLeft.Nonempty ∧ s.toRight.Nonempty then .both else .pure s.toLeft s.toRight

def Atom.admissible (G : SimpleGraph A) (H : SimpleGraph B) : Atom A B → Prop
  | .pure s t => independent G s ∧ independent H t ∧ (s=∅ ∨ t=∅)
  | .both => True

def Atom.left : Atom A B → Finset A
  | .pure s _ => s
  | .both => ∅

def Atom.right : Atom A B → Finset B
  | .pure _ t => t
  | .both => ∅

def Atom.degree : Atom A B → ℕ
  | .pure s t => s.card+t.card
  | .both => 2

theorem Atom.decode {G : SimpleGraph A} {H : SimpleGraph B} {u v} {s : Finset (A⊕B)}
    (ok : independent (nearGraph G H u v) s) :
    (Atom.encode s).read u v = s ∧ (Atom.encode s).admissible G H := by
  have split := (split_independent (G := G) (H := H) (u := u) (v := v) (s := s.toLeft) (t := s.toRight)).mp (s.toLeft_disjSum_toRight.symm ▸ ok)
  unfold Atom.encode
  split
  next both =>
    obtain ⟨a,ha⟩ := both.1
    obtain ⟨b,hb⟩ := both.2
    have aa : s.toLeft={u} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨(split.2.2 a ha b hb).1 ▸ ha,fun x hx => (split.2.2 x hx b hb).1⟩
    have bb : s.toRight={v} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨(split.2.2 a ha b hb).2 ▸ hb,fun y hy => (split.2.2 a ha y hy).2⟩
    exact ⟨by simpa [aa,bb,Atom.read] using s.toLeft_disjSum_toRight,True.intro⟩
  next other =>
    exact ⟨s.toLeft_disjSum_toRight, split.1,split.2.1,by by_cases e : s.toLeft=∅; exact Or.inl e; exact Or.inr (by by_contra nz; exact other ⟨Finset.nonempty_iff_ne_empty.mpr e,Finset.nonempty_iff_ne_empty.mpr nz⟩)⟩

theorem Atom.encode_read {G : SimpleGraph A} {H : SimpleGraph B} {u v} {a : Atom A B} (ok : a.admissible G H) :
    Atom.encode (a.read u v) = a ∧ independent (nearGraph G H u v) (a.read u v) := by
  cases a with
  | both =>
    refine ⟨by simp [Atom.encode,Atom.read],split_independent.mpr ⟨?_,?_,?_⟩⟩
    · simp [independent]
    · simp [independent]
    · simp [across]
  | pure s t =>
    obtain ⟨hs,ht,emp⟩ := ok
    refine ⟨?_,split_independent.mpr ⟨hs,ht,?_⟩⟩
    · simp only [Atom.encode,Atom.read, Finset.toLeft_disjSum,Finset.toRight_disjSum]
      rcases emp with rfl|rfl <;> simp
    · rcases emp with rfl|rfl <;> simp [across]

theorem Atom.size_read (u : A) (v : B) (a : Atom A B) : (a.read u v).card=a.degree := by
  cases a <;> simp [Atom.read,Atom.degree]

theorem Atom.read_l (u : A) (v : B) (a : Atom A B) (x : A) :
    Sum.inl x∈a.read u v ↔ x∈a.left ∨ (a=.both ∧ x=u) := by
  cases a <;> simp [Atom.read,Atom.left]
theorem Atom.read_r (u : A) (v : B) (a : Atom A B) (x : B) :
    Sum.inr x∈a.read u v ↔ x∈a.right ∨ (a=.both ∧ x=v) := by
  cases a <;> simp [Atom.read,Atom.right]

def suitable (G : SimpleGraph A) (H : SimpleGraph B) (u : A) (v : B) {m}
    (w : Fin m→ℕ) (p : Fin m→Atom A B) :=
  (∀ i, (p i).admissible G H) ∧ (∀ x, ∃ i, x∈(p i).left ∨ (p i=.both ∧ x=u)) ∧
    (∀ y, ∃ i, y∈(p i).right ∨ (p i=.both ∧ y=v)) ∧ ∀ i, (p i).degree=w i

abbrev Palettes (G : SimpleGraph A) (H : SimpleGraph B) (u : A) (v : B) {m} (w : Fin m→ℕ) :=
  {p // suitable G H u v w p}

def paletteEquiv (G : SimpleGraph A) (H : SimpleGraph B) (u : A) (v : B) {m} (w : Fin m→ℕ) :
    Colorings (nearGraph G H u v) w ≃ Palettes G H u v w where
  toFun s := ⟨fun i => Atom.encode (s.val i),by
    let h := fun i => Atom.decode (s.2.1 i)
    refine ⟨fun i => (h i).2,?_,?_,fun i => ?_⟩
    · intro x; obtain ⟨i,hi⟩ := s.2.2.1 (.inl x)
      exact ⟨i,(Atom.read_l u v _ x).mp ((h i).1.symm ▸ hi)⟩
    · intro x; obtain ⟨i,hi⟩ := s.2.2.1 (.inr x)
      exact ⟨i,(Atom.read_r u v _ x).mp ((h i).1.symm ▸ hi)⟩
    · rw [← Atom.size_read u v, (h i).1, s.2.2.2]⟩
  invFun p := ⟨fun i => (p.val i).read u v,by
    refine ⟨fun i => (Atom.encode_read (p.2.1 i)).2,?_,fun i => (Atom.size_read _ _ _).trans (p.2.2.2.2 i)⟩
    rintro (x|y)
    · obtain ⟨i,h⟩ := p.2.2.1 x; exact ⟨i,(Atom.read_l _ _ _ _).mpr h⟩
    · obtain ⟨i,h⟩ := p.2.2.2.1 y; exact ⟨i,(Atom.read_r _ _ _ _).mpr h⟩⟩
  left_inv s := Subtype.ext (funext fun i => (Atom.decode (s.2.1 i)).1)
  right_inv p := Subtype.ext (funext fun i => (Atom.encode_read (p.2.1 i)).1)

end KromaticBridge

end

section

namespace KromaticBridge
variable {A B : Type*} [DecidableEq A] [DecidableEq B]

def Atom.rename (e : A≃A) : Atom A B → Atom A B
  | .pure s t => .pure (s.map e.toEmbedding) t
  | .both => .both

theorem Atom.rename_l (e : A≃A) (a : Atom A B) : (a.rename e).left=a.left.map e.toEmbedding := by
  cases a <;> simp [Atom.rename,Atom.left]
theorem Atom.rename_r (e : A≃A) (a : Atom A B) : (a.rename e).right=a.right := by
  cases a <;> rfl
theorem Atom.rename_b (e : A≃A) (a : Atom A B) : a.rename e=.both ↔ a=.both := by
  cases a <;> simp [Atom.rename]
theorem Atom.rename_deg (e : A≃A) (a : Atom A B) : (a.rename e).degree=a.degree := by
  cases a <;> simp [Atom.rename,Atom.degree]
theorem Atom.rename_inv (e : A≃A) (a : Atom A B) : (a.rename e).rename e.symm=a := by
  cases a <;> simp [Atom.rename,Finset.map_map]

def full {m} (p : Fin m→Atom A B) := ∀ x : A, ∃ i, x∈(p i).left

theorem full_renamed {m} (e : A≃A) (p : Fin m→Atom A B) :
    full (fun i => (p i).rename e) ↔ full p := by
  constructor
  · intro h x; obtain ⟨i,hi⟩ := h (e x)
    refine ⟨i,?_⟩
    simpa [Atom.rename_l] using hi
  · intro h x; obtain ⟨i,hi⟩ := h (e.symm x)
    exact ⟨i,by rw [Atom.rename_l]; exact Finset.mem_map.mpr ⟨_,hi,e.apply_symm_apply x⟩⟩

noncomputable def transfer {m} (e : A≃A) (p : Fin m→Atom A B) : Fin m→Atom A B := by
  classical
  exact if full p then p else fun i => (p i).rename e

theorem transfer_back {m} (e : A≃A) (p : Fin m→Atom A B) :
    transfer e.symm (transfer e p)=p := by
  classical
  by_cases h : full p
  · simp [transfer,h]
  · simp [transfer,h,full_renamed,Atom.rename_inv]

theorem transfer_ok {G : SimpleGraph A} {H : SimpleGraph B} {u v} {m} {w : Fin m→ℕ} {p : Fin m→Atom A B}
    (e : A≃A) (del : ∀ x≠u, ∀ y≠u, G.Adj (e x) (e y) ↔ G.Adj x y)
    (h : suitable G H u v w p) : suitable G H (e u) v w (transfer e p) := by
  classical
  obtain ⟨ok,lc,rc,wt⟩ := h
  by_cases all : full p
  · simp only [transfer,if_pos all]
    exact ⟨ok,fun x => (all x).imp (fun i hi => Or.inl hi),rc,wt⟩
  · simp only [transfer,if_neg all]
    have absent i : u∉(p i).left := by
      intro hei
      apply all
      intro x
      obtain ⟨j,hr|hr⟩ := lc x
      · exact ⟨j,hr⟩
      · exact ⟨i,hr.2 ▸ hei⟩
    refine ⟨?_,?_,?_,fun i => (Atom.rename_deg _ _).trans (wt i)⟩
    · intro i
      specialize ok i
      specialize absent i
      change ((p i).rename e).admissible G H
      cases ha : p i with
      | both => trivial
      | pure s t =>
        rw [ha] at ok absent
        obtain ⟨hs,ht,emp⟩ := ok
        refine ⟨?_,ht,?_⟩
        · intro x hx y hy
          obtain ⟨a,aa,rfl⟩ := Finset.mem_map.mp hx
          obtain ⟨b,bb,rfl⟩ := Finset.mem_map.mp hy
          exact fun adj => hs _ aa _ bb ((del a (fun eq => absent (eq ▸ aa)) b (fun eq => absent (eq ▸ bb))).mp adj)
        · rcases emp with rfl|rfl <;> simp
    · intro x
      obtain ⟨i,hy|hy⟩ := lc (e.symm x)
      · exact ⟨i,Or.inl (by rw [Atom.rename_l]; exact Finset.mem_map.mpr ⟨_,hy,e.apply_symm_apply x⟩)⟩
      · exact ⟨i,Or.inr ⟨(Atom.rename_b _ _).mpr hy.1,(e.apply_symm_apply x).symm.trans (congrArg e hy.2)⟩⟩
    · intro y
      obtain ⟨i,hi⟩ := rc y
      exact ⟨i,by simpa [Atom.rename_r,Atom.rename_b] using hi⟩

noncomputable def matchPalettes (G : SimpleGraph A) (H : SimpleGraph B) (u : A) (v : B)
    (e : A≃A) (del : ∀ x≠u, ∀ y≠u, G.Adj (e x) (e y) ↔ G.Adj x y) {m} (w : Fin m→ℕ) :
    Palettes G H u v w ≃ Palettes G H (e u) v w := by
  have inv (x) (hx : x≠e u) (y) (hy : y≠e u) : G.Adj (e.symm x) (e.symm y) ↔ G.Adj x y := by
    simpa using (del (e.symm x) (fun h => hx ((e.apply_symm_apply x).symm.trans (congrArg e h)))
      (e.symm y) (fun h => hy ((e.apply_symm_apply y).symm.trans (congrArg e h)))).symm
  exact
    { toFun := fun p => ⟨_,transfer_ok e del p.2⟩
      invFun := fun p => ⟨transfer e.symm p.val,by simpa only [Equiv.symm_apply_apply] using transfer_ok e.symm inv p.2⟩
      left_inv := fun p => Subtype.ext (transfer_back e p.val)
      right_inv := fun p => Subtype.ext (transfer_back e.symm p.val) }

/-- Moving the missing edge between vertices with isomorphic deletion
graphs preserves every monomial coefficient of the Kromatic function. -/
theorem equal_of_deletions (G : SimpleGraph A) (H : SimpleGraph B) (u : A) (v : B)
    (e : A≃A) (del : ∀ x≠u, ∀ y≠u, G.Adj (e x) (e y) ↔ G.Adj x y) {m} (w : Fin m→ℕ) :
    kromatic (nearGraph G H u v) w = kromatic (nearGraph G H (e u) v) w := by
  let eq := matchPalettes G H u v e del w
  exact Nat.card_congr ((paletteEquiv G H u v w).trans (eq.trans (paletteEquiv G H (e u) v w).symm))

end KromaticBridge

end

section

namespace KromaticBridge

abbrev V := Fin 11
def link (x y : V) := (x.val<7 ∧ y.val=x.val+1) ∨ (x=0 ∧ y=8) ∨ (x=3 ∧ y=9) ∨ (x=6 ∧ y=10)
instance (x y : V) : Decidable (link x y) :=
  inferInstanceAs (Decidable ((x.val<7 ∧ y.val=x.val+1) ∨ (x=0 ∧ y=8) ∨ (x=3 ∧ y=9) ∨ (x=6 ∧ y=10)))

theorem no_loop : ∀ x : V, ¬(link x x ∨ link x x) := by decide
def tree : SimpleGraph V where
  Adj x y := link x y ∨ link y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨no_loop⟩

instance (x y : V) : Decidable (tree.Adj x y) := inferInstanceAs (Decidable (link x y ∨ link y x))

def rot : V ≃ V where
  toFun := ![6,7,5,0,1,2,3,4,10,8,9]
  invFun := ![3,4,5,6,7,2,0,1,9,10,8]
  left_inv := by decide
  right_inv := by decide

theorem rotated_root : rot 2=5 := by decide
theorem deleted_iso : ∀ x : V, x≠2 → ∀ y : V, y≠2 → (treeᶜ.Adj (rot x) (rot y) ↔ treeᶜ.Adj x y) := by decide

def onTriangle {U : Type*} (G : SimpleGraph U) (x : U) := ∃ y z, G.Adj x y ∧ G.Adj y z ∧ G.Adj z x

theorem tree_no_triangle : ∀ x y z : V, ¬(tree.Adj x y ∧ tree.Adj y z ∧ tree.Adj z x) := by decide

theorem triangle_map {U W : Type*} {G : SimpleGraph U} {H : SimpleGraph W}
    (e : G ≃g H) {x} : onTriangle G x → onTriangle H (e x) := by
  rintro ⟨y,z,a,b,c⟩
  exact ⟨_,_,e.map_rel_iff'.mpr a,e.map_rel_iff'.mpr b,e.map_rel_iff'.mpr c⟩

def close (x y : V) := tree.Adj x y ∨ ∃ z : V, tree.Adj x z ∧ tree.Adj z y
instance (x y : V) : Decidable (close x y) :=
  inferInstanceAs (Decidable (tree.Adj x y ∨ ∃ z : V, tree.Adj x z ∧ tree.Adj z y))

theorem close_map (e : tree ≃g tree) {x y} (h : close x y) : close (e x) (e y) := by
  rcases h with h | ⟨z,a,b⟩
  · exact Or.inl (e.map_rel_iff'.mpr h)
  · exact Or.inr ⟨e z,e.map_rel_iff'.mpr a,e.map_rel_iff'.mpr b⟩

def marked (x : V) := Finset.univ.filter (fun y => tree.degree y = 3 ∧ close x y)

theorem marked_map (e : tree ≃g tree) (x : V) : (marked x).map e.toEquiv.toEmbedding = marked (e x) := by
  ext y
  obtain ⟨v,rfl⟩ := e.surjective y
  simp only [Finset.mem_map_equiv,marked,Finset.mem_filter,Finset.mem_univ,true_and,e.degree_eq]
  change (tree.degree (e.symm (e v))=3 ∧ close x (e.symm (e v))) ↔ _
  rw [show e.symm (e v)=v from e.symm_apply_apply v]
  constructor
  · intro h; exact ⟨h.1,close_map e h.2⟩
  · intro h; exact ⟨h.1,by simpa using close_map e.symm h.2⟩

theorem roots_separated (e : tree ≃g tree) : e 2 ≠ 5 := by
  intro root
  have card := congrArg Finset.card (marked_map e 2)
  rw [Finset.card_map,root] at card
  exact (by decide : (marked 2).card ≠ (marked 5).card) card

end KromaticBridge

end

section

namespace KromaticBridge
variable {A B : Type*} [DecidableEq A] [DecidableEq B]

/-- The five terms in edge addition/deletion-contraction. If there is
a shared color, it belongs to a new universal vertex of weight two.
The two bits record whether each original endpoint remains in the
pure-colored graph. Otherwise one has the plain edge-added graph. -/
noncomputable def term {m} (p : Fin m → Atom A B) : Fin 5 := by
  classical
  exact if ∃ i, p i=.both then
    if full p then
      if ∀ y : B, ∃ i, y∈(p i).right then 1 else 2
    else if ∀ y : B, ∃ i, y∈(p i).right then 3 else 4
  else 0

theorem term_preserved {m} (e : A≃A) (p : Fin m→Atom A B) : term (transfer e p) = term p := by
  classical
  by_cases f : full p
  · simp [transfer,f]
  · simp [transfer,f,term,full_renamed,Atom.rename_b,Atom.rename_r]

abbrev TermPalette (G : SimpleGraph A) (H : SimpleGraph B) (u : A) (v : B) {m} (w : Fin m→ℕ) (i : Fin 5) :=
  {p : Palettes G H u v w // term p.val=i}

theorem match_terms (G : SimpleGraph A) (H : SimpleGraph B) (u : A) (v : B)
    (e : A≃A) (del : ∀ x≠u, ∀ y≠u, G.Adj (e x) (e y) ↔ G.Adj x y) {m} (w : Fin m→ℕ) (i : Fin 5) :
    Nat.card (TermPalette G H u v w i) = Nat.card (TermPalette G H (e u) v w i) := by
  let h := matchPalettes G H u v e del w
  apply Nat.card_congr (Equiv.subtypeEquiv h _)
  intro p
  change term p.val=i ↔ term (transfer e p.val)=i
  rw [term_preserved]

theorem five_terms [Finite A] [Finite B] (G : SimpleGraph A) (H : SimpleGraph B)
    (u : A) (v : B) {m} (w : Fin m→ℕ) :
    kromatic (nearGraph G H u v) w = ∑ i : Fin 5, Nat.card (TermPalette G H u v w i) := by
  classical
  letI := Fintype.ofFinite A
  letI := Fintype.ofFinite B
  let e := paletteEquiv G H u v w
  letI : Finite (Palettes G H u v w) := Finite.of_equiv _ e
  rw [← Nat.card_sigma]
  exact Nat.card_congr (e.trans (Equiv.sigmaFiberEquiv (fun p : Palettes G H u v w => term p.val)).symm)

end KromaticBridge

end

section

namespace KromaticBridge

/-- m+3 clique vertices in the complement attach to the tree by a single
bridge. Before complementation this deletes one edge of a join. -/
def familyGraph (m : ℕ) (u : V) := nearGraph treeᶜ (⊥ : SimpleGraph (Fin (m+3))) u 0

theorem ex_ll {m u} (x y : V) :
    (familyGraph m u)ᶜ.Adj (.inl x) (.inl y) ↔ tree.Adj x y := by
  change ((Sum.inl x : V⊕Fin (m+3)) ≠ .inl y ∧ ¬treeᶜ.Adj x y) ↔ _
  by_cases h : x=y
  · subst y; simp
  · simp [SimpleGraph.compl_adj,h]

theorem ex_rr {m u} (x y : Fin (m+3)) :
    (familyGraph m u)ᶜ.Adj (.inr x) (.inr y) ↔ x≠y := by
  change ((Sum.inr x : V⊕Fin (m+3)) ≠ .inr y ∧ ¬(⊥ : SimpleGraph (Fin (m+3))).Adj x y) ↔ _
  simp

theorem ex_lr {m u} (x : V) (y : Fin (m+3)) :
    (familyGraph m u)ᶜ.Adj (.inl x) (.inr y) ↔ x=u ∧ y=0 := by
  change ((Sum.inl x : V⊕Fin (m+3)) ≠ .inr y ∧ ¬(x≠u ∨ y≠0)) ↔ _
  simp
theorem ex_rl {m u} (y : Fin (m+3)) (x : V) :
    (familyGraph m u)ᶜ.Adj (.inr y) (.inl x) ↔ x=u ∧ y=0 :=
  ((familyGraph m u)ᶜ.adj_comm _ _).trans (ex_lr _ _)

theorem tree_side {m u} (x : V) : ¬onTriangle (familyGraph m u)ᶜ (.inl x) := by
  rintro ⟨(a|a),(b|b),h1,h2,h3⟩ <;> simp only [ex_ll,ex_rr,ex_lr,ex_rl] at h1 h2 h3
  · exact tree_no_triangle _ _ _ ⟨h1,h2,h3⟩
  · exact (tree.ne_of_adj h1) (h3.1.trans h2.1.symm)
  · exact (tree.ne_of_adj h3) (h2.1.trans h1.1.symm)
  · exact h2 (h1.2.trans h3.2.symm)

theorem clique_side {m u} (x : Fin (m+3)) : onTriangle (familyGraph m u)ᶜ (.inr x) := by
  let a : Fin (m+3) := ⟨0,by omega⟩
  let b : Fin (m+3) := ⟨1,by omega⟩
  let c : Fin (m+3) := ⟨2,by omega⟩
  have ab : a≠b := by simp [a,b]
  have bc : b≠c := by simp [b,c]
  have ca : c≠a := by simp [c,a]
  have make (i j : Fin (m+3)) (xi : x≠i) (ij : i≠j) (jx : j≠x) : onTriangle (familyGraph m u)ᶜ (.inr x) :=
    ⟨.inr i,.inr j,(ex_rr _ _).mpr xi,(ex_rr _ _).mpr ij,(ex_rr _ _).mpr jx⟩
  by_cases xa : x=a
  · subst x; exact make b c ab bc ca
  by_cases xb : x=b
  · subst x; exact make c a bc ca ab
  exact make a b xa ab (Ne.symm xb)

theorem map_tree {m u u'} (e : (familyGraph m u)ᶜ ≃g (familyGraph m u')ᶜ) (x : V) :
    ∃ y : V, e (.inl x)=.inl y := by
  cases eq : e (.inl x) with
  | inl y => exact ⟨y,rfl⟩
  | inr y =>
    have t : onTriangle (familyGraph m u')ᶜ (e (.inl x)) := eq ▸ clique_side y
    exact False.elim (tree_side x (by simpa using triangle_map e.symm t))

theorem force_root {m u u'} (e : (familyGraph m u)ᶜ ≃g (familyGraph m u')ᶜ) :
    ∃ t : tree ≃g tree, t u=u' := by
  classical
  choose f eq using map_tree e
  have inject : Function.Injective f := by
    intro x y h
    exact Sum.inl.inj (e.injective ((eq x).trans ((congrArg Sum.inl h).trans (eq y).symm)))
  have surj : Function.Surjective f := Finite.surjective_of_injective inject
  let t : tree ≃g tree :=
    { toEquiv := Equiv.ofBijective f ⟨inject,surj⟩
      map_rel_iff' := by
        intro x y
        change tree.Adj (f x) (f y) ↔ tree.Adj x y
        rw [← ex_ll (m := m) (u := u'),← ex_ll (m := m) (u := u) x y, ←eq, ←eq]
        exact e.map_rel_iff' }
  have bridge := e.map_rel_iff'.mpr ((ex_lr (m := m) (u := u) u 0).mpr ⟨rfl,rfl⟩)
  change (familyGraph m u')ᶜ.Adj (e (.inl u)) (e (.inr 0)) at bridge
  rw [eq] at bridge
  cases ev : e (.inr 0) with
  | inl y =>
    obtain ⟨z,fz⟩ := surj y
    have bad := e.injective ((eq z).trans ((congrArg Sum.inl fz).trans ev.symm))
    cases bad
  | inr y =>
    rw [ev] at bridge
    exact ⟨t,((ex_lr _ _).mp bridge).1⟩

theorem different (m : ℕ) : IsEmpty (familyGraph m 2 ≃g familyGraph m 5) := by
  refine ⟨fun e => ?_⟩
  let c : (familyGraph m 2)ᶜ ≃g (familyGraph m 5)ᶜ :=
    { toEquiv := e.toEquiv
      map_rel_iff' := by
        intro x y
        change ((e x ≠ e y) ∧ ¬(familyGraph m 5).Adj (e x) (e y)) ↔ _
        exact and_congr (not_congr e.injective.eq_iff) (not_congr e.map_rel_iff') }
  obtain ⟨t,root⟩ := force_root c
  exact roots_separated t root

/-- Nonisomorphic graphs on every order m+14 have the same Kromatic
symmetric function, coefficient by coefficient in every finite alphabet. -/
theorem construction (m : ℕ) : IsEmpty (familyGraph m 2 ≃g familyGraph m 5) ∧
    ∀ k (w : Fin k → ℕ), kromatic (familyGraph m 2) w = kromatic (familyGraph m 5) w := by
  refine ⟨different m,fun k w => ?_⟩
  simpa only [rotated_root,familyGraph] using
    equal_of_deletions treeᶜ (⊥ : SimpleGraph (Fin (m+3))) 2 0 rot deleted_iso w

/-- All five classes of the deletion-contraction expansion agree for
the two graphs at each monomial. -/
theorem five_matching_terms (m k : ℕ) (w : Fin k→ℕ) (i : Fin 5) :
    Nat.card (TermPalette treeᶜ (⊥ : SimpleGraph (Fin (m+3))) 2 0 w i) =
    Nat.card (TermPalette treeᶜ (⊥ : SimpleGraph (Fin (m+3))) 5 0 w i) := by
  simpa only [rotated_root] using
    match_terms treeᶜ (⊥ : SimpleGraph (Fin (m+3))) 2 0 rot deleted_iso w i

end KromaticBridge

end
