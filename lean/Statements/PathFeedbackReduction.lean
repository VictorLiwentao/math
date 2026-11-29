module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Sort
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

set_option backward.proofsInPublic true

section
namespace PathFeedback

/-- A finite tournament is a loopless orientation of every unordered pair. -/
structure Tournament (V : Type*) where
  arc : V → V → Prop
  loopless : ∀ x, ¬ arc x x
  opposite : ∀ {x y}, x ≠ y → (arc x y ↔ ¬arc y x)
def back {V : Type*} (T : Tournament V) (rank : V → ℕ) : SimpleGraph V where
  Adj x y := T.arc x y ∧ rank y < rank x ∨ T.arc y x ∧ rank x < rank y
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun x => by simp⟩
def Consecutive (i j : ℕ) := i+1=j ∨ j+1=i
theorem Consecutive.symm {i j : ℕ} (h : Consecutive i j) : Consecutive j i := Or.symm h

/-- The first ordering certifies that deleting all backward arcs leaves an
acyclic digraph. The second orders a spanning path containing those arcs.
Deleting the arcs along that path therefore gives a path feedback arc set. -/
def PathFeedbackSet {V : Type*} [Fintype V] (T : Tournament V) : Prop :=
  ∃ out path : V ≃ Fin (Fintype.card V), ∀ x y, (back T (fun v => (out v).val)).Adj x y →
    Consecutive (path x).val (path y).val
def DegreeTwo {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ x a b c, G.Adj x a → G.Adj x b → G.Adj x c → a=b ∨ a=c ∨ b=c
def Matching {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ x a b, G.Adj x a → G.Adj x b → a=b
def EndIn {V : Type*} (G : SimpleGraph V) (S : Set V) (x : V) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, G.Adj x a → G.Adj x b → a=b
def Peelable {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ S : Set V, S.Nonempty → ∃ x ∈ S, EndIn G S x
theorem two_of_path {V : Type*} (G : SimpleGraph V) (p : V ↪ ℕ)
    (h : ∀ x y, G.Adj x y → Consecutive (p x) (p y)) : DegreeTwo G := by
  intro x a b c ha hb hc
  have h₁ := h x a ha
  have h₂ := h x b hb
  have h₃ := h x c hc
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> rcases h₃ with h₃ | h₃ <;>
    first | exact Or.inl (p.injective (by omega)) | exact Or.inr (Or.inl (p.injective (by omega))) |
      exact Or.inr (Or.inr (p.injective (by omega)))
theorem peel_of_path {V : Type*} [Fintype V] (G : SimpleGraph V) (p : V ↪ ℕ)
    (h : ∀ x y, G.Adj x y → Consecutive (p x) (p y)) : Peelable G := by
  classical
  intro S hS
  obtain ⟨x,hx,hmax⟩ := Finset.exists_max_image S.toFinite.toFinset p (by simpa using hS)
  refine ⟨x,by simpa using hx,fun a ha b hb hadj hbadj => ?_⟩
  have ha' := hmax a (by simpa using ha)
  have hb' := hmax b (by simpa using hb)
  have ea := h x a hadj
  have eb := h x b hbadj
  apply p.injective
  rcases ea with ea | ea <;> rcases eb with eb | eb <;> omega
theorem peel_restrict {V U : Type*} (G : SimpleGraph V) (f : U ↪ V) (h : Peelable G) :
    Peelable (G.comap f) := by
  intro S hS
  obtain ⟨_,⟨x,hx,rfl⟩,he⟩ := h (f '' S) (hS.image f)
  exact ⟨x,hx,fun a ha b hb ea eb => f.injective (he (f a) ⟨a,ha,rfl⟩ (f b) ⟨b,hb,rfl⟩ ea eb)⟩
theorem two_restrict {V U : Type*} (G : SimpleGraph V) (f : U ↪ V) (h : DegreeTwo G) :
    DegreeTwo (G.comap f) := by
  intro x a b c ha hb hc
  rcases h _ _ _ _ ha hb hc with z | z | z
  · exact Or.inl (f.injective z)
  · exact Or.inr (Or.inl (f.injective z))
  · exact Or.inr (Or.inr (f.injective z))
theorem compact_rank {V : Type*} [Fintype V] (r : V ↪ ℕ) (hr : ∀ v, r v < Fintype.card V) :
    ∃ e : V ≃ Fin (Fintype.card V), ∀ v, (e v).val = r v := by
  let f (v : V) : Fin (Fintype.card V) := ⟨r v,hr v⟩
  have inj : Function.Injective f := fun _ _ h => r.injective (congrArg Fin.val h)
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,by simp⟩),fun _ => rfl⟩

/-- An acyclic degree-two graph can be laid out as vertex-disjoint paths. A
specified endpoint starts the ordering. The proof removes it, then places its
only possible neighbor first in the remaining graph. -/
theorem anchored_layout {V : Type*} [Fintype V] (G : SimpleGraph V) (hd : DegreeTwo G) (hp : Peelable G)
    (x : V) (hx : EndIn G Set.univ x) :
    ∃ p : V ↪ ℕ, p x = 0 ∧ (∀ v, p v < Fintype.card V) ∧ ∀ a b, G.Adj a b → Consecutive (p a) (p b) := by
  classical
  let Q := {v : V // v ≠ x}
  let _ : Fintype Q := Fintype.ofFinite Q
  let f : Q ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  let H := G.comap f
  have hcard : Fintype.card Q < Fintype.card V := Fintype.card_subtype_lt (by simp : ¬x ≠ x)
  by_cases hn : Nonempty Q
  · have head : ∃ z : Q, EndIn H Set.univ z ∧ (∀ a : Q, G.Adj x a.val → a=z) := by
      by_cases has : ∃ a : Q, G.Adj x a.val
      · obtain ⟨z,hz⟩ := has
        refine ⟨z,?_,fun a ha => Subtype.ext (hx _ trivial _ trivial ha hz)⟩
        intro a _ b _ ha hb
        rcases hd z.val x a.val b.val hz.symm ha hb with h | h | h
        · exact False.elim (a.property h.symm)
        · exact False.elim (b.property h.symm)
        · exact Subtype.ext h
      · obtain ⟨z,_,hz⟩ := peel_restrict G f hp Set.univ (by simp)
        exact ⟨z,hz,fun a ha => False.elim (has ⟨a,ha⟩)⟩
    obtain ⟨z,hz,unique⟩ := head
    obtain ⟨p,hz0,bound,edges⟩ := anchored_layout H (two_restrict G f hd) (peel_restrict G f hp) z hz
    let r (a : V) := if h : a=x then 0 else p ⟨a,h⟩ + 1
    have rinj : Function.Injective r := by
      intro a b he
      by_cases ha : a=x <;> by_cases hb : b=x <;> simp_all [r]
      exact congrArg Subtype.val he
    refine ⟨⟨r,rinj⟩,by simp [r],?_,?_⟩
    · intro v
      change r v < _
      by_cases hv : v=x
      · simp [r,hv,Fintype.card_pos_iff.mpr ⟨x⟩]
      · have hb := bound ⟨v,hv⟩
        simp [r,hv]
        omega
    · intro a b hab
      change Consecutive (r a) (r b)
      by_cases ha : a=x <;> by_cases hb : b=x
      · exact False.elim (hab.ne (ha.trans hb.symm))
      · subst a
        have hu := unique ⟨b,hb⟩ hab
        exact Or.inl (by simp [r,hb,hu,hz0])
      · subst b
        have hu := unique ⟨a,ha⟩ hab.symm
        exact Or.inr (by simp [r,ha,hu,hz0])
      · have he := edges ⟨a,ha⟩ ⟨b,hb⟩ hab
        rcases he with he | he
        · exact Or.inl (by simp [r,ha,hb]; omega)
        · exact Or.inr (by simp [r,ha,hb]; omega)
  · have all (a : V) : a=x := by by_contra ha; exact hn ⟨⟨a,ha⟩⟩
    exact ⟨⟨fun _ => 0,fun a b _ => (all a).trans (all b).symm⟩,rfl,
      fun _ => Fintype.card_pos_iff.mpr ⟨x⟩,fun a b h => False.elim (h.ne ((all a).trans (all b).symm))⟩
termination_by Fintype.card V
theorem path_layout {V : Type*} [Fintype V] (G : SimpleGraph V) (hd : DegreeTwo G) (hp : Peelable G) :
    ∃ p : V ≃ Fin (Fintype.card V), ∀a b, G.Adj a b → Consecutive (p a).val (p b).val := by
  classical
  cases isEmpty_or_nonempty V with
  | inl _ => exact ⟨Fintype.equivFin _,fun a => isEmptyElim a⟩
  | inr h =>
    obtain ⟨x,_,hx⟩ := hp Set.univ (by simp)
    obtain ⟨r,_,hr,he⟩ := anchored_layout G hd hp x hx
    obtain ⟨p,hp⟩ := compact_rank r hr
    exact ⟨p,fun a b hab => by rw [hp,hp]; exact he a b hab⟩
end PathFeedback
end
section
namespace PathFeedback

/-- Compress a labelling by distinct natural numbers to a permutation. -/
theorem order_rank {V : Type*} [Fintype V] (f : V ↪ ℕ) :
    ∃ e : V ≃ Fin (Fintype.card V), ∀ a b, (e a).val < (e b).val ↔ f a < f b := by
  let _ : LinearOrder V := LinearOrder.lift' f f.injective
  let e := (monoEquivOfFin V rfl).symm
  exact ⟨e.toEquiv, fun _ _ => e.lt_iff_lt⟩

/-- Orient pairs forward in a reference order, reversing a specified graph. -/
def orient {V : Type*} (ref : V ↪ ℕ) (flip : SimpleGraph V) : Tournament V where
  arc a b := ref a < ref b ∧ ¬flip.Adj a b ∨ ref b < ref a ∧ flip.Adj a b
  loopless := fun _ => by simp
  opposite := fun {a b} h => by
    have he := ref.injective.ne h
    rw [flip.adj_comm b a]
    by_cases hf : flip.Adj a b <;> simp [hf] <;> omega
def line (q : ℕ) : SimpleGraph (Fin q) where
  Adj a b := Consecutive a.val b.val
  symm := ⟨fun _ _ => Consecutive.symm⟩
  loopless := ⟨fun _ h => by rcases h with h|h <;> omega⟩
def block (q : ℕ) := orient (Fin.valEmbedding (n := q)) (line q)
theorem block_back {q : ℕ} (r : Fin q → ℕ) (a b : Fin q) (h : a.val < b.val) :
    (back (block q) r).Adj a b ↔
      if a.val+1=b.val then r a < r b else r b < r a := by
  have hn : ¬ b.val<a.val := by omega
  have hf : ¬ b.val+1=a.val := by omega
  change ((a.val<b.val ∧ ¬Consecutive a.val b.val ∨ b.val<a.val ∧ Consecutive a.val b.val) ∧ _ ∨
    (b.val<a.val ∧ ¬Consecutive b.val a.val ∨ a.val<b.val ∧ Consecutive b.val a.val) ∧ _) ↔ _
  by_cases he : a.val+1=b.val <;> simp [Consecutive,h,hn,hf,he]


/-- On four consecutive sites two successive backward bits alternate. If
both are absent, the outer sites of the triple are reversed. Their backward
edge forbids either of them from taking a further backward edge, forcing the
fourth site between them in the wrong order. -/
theorem four_bits (a b c d : ℕ) (bc : b ≠ c) (cd : c ≠ d)
    (m₁ : ¬ (a<b ∧ b<c)) (m₂ : ¬ (c<a ∧ d<a)) (m₃ : ¬ (c<a ∧ c<d))
    (m₄ : ¬ (b<c ∧ c<d)) (m₅ : ¬ (d<b ∧ a<b)) (m₆ : ¬ (d<b ∧ d<a)) :
    (a<b ↔ ¬b<c) ∧ (b<c ↔ ¬c<d) := by omega
theorem five_window (r : Fin 5 → ℕ) (hi : Function.Injective r)
    (hm : Matching (back (block 5) r)) :
    ((r 0<r 1 ↔ ¬r 1<r 2) ∧ (r 1<r 2 ↔ ¬r 2<r 3) ∧ (r 2<r 3 ↔ ¬r 3<r 4)) := by
  have pair (a b c : Fin 5) (h : b ≠ c) :
      ¬ ((back (block 5) r).Adj a b ∧ (back (block 5) r).Adj a c) :=
    fun ⟨hb,hc⟩ => h (hm a b c hb hc)
  have test (a b c d : Fin 5) (hab : a.val+1=b.val)
      (hbc : b.val+1=c.val) (hcd : c.val+1=d.val) :
      (r a<r b ↔ ¬r b<r c) ∧ (r b<r c ↔ ¬r c<r d) := by
    let G := back (block 5) r
    have adjacent (x y : Fin 5) (h : x.val+1=y.val) : G.Adj x y ↔ r x<r y := by
      rw [block_back _ _ _ (by omega)]
      simp [h]
    have distant (x y : Fin 5) (h : x.val+2≤y.val) : G.Adj x y ↔ r y<r x := by
      rw [block_back _ _ _ (by omega)]
      simp [show x.val+1≠y.val by omega]
    have e₁ := adjacent _ _ hab
    have e₂ := adjacent _ _ hbc
    have e₃ := adjacent _ _ hcd
    have e₄ := distant a c (by omega)
    have e₅ := distant a d (by omega)
    have e₆ := distant b d (by omega)
    have neq {x y : Fin 5} (h : x.val<y.val) : x≠y := fun e => (Nat.ne_of_lt h) (congrArg Fin.val e)
    apply four_bits _ _ _ _ (hi.ne (neq (by omega))) (hi.ne (neq (by omega)))
    · exact fun ⟨h,k⟩ => pair b a c (neq (by omega)) ⟨(e₁.mpr h).symm,e₂.mpr k⟩
    · exact fun ⟨h,k⟩ => pair a c d (neq (by omega)) ⟨e₄.mpr h,e₅.mpr k⟩
    · exact fun ⟨h,k⟩ => pair c a d (neq (by omega)) ⟨(e₄.mpr h).symm,e₃.mpr k⟩
    · exact fun ⟨h,k⟩ => pair c b d (neq (by omega)) ⟨(e₂.mpr h).symm,e₃.mpr k⟩
    · exact fun ⟨h,k⟩ => pair b d a (neq (by omega)).symm ⟨e₆.mpr h,(e₁.mpr k).symm⟩
    · exact fun ⟨h,k⟩ => pair d b a (neq (by omega)).symm ⟨(e₆.mpr h).symm,(e₅.mpr k).symm⟩
  have fst := test 0 1 2 3 rfl rfl rfl
  have snd := test 1 2 3 4 rfl rfl rfl
  exact ⟨fst.1,fst.2,snd.2⟩
end PathFeedback
end
section
namespace PathFeedback
theorem window_matching {q s : ℕ} (hs : s+5 ≤ q) (r : Fin q → ℕ)
    (hm : Matching (back (block q) r)) :
    Matching (back (block 5) (fun i => r ⟨s+i.val, by omega⟩)) := by
  let w (i : Fin 5) : Fin q := ⟨s+i.val,by omega⟩
  have inj : Function.Injective w := by
    intro a b he
    have h := congrArg Fin.val he
    apply Fin.ext
    simp [w] at h
    exact h
  have lift_forward (a b : Fin 5) (h : a.val<b.val) :
      (back (block 5) (r ∘ w)).Adj a b → (back (block q) r).Adj (w a) (w b) := by
    have hab : (w a).val<(w b).val := by simp [w,h]
    rw [block_back _ _ _ h,block_back _ _ _ hab]
    have hc : (w a).val+1=(w b).val ↔ a.val+1=b.val := by dsimp [w]; omega
    simp only [hc,Function.comp_apply,imp_self]
  have lift (a b : Fin 5) (h : (back (block 5) (r ∘ w)).Adj a b) :
      (back (block q) r).Adj (w a) (w b) := by
    rcases lt_trichotomy a b with he | rfl | he
    · exact lift_forward a b he h
    · exact False.elim (h.ne rfl)
    · exact (lift_forward b a he h.symm).symm
  intro a b c e f
  exact inj (hm (w a) (w b) (w c) (lift a b e) (lift a c f))

/-- Overlapping five-site windows force one parity throughout the entire block. -/
theorem block_alternates {q : ℕ} (hq : 5≤q) (r : Fin q → ℕ) (hi : Function.Injective r)
    (hm : Matching (back (block q) r)) :
    ∃ p : Fin 2, ∀ i (h : i+1<q),
      (r ⟨i,by omega⟩ < r ⟨i+1,h⟩ ↔ i%2 = p.val) := by
  let R (i : ℕ) := if h : i<q then r ⟨i,h⟩ else 0
  have step (i : ℕ) (h : i+2<q) : R i < R (i+1) ↔ ¬ R (i+1) < R (i+2) := by
    let s := min i (q-5)
    have hs : s+5≤q := by dsimp [s]; omega
    let w (j : Fin 5) : Fin q := ⟨s+j.val,by omega⟩
    have inj : Function.Injective (r ∘ w) := by
      apply hi.comp
      intro a b e
      have he := congrArg Fin.val e
      apply Fin.ext
      simpa [w] using he
    have hwin := five_window (r ∘ w) inj (window_matching hs r hm)
    have eqn (j : Fin 5) : (r ∘ w) j = R (s+j.val) := by simp [R,w,show s+j.val<q by omega]
    simp only [eqn] at hwin
    change ((_ ↔ _) ∧ (_ ↔ _) ∧ (_ ↔ _)) at hwin
    have hs0 : i=s ∨ i=s+1 ∨ i=s+2 := by dsimp [s]; omega
    rcases hs0 with he | he | he
    · simpa [he] using hwin.1
    · simpa [he,Nat.add_assoc] using hwin.2.1
    · simpa [he,Nat.add_assoc] using hwin.2.2
  let p : Fin 2 := if R 0 < R 1 then 0 else 1
  have base : R 0 < R 1 ↔ 0 = p.val := by by_cases h : R 0 < R 1 <;> simp [p,h]
  have form (i : ℕ) (h : i+1<q) : (R i < R (i+1) ↔ i%2=p.val) := by
    induction i with
    | zero => exact base
    | succ i ih =>
      have hrec := ih (by omega)
      have hstep := step i (by omega)
      have hp := p.isLt
      change R (i+1) < R (i+2) ↔ (i+1)%2=p.val
      omega
  refine ⟨p,fun i h => ?_⟩
  simpa [R,h,show i<q by omega] using form i h

/-- Natural-order coordinates with precisely the unwanted consecutive pairs
swapped. The spare unit in each slot keeps all assigned numbers distinct. -/
def altRank (p : Fin 2) (i : ℕ) : ℕ := 2*i + if i%2=p.val then 0 else 3
theorem alt_far (p : Fin 2) (a b : ℕ) (h : a+2≤b) : altRank p a < altRank p b := by
  unfold altRank
  split <;> split <;> omega
theorem alt_next (p : Fin 2) (i : ℕ) : altRank p i < altRank p (i+1) ↔ i%2=p.val := by
  have hp := p.isLt
  unfold altRank
  split <;> split <;> omega
theorem alt_injective (p : Fin 2) : Function.Injective (altRank p) := by
  intro a b he
  unfold altRank at he
  split at he <;> split at he <;> omega
end PathFeedback
end
section
namespace PathFeedback

/-- Each clause contains three signed literals. The value 1 is true, so a
positive literal has satisfying value 1 and a negative literal value 0. -/
structure Formula (n m : ℕ) where
  variableAt : Fin m × Fin 3 → Fin n
  sign : Fin m × Fin 3 → Fin 2
namespace Formula

variable {n m : ℕ} (F : Formula n m)
def Distinct := ∀ c, Function.Injective (fun j => F.variableAt (c,j))
def Satisfiable := ∃ A : Fin n → Fin 2, ∀ c, ∃ j, A (F.variableAt (c,j)) = F.sign (c,j)
abbrev Occ (v : Fin n) := {o : Fin m × Fin 3 // F.variableAt o = v}
def slot_inj : Function.Injective (fun o : Fin m × Fin 3 => 3*o.1.val+o.2.val) := by
  intro a b h
  dsimp at h
  apply Prod.ext <;> apply Fin.ext <;> omega

/-- Enumerate this variable's occurrences in input order. -/
def occIndex (v : Fin n) : F.Occ v ≃ Fin (Fintype.card (F.Occ v)) :=
  let _ : LinearOrder (F.Occ v) := LinearOrder.lift'
    (fun o => 3*o.val.1.val+o.val.2.val) (slot_inj.comp Subtype.val_injective)
  (monoEquivOfFin (F.Occ v) rfl).toEquiv.symm
def blockLen (v : Fin n) := 6 * Fintype.card (F.Occ v) + 5
abbrev Site := (v : Fin n) × Fin (F.blockLen v)

/-- The six labelled ports of a clause alternate left and right. -/
def half (i : Fin 6) : Fin 3 := ⟨i.val/2, by omega⟩
def mate : Fin 6 → Fin 6 := ![1,0,3,2,5,4]
def across : Fin 6 → Fin 6 := ![5,2,1,4,3,0]
theorem mates : ∀ i, half (mate i) = half i ∧ (mate i).val%2 ≠ i.val%2 ∧ mate (mate i) = i := by
  decide +kernel
def acrosses : ∀ i, half (across i) ≠ half i ∧ across (across i) = i := by
  decide +kernel
def sides (i j : Fin 6) : half i = half j → i.val%2 = j.val%2 → i=j := by
  intro h h'
  have e := congrArg Fin.val h
  dsimp [half] at e
  apply Fin.ext
  omega
theorem two_sides : ∀ i j, half i = half j → i = j ∨ j = mate i := by decide +kernel
theorem closed_six : ∀ S : Fin 6 → Bool, (∃ i, S i = true) →
    (∀ i, S i = true → S (mate i) = true ∧ S (across i) = true) → ∀ i, S i = true := by
  decide +kernel
def start (o : Fin m × Fin 3) : ℕ :=
  6*(F.occIndex (F.variableAt o) ⟨o,rfl⟩).val + (3-(F.sign o).val)
theorem port_arithmetic {N : ℕ} (v : Fin N) (s j : ℕ) :
    6*v.val+(3-s)+j%2 < 6*N+5 := by
  exact Nat.lt_of_le_of_lt
    (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 (Nat.le_of_lt v.isLt))
      (Nat.sub_le 3 s)) (Nat.le_of_lt_succ (Nat.mod_lt j (Nat.zero_lt_succ 1))))
    (Nat.lt_succ_self (6*N+4))
theorem port_fits (o : Fin m × Fin 3) (i : Fin 6) :
    F.start o + i.val%2 < F.blockLen (F.variableAt o) :=
  port_arithmetic (F.occIndex (F.variableAt o) ⟨o,rfl⟩) (F.sign o).val i.val
def port (c : Fin m) (i : Fin 6) : F.Site :=
  let o := (c,half i)
  ⟨F.variableAt o, ⟨F.start o + i.val%2,F.port_fits o i⟩⟩

@[simp] theorem port_var (c : Fin m) (i : Fin 6) : (F.port c i).1 = F.variableAt (c,half i) := rfl
theorem port_slot (c : Fin m) (i : Fin 6) : (F.port c i).2.val = F.start (c,half i)+i.val%2 := rfl
theorem occIndex_eq {a b : Fin m × Fin 3} (hv : F.variableAt a = F.variableAt b)
    (h : (F.occIndex (F.variableAt a) ⟨a,rfl⟩).val = (F.occIndex (F.variableAt b) ⟨b,rfl⟩).val) : a=b := by
  have rebase (o : Fin m × Fin 3) (v : Fin n) (e : F.variableAt o = v) :
      (F.occIndex (F.variableAt o) ⟨o,rfl⟩).val = (F.occIndex v ⟨o,e⟩).val := by cases e; rfl
  have e : (⟨a,rfl⟩ : F.Occ (F.variableAt a)) = ⟨b,hv.symm⟩ :=
    (F.occIndex _).injective (Fin.ext (h.trans (rebase b _ hv.symm)))
  exact congrArg Subtype.val e

/-- Equal or neighboring ports of the same block come from the same literal.
The spare positions on each side separate different occurrences. -/
def near_ports {c d : Fin m} {i j : Fin 6}
    (hv : (F.port c i).1 = (F.port d j).1)
    (hl : (F.port c i).2.val ≤ (F.port d j).2.val+1)
    (hr : (F.port d j).2.val ≤ (F.port c i).2.val+1) :
    c = d ∧ half i = half j := by
  rw [port_slot,port_slot] at hl hr
  simp only [start] at hl hr
  have h₁ := (F.sign (c,half i)).isLt
  have h₂ := (F.sign (d,half j)).isLt
  have h := F.occIndex_eq hv (by omega)
  exact Prod.mk.inj h
def port_injective : Function.Injective (fun p : Fin m × Fin 6 => F.port p.1 p.2) := by
  rintro ⟨c,i⟩ ⟨d,j⟩ e
  change F.port c i = F.port d j at e
  have h₁ : (F.port c i).1 = (F.port d j).1 := congrArg Sigma.fst e
  have h₂ := congrArg (fun s : F.Site => s.2.val) e
  change (F.port c i).2.val = (F.port d j).2.val at h₂
  obtain ⟨rfl,h⟩ := F.near_ports h₁ (by omega) (by omega)
  congr 1
  apply sides i j h
  rw [port_slot,port_slot,h] at h₂
  omega
theorem literal_parity (p : Fin 2) (o : Fin m × Fin 3) : F.start o % 2 = p.val ↔ p ≠ F.sign o := by
  have hs := (F.sign o).isLt
  have hp := p.isLt
  unfold start
  rw [← Fin.val_ne_iff]
  omega
def IsPort (s : F.Site) := ∃ p : Fin m × Fin 6, F.port p.1 p.2 = s

instance (s : F.Site) : Decidable (F.IsPort s) := inferInstanceAs (Decidable (∃ p : Fin m × Fin 6, F.port p.1 p.2 = s))
abbrev Leaf := {s : F.Site // ¬F.IsPort s}
abbrev Vertex := F.Site ⊕ (Fin n × Fin 5) ⊕ F.Leaf
def site (s : F.Site) : F.Vertex := Sum.inl s
def guard (v : Fin n) (j : Fin 5) : F.Vertex := Sum.inr (Sum.inl (v,j))
def leaf (s : F.Leaf) : F.Vertex := Sum.inr (Sum.inr s)
end Formula
end PathFeedback
end
section
namespace PathFeedback.Formula

variable {n m : ℕ} (F : Formula n m)
theorem site_ext (s t : F.Site) (hv : s.1=t.1) (hr : s.2.val=t.2.val) : s=t := by
  obtain ⟨v,i⟩ := s
  obtain ⟨w,j⟩ := t
  dsimp at hv hr
  subst w
  exact congrArg (Sigma.mk v) (Fin.ext hr)
def tag : F.Vertex → ℕ
  | .inl s => 2*s.1.val
  | .inr (.inl g) => 2*g.1.val+1
  | .inr (.inr l) => 2*n+l.val.1.val
def offset (f : F.Site → ℕ) : F.Vertex → ℕ
  | .inl s => f s
  | .inr (.inl g) => g.2.val
  | .inr (.inr l) => l.val.2.val
def stride (m : ℕ) := 36*m+20
def block_bound (v : Fin n) : F.blockLen v ≤ 18*m+5 := by
  have h := Fintype.card_subtype_le (fun o : Fin m × Fin 3 => F.variableAt o = v)
  simp only [Fintype.card_prod,Fintype.card_fin] at h
  dsimp [blockLen,Occ]
  omega
def code (f : F.Site → ℕ) (x : F.Vertex) := F.tag x * stride m + F.offset f x
def offset_lt (f : F.Site → ℕ) (h : ∀ s, f s < stride m) (x : F.Vertex) :
    F.offset f x < stride m := by
  rcases x with s | g | l
  · exact h s
  · have hg := g.2.isLt
    dsimp [offset,stride]
    omega
  · have hv := l.val.2.isLt
    have hb := F.block_bound l.val.1
    dsimp [offset,stride]
    omega
def code_lt_tags (f : F.Site → ℕ) (h : ∀ s, f s < stride m) {a b : F.Vertex}
    (hab : F.tag a < F.tag b) : F.code f a < F.code f b := by
  have ha := F.offset_lt _ h a
  have he := Nat.mul_le_mul_right (stride m) (Nat.succ_le_of_lt hab)
  rw [Nat.succ_mul] at he
  dsimp [code]
  omega
def code_injective (f : F.Site → ℕ) (h : ∀ s, f s < stride m)
    (hf : ∀ s t, s.1 = t.1 → f s = f t → s = t) : Function.Injective (F.code f) := by
  intro a b he
  have ht : F.tag a = F.tag b := by
    rcases lt_trichotomy (F.tag a) (F.tag b) with lt | eq | gt
    · exact False.elim ((F.code_lt_tags _ h lt).ne he)
    · exact eq
    · exact False.elim ((F.code_lt_tags _ h gt).ne he.symm)
  have hr : F.offset f a = F.offset f b := by simpa [code,ht] using he
  rcases a with s | g | l <;> rcases b with t | k | u <;> simp only [tag,offset] at ht hr
  · exact congrArg Sum.inl (hf _ _ (Fin.ext (by omega)) hr)
  · omega
  · have hs := s.1.isLt
    omega
  · omega
  · congr 2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext hr)
  · have hg := g.1.isLt
    omega
  · have ht' := t.1.isLt
    omega
  · have hk := k.1.isLt
    omega
  · congr 2
    exact Subtype.ext (F.site_ext _ _ (Fin.ext (by omega)) hr)
def natural (s : F.Site) : ℕ := s.2.val
def natural_lt (s : F.Site) : F.natural s < stride m := by
  have hb := F.block_bound s.1
  have hi := s.2.isLt
  dsimp [natural,stride]
  omega
def ref : F.Vertex ↪ ℕ := ⟨F.code F.natural,F.code_injective _ F.natural_lt (F.site_ext)⟩
def chosen (A : Fin n → Fin 2) (s : F.Site) : ℕ := altRank (A s.1) s.2.val
theorem chosen_lt (A : Fin n → Fin 2) (s : F.Site) : F.chosen A s < stride m := by
  have hi := s.2.isLt
  have hb := F.block_bound s.1
  dsimp [chosen,altRank,stride]
  split <;> omega
def order (A : Fin n → Fin 2) : F.Vertex ↪ ℕ :=
  ⟨F.code (F.chosen A),F.code_injective _ (F.chosen_lt A) (fun s t hv he => by
    apply F.site_ext _ _ hv
    apply alt_injective (A t.1)
    simpa [chosen,hv] using he)⟩
theorem ref_lt_tags {a b : F.Vertex} (h : F.tag a < F.tag b) : F.ref a < F.ref b :=
  F.code_lt_tags _ F.natural_lt h
theorem order_lt_tags (A : Fin n → Fin 2) {a b : F.Vertex} (h : F.tag a < F.tag b) :
    F.order A a < F.order A b := F.code_lt_tags _ (F.chosen_lt A) h
theorem ref_in_block (v : Fin n) (i j : Fin (F.blockLen v)) :
    F.ref (F.site ⟨v,i⟩) < F.ref (F.site ⟨v,j⟩) ↔ i.val < j.val := by simp [ref,code,site,offset,tag,natural]
theorem order_in_block (A : Fin n → Fin 2) (v : Fin n) (i j : Fin (F.blockLen v)) :
    F.order A (F.site ⟨v,i⟩) < F.order A (F.site ⟨v,j⟩) ↔ altRank (A v) i.val < altRank (A v) j.val := by
  simp [order,code,site,offset,tag,chosen]
end PathFeedback.Formula
end
section
namespace PathFeedback.Formula

variable {n m : ℕ} (F : Formula n m)
def Link (s t : F.Site) := ∃ c i, s = F.port c i ∧ t = F.port c (across i)
theorem link_symm {s t : F.Site} (h : F.Link s t) : F.Link t s := by
  obtain ⟨c,i,rfl,rfl⟩ := h
  exact ⟨c,across i,rfl,by rw [(acrosses i).2]⟩
theorem link_at (c : Fin m) (i : Fin 6) (s : F.Site) :
    F.Link (F.port c i) s ↔ s=F.port c (across i) := by
  constructor
  · rintro ⟨d,j,h,e⟩
    have hij : (c,i)=(d,j) := F.port_injective h
    cases hij
    exact e
  · exact fun h => ⟨c,i,rfl,h⟩
def ForcedAdj : F.Vertex → F.Vertex → Prop
  | .inl s, .inl t => F.Link s t
  | .inl s, .inr (.inr l) => s=l.val
  | .inr (.inr l), .inl s => s=l.val
  | _, _ => False
def forced : SimpleGraph F.Vertex where
  Adj := F.ForcedAdj
  symm := ⟨fun a b e => by
    rcases a with s | g | l <;> rcases b with t | k | u <;> first | exact e | exact F.link_symm e⟩
  loopless := ⟨fun a e => by
    rcases a with s | g | l
    · obtain ⟨c,i,rfl,h⟩ := e
      have he : (c,i)=(c,across i) := F.port_injective h
      exact (acrosses i).1 (congrArg half (Prod.mk.inj he).2.symm)
    · exact e
    · exact e⟩
theorem forced_port (c : Fin m) (i : Fin 6) (x : F.Vertex) :
    F.forced.Adj (F.site (F.port c i)) x ↔ x=F.site (F.port c (across i)) := by
  rcases x with s | g | l
  · simpa [site,forced,ForcedAdj] using F.link_at c i s
  · exact ⟨False.elim,fun h => by cases h⟩
  · exact ⟨fun h => False.elim (l.property ⟨(c,i),h⟩),fun h => by cases h⟩
theorem forced_nonport (s : F.Site) (h : ¬F.IsPort s) (x : F.Vertex) :
    F.forced.Adj (F.site s) x ↔ x=F.leaf ⟨s,h⟩ := by
  rcases x with t | g | l
  · exact ⟨fun ⟨c,i,e,_⟩ => False.elim (h ⟨(c,i),e.symm⟩),fun e => by cases e⟩
  · exact ⟨False.elim,fun e => by cases e⟩
  · change s=l.val ↔ Sum.inr (Sum.inr l) = F.leaf ⟨s,h⟩
    simp [leaf,Subtype.ext_iff,eq_comm]
theorem forced_leaf (l : F.Leaf) (x : F.Vertex) :
    F.forced.Adj (F.leaf l) x ↔ x=F.site l.val := by
  rcases x with s | g | u
  · simp [forced,ForcedAdj,leaf,site]
  · exact ⟨False.elim,fun h => by cases h⟩
  · exact ⟨False.elim,fun h => by cases h⟩
theorem forced_guard (g : Fin n × Fin 5) (x : F.Vertex) : ¬F.forced.Adj (F.guard g.1 g.2) x := by
  rcases x with s | k | l <;> exact id
theorem forced_matching : Matching F.forced := by
  intro v x y e f
  rcases v with s | g | l
  · by_cases h : F.IsPort s
    · obtain ⟨⟨c,i⟩,rfl⟩ := h
      exact ((F.forced_port c i x).mp e).trans ((F.forced_port c i y).mp f).symm
    · exact ((F.forced_nonport s h x).mp e).trans ((F.forced_nonport s h y).mp f).symm
  · exact False.elim (F.forced_guard g x e)
  · exact ((F.forced_leaf l x).mp e).trans ((F.forced_leaf l y).mp f).symm
theorem forced_tags (hF : F.Distinct) {a b : F.Vertex} (e : F.forced.Adj a b) : F.tag a ≠ F.tag b := by
  rcases a with s | g | l <;> rcases b with t | k | u <;> try exact False.elim e
  · obtain ⟨c,i,rfl,rfl⟩ := e
    change 2*(F.variableAt (c,half i)).val ≠ 2*(F.variableAt (c,half (across i))).val
    intro h
    have eq : F.variableAt (c,half i) = F.variableAt (c,half (across i)) := Fin.ext (by omega)
    exact (acrosses i).1 (hF c eq).symm
  · have hs := s.1.isLt
    dsimp [tag]
    omega
  · have ht := t.1.isLt
    dsimp [tag]
    omega

/-- The five guards after the earlier block lie strictly between the endpoints
of any cross-block forced edge in the increasing reference direction. -/
theorem guards_between {a b : F.Vertex} (e : F.forced.Adj a b)
    (hab : F.tag a < F.tag b) :
    ∃ v : Fin n, ∀ i : Fin 5, F.tag a < F.tag (F.guard v i) ∧ F.tag (F.guard v i) < F.tag b := by
  rcases a with s | g | l <;> rcases b with t | k | u <;> try exact False.elim e
  · exact ⟨s.1, fun i => by dsimp [tag,guard] at *; omega⟩
  · exact ⟨s.1, fun i => by have h := s.1.isLt; dsimp [tag,guard]; omega⟩
  · have h := t.1.isLt
    dsimp [tag] at hab
    omega
def InternalAdj : F.Vertex → F.Vertex → Prop
  | .inl s,.inl t => s.1=t.1 ∧ Consecutive s.2.val t.2.val
  | _,_ => False
def internal : SimpleGraph F.Vertex where
  Adj := F.InternalAdj
  symm := ⟨fun a b h => by
    rcases a with s | g | l <;> rcases b with t | k | u <;> first | exact h | exact ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun a h => by rcases a with s | g | l; rcases h.2 with h|h <;> omega; exact h; exact h⟩
theorem internal_tags {a b : F.Vertex} (e : F.internal.Adj a b) : F.tag a = F.tag b := by
  rcases a with s | g | l <;> rcases b with t | k | u <;> try exact False.elim e
  exact congrArg (fun v : Fin n => 2*v.val) e.1
def tournament : Tournament F.Vertex := orient F.ref (F.internal ⊔ F.forced)
end PathFeedback.Formula
end
section
namespace PathFeedback.Formula

variable {n m : ℕ} (F : Formula n m)
theorem cross_arc {a b : F.Vertex} (h : F.tag a < F.tag b) :
    F.tournament.arc a b ↔ ¬F.forced.Adj a b := by
  have hr := F.ref_lt_tags h
  have hn : ¬F.internal.Adj a b := fun e => h.ne (F.internal_tags e)
  change (_ ∧ ¬(F.internal.Adj a b ∨ F.forced.Adj a b) ∨ _ ∧ _) ↔ _
  simp [hr,hn,not_lt_of_ge hr.le]
theorem site_arc (hF : F.Distinct) (v : Fin n) (a b : Fin (F.blockLen v)) :
    F.tournament.arc (F.site ⟨v,a⟩) (F.site ⟨v,b⟩) ↔ (block (F.blockLen v)).arc a b := by
  have hn : ¬F.forced.Adj (F.site ⟨v,a⟩) (F.site ⟨v,b⟩) := fun e => F.forced_tags hF e rfl
  change (_ ∧ ¬(F.internal.Adj _ _ ∨ F.forced.Adj _ _) ∨ _ ∧ (F.internal.Adj _ _ ∨ F.forced.Adj _ _)) ↔ _
  simp only [hn,or_false,F.ref_in_block]
  simp [internal,InternalAdj,site,block,orient,line]
theorem site_back (hF : F.Distinct) (r : F.Vertex → ℕ) (v : Fin n) (a b : Fin (F.blockLen v)) :
    (back F.tournament r).Adj (F.site ⟨v,a⟩) (F.site ⟨v,b⟩) ↔
      (back (block _) (fun i => r (F.site ⟨v,i⟩))).Adj a b := by
  simp only [back,F.site_arc hF]
theorem three_of_five : ∀ f : Fin 5 → Bool, ∃ i j l,
    i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ f i = f j ∧ f i = f l := by decide +kernel
theorem forced_in_back (hF : F.Distinct) (r : F.Vertex ↪ ℕ)
    (hd : DegreeTwo (back F.tournament r)) : F.forced ≤ back F.tournament r := by
  intro a b e
  have forward (a b : F.Vertex) (e : F.forced.Adj a b) (hab : F.tag a < F.tag b) :
      (back F.tournament r).Adj a b := by
    have ab : F.tournament.arc b a := (F.tournament.opposite (e.ne.symm)).mpr
      (fun h => (F.cross_arc hab).mp h e)
    refine Or.inr ⟨ab, ?_⟩
    by_contra! inv
    have lt : r b < r a := lt_of_le_of_ne inv (r.injective.ne e.ne.symm)
    obtain ⟨v,hv⟩ := F.guards_between e hab
    let g (i : Fin 5) := F.guard v i
    have inj : Function.Injective g := by intro i j eq; simpa [g,guard] using eq
    have adjA (i : Fin 5) (h : r (g i) < r a) : (back F.tournament r).Adj a (g i) :=
      Or.inl ⟨(F.cross_arc (hv i).1).mpr (fun eg => F.forced_guard (v,i) a eg.symm),h⟩
    have adjB (i : Fin 5) (h : ¬ r (g i) < r a) : (back F.tournament r).Adj b (g i) :=
      Or.inr ⟨(F.cross_arc (hv i).2).mpr (F.forced_guard (v,i) b),by omega⟩
    let flag (i : Fin 5) := decide (r (g i) < r a)
    obtain ⟨i,j,l,ij,il,jl,eq₁,eq₂⟩ := three_of_five flag
    by_cases h : r (g i) < r a
    · have hj : r (g j) < r a := of_decide_eq_true (eq₁.symm.trans (decide_eq_true h))
      have hl : r (g l) < r a := of_decide_eq_true (eq₂.symm.trans (decide_eq_true h))
      rcases hd _ _ _ _ (adjA i h) (adjA j hj) (adjA l hl) with z|z|z
      exacts [ij (inj z),il (inj z),jl (inj z)]
    · have hj : ¬r (g j) < r a := of_decide_eq_false (eq₁.symm.trans (decide_eq_false h))
      have hl : ¬r (g l) < r a := of_decide_eq_false (eq₂.symm.trans (decide_eq_false h))
      rcases hd _ _ _ _ (adjB i h) (adjB j hj) (adjB l hl) with z|z|z
      exacts [ij (inj z),il (inj z),jl (inj z)]
  rcases lt_or_gt_of_ne (F.forced_tags hF e) with h|h
  · exact forward a b e h
  · exact (forward b a e.symm h).symm
theorem site_mate_external (hF : F.Distinct) (s : F.Site) :
    ∃ y, F.forced.Adj (F.site s) y ∧ F.tag (F.site s) ≠ F.tag y := by
  by_cases h : F.IsPort s
  · obtain ⟨⟨c,i⟩,rfl⟩ := h
    have e := (F.forced_port c i _).mpr rfl
    exact ⟨_,e,F.forced_tags hF e⟩
  · have e := (F.forced_nonport s h _).mpr rfl
    exact ⟨_,e,F.forced_tags hF e⟩
theorem block_matching (hF : F.Distinct) (r : F.Vertex ↪ ℕ)
    (hd : DegreeTwo (back F.tournament r)) (v : Fin n) :
    Matching (back (block (F.blockLen v)) (fun i => r (F.site ⟨v,i⟩))) := by
  intro x a b ea eb
  obtain ⟨y,e,neq⟩ := F.site_mate_external hF ⟨v,x⟩
  rcases hd _ _ _ _ ((F.site_back hF r v x a).mpr ea) ((F.site_back hF r v x b).mpr eb)
    (F.forced_in_back hF r hd e) with eq|eq|eq
  · simpa [site] using eq
  · exact False.elim (neq ((show F.tag (F.site ⟨v,x⟩) = F.tag (F.site ⟨v,a⟩) from rfl).trans (congrArg F.tag eq)))
  · exact False.elim (neq ((show F.tag (F.site ⟨v,x⟩) = F.tag (F.site ⟨v,b⟩) from rfl).trans (congrArg F.tag eq)))
end PathFeedback.Formula
end
section
namespace PathFeedback.Formula

variable {n m : ℕ} (F : Formula n m)
def lo (j : Fin 3) : Fin 6 := ⟨2*j.val,by omega⟩
def hi (j : Fin 3) : Fin 6 := ⟨2*j.val+1,by omega⟩
theorem endpoints (j : Fin 3) :
    half (lo j) = j ∧ half (hi j) = j ∧ (lo j).val%2=0 ∧ (hi j).val%2=1 ∧
    mate (lo j)=hi j ∧ mate (hi j)=lo j := by revert j; decide +kernel
theorem at_endpoint (i : Fin 6) : i=lo (half i) ∨ i=hi (half i) := by revert i; decide +kernel
def Pattern (r : F.Vertex → ℕ) (A : Fin n → Fin 2) := ∀ v i (h : i+1 < F.blockLen v),
  (r (F.site ⟨v,⟨i,by omega⟩⟩) < r (F.site ⟨v,⟨i+1,h⟩⟩) ↔ i%2 = (A v).val)
theorem site_inj (v : Fin n) : Function.Injective (fun i : Fin (F.blockLen v) => F.site ⟨v,i⟩) := by
  intro i j h
  simpa [site] using h
theorem exists_pattern (hF : F.Distinct) (r : F.Vertex ↪ ℕ) (hd : DegreeTwo (back F.tournament r)) :
    ∃ A, F.Pattern r A := by
  have h (v : Fin n) := block_alternates (q := F.blockLen v) (by simp [blockLen])
    (fun i => r (F.site ⟨v,i⟩)) (r.injective.comp (F.site_inj v)) (F.block_matching hF r hd v)
  choose A hA using h
  exact ⟨A,hA⟩
theorem chosen_pattern (A : Fin n → Fin 2) : F.Pattern (F.order A) A := by
  intro v i hi
  exact (F.order_in_block A v _ _).trans (alt_next (A v) i)
theorem literal_pair (hF : F.Distinct) (r : F.Vertex → ℕ) (A : Fin n → Fin 2)
    (hr : F.Pattern r A) (c : Fin m) (j : Fin 3) :
    (back F.tournament r).Adj (F.site (F.port c (lo j))) (F.site (F.port c (hi j))) ↔
      A (F.variableAt (c,j)) ≠ F.sign (c,j) := by
  obtain ⟨elo,ehi,z,o,_,_⟩ := endpoints j
  let v := F.variableAt (c,j)
  let i := F.start (c,j)
  have lim : i+1<F.blockLen v := by
    have h := (F.port c (hi j)).2.isLt
    rw [F.port_slot,ehi,o] at h
    simpa [v,ehi] using h
  have L : F.port c (lo j)=⟨v,⟨i,by omega⟩⟩ := F.site_ext _ _ (by simp [v,elo]) (by simp [i,F.port_slot,elo,z])
  have R : F.port c (hi j)=⟨v,⟨i+1,lim⟩⟩ := F.site_ext _ _ (by simp [v,ehi]) (by simp [i,F.port_slot,ehi,o])
  rw [L,R,F.site_back hF,block_back _ _ _ (show i<i+1 by omega)]
  simp only [ite_true]
  exact (hr v i lim).trans (F.literal_parity (A v) (c,j))
theorem literal_mate (hF : F.Distinct) (r : F.Vertex → ℕ) (A : Fin n → Fin 2)
    (hr : F.Pattern r A) (c : Fin m) (i : Fin 6) :
    (back F.tournament r).Adj (F.site (F.port c i)) (F.site (F.port c (mate i))) ↔
      A (F.variableAt (c,half i)) ≠ F.sign (c,half i) := by
  let j := half i
  change _ ↔ A (F.variableAt (c,j)) ≠ F.sign (c,j)
  have h := F.literal_pair hF r A hr c j
  obtain ⟨_,_,_,_,mh,ml⟩ := endpoints j
  rcases at_endpoint i with e|e
  · change i=lo j at e
    rw [e,mh]
    exact h
  · change i=hi j at e
    rw [e,ml,SimpleGraph.adj_comm]
    exact h
def portVertex (c : Fin m) (i : Fin 6) := F.site (F.port c i)
theorem portV_inj (c : Fin m) : Function.Injective (F.portVertex c) := by
  intro i j h
  have e : (c,i)=(c,j) := F.port_injective (Sum.inl.inj h)
  exact (Prod.mk.inj e).2
theorem mates_distinct (i : Fin 6) : mate i ≠ across i := by revert i; decide +kernel
theorem necessary (hF : F.Distinct) : PathFeedbackSet F.tournament → F.Satisfiable := by
  rintro ⟨r,p,h⟩
  let r' := r.toEmbedding.trans Fin.valEmbedding
  let p' := p.toEmbedding.trans Fin.valEmbedding
  let G := back F.tournament r'
  have hd : DegreeTwo G := two_of_path _ p' h
  have peel : Peelable G := peel_of_path _ p' h
  obtain ⟨A,hA⟩ := F.exists_pattern hF r' hd
  refine ⟨A,fun c => ?_⟩
  by_contra! falseClause
  let S := Set.range (F.portVertex c)
  obtain ⟨_,⟨i,rfl⟩,he⟩ := peel S ⟨_,0,rfl⟩
  have ep : G.Adj (F.portVertex c i) (F.portVertex c (mate i)) :=
    (F.literal_mate hF r' A hA c i).mpr (falseClause (half i))
  have ef : G.Adj (F.portVertex c i) (F.portVertex c (across i)) :=
    F.forced_in_back hF r' hd ((F.forced_port c i _).mpr rfl)
  exact mates_distinct i (F.portV_inj c (he _ ⟨_,rfl⟩ _ ⟨_,rfl⟩ ep ef))
end PathFeedback.Formula
end
section
namespace PathFeedback.Formula

variable {n m : ℕ} (F : Formula n m)
def Picks (p : Fin 2) (i j : ℕ) := (i+1=j ∧ i%2=p.val) ∨ (j+1=i ∧ j%2=p.val)
theorem Picks.symm {p : Fin 2} {i j : ℕ} (h : Picks p i j) : Picks p j i := Or.symm h
theorem Picks.unique {p : Fin 2} {i j k : ℕ} (h : Picks p i j) (g : Picks p i k) : j=k := by
  rcases h with h|h <;> rcases g with g|g <;> omega
def selected (A : Fin n → Fin 2) : F.Vertex → F.Vertex → Prop
  | .inl s,.inl t => s.1=t.1 ∧ Picks (A s.1) s.2.val t.2.val
  | _,_ => False
theorem selected_symm (A : Fin n → Fin 2) {a b : F.Vertex} (h : F.selected A a b) :
    F.selected A b a := by
  rcases a with s | g | l <;> rcases b with t | k | u <;> try exact False.elim h
  obtain ⟨e,p⟩ := h
  exact ⟨e.symm,by simpa only [← congrArg A e] using p.symm⟩
theorem selected_matching (A : Fin n → Fin 2) {a b d : F.Vertex} (e : F.selected A a b)
    (h : F.selected A a d) : b=d := by
  rcases a with s | g | l <;> rcases b with t | k | u <;> rcases d with w | z | q <;> first
    | exact False.elim e | exact False.elim h
    | exact congrArg Sum.inl (F.site_ext _ _ (e.1.symm.trans h.1) (Picks.unique e.2 h.2))
theorem alt_back {q : ℕ} (p : Fin 2) (i j : Fin q) :
    (back (block q) (fun v => altRank p v.val)).Adj i j ↔ Picks p i.val j.val := by
  have forward (a b : Fin q) (lt : a.val<b.val) :
      (back (block q) (fun v => altRank p v.val)).Adj a b ↔ Picks p a.val b.val := by
    rw [block_back _ _ _ lt]
    by_cases eq : a.val+1=b.val
    · simp only [eq,ite_true]
      rw [← eq,alt_next]
      unfold Picks
      omega
    · simp only [if_neg eq]
      have off := alt_far p _ _ (show a.val+2≤b.val by omega)
      unfold Picks
      omega
  rcases lt_trichotomy i j with e|rfl|e
  · exact forward _ _ e
  · simp [Picks]
  · rw [SimpleGraph.adj_comm,forward _ _ e]
    exact ⟨Picks.symm,Picks.symm⟩
theorem same_block_chosen (hF : F.Distinct) (A : Fin n → Fin 2) (v : Fin n)
    (i j : Fin (F.blockLen v)) :
    (back F.tournament (F.order A)).Adj (F.site ⟨v,i⟩) (F.site ⟨v,j⟩) ↔
    Picks (A v) i.val j.val := by
  rw [F.site_back hF]
  have eq : (back (block (F.blockLen v)) (fun i => F.order A (F.site ⟨v,i⟩))).Adj i j ↔
      (back (block _) (fun k => altRank (A v) k.val)).Adj i j := by
    simp only [back, F.order_in_block]
  exact eq.trans (alt_back _ _ _)
theorem chosen_edges (hF : F.Distinct) (A : Fin n → Fin 2) {a b : F.Vertex}
    (e : (back F.tournament (F.order A)).Adj a b) : F.forced.Adj a b ∨ F.selected A a b := by
  have cross (x y : F.Vertex) (lt : F.tag x < F.tag y)
      (h : (back F.tournament (F.order A)).Adj x y) : F.forced.Adj x y := by
    have ord := F.order_lt_tags A lt
    rcases h with h | h
    · exact False.elim (ord.not_gt h.2)
    · by_contra hn
      exact (F.tournament.opposite (fun eq => lt.ne (congrArg F.tag eq))).mp ((F.cross_arc lt).mpr hn) h.1
  rcases lt_trichotomy (F.tag a) (F.tag b) with lt|same|gt
  · exact Or.inl (cross _ _ lt e)
  · have unchanged (x y : F.Vertex) (hx : F.order A x=F.ref x) (hy : F.order A y=F.ref y)
        (ad : (back F.tournament (F.order A)).Adj x y) : F.internal.Adj x y ∨ F.forced.Adj x y := by
      rcases ad with ⟨h,l⟩|⟨h,l⟩
      · rw [hx,hy] at l
        exact h.elim (fun z => False.elim (l.not_gt z.1)) (fun z => z.2)
      · rw [hx,hy] at l
        exact h.elim (fun z => False.elim (l.not_gt z.1)) (fun z => (SimpleGraph.adj_comm _ _ _).mp z.2)
    rcases a with ⟨v,i⟩ | g | l <;> rcases b with ⟨w,j⟩ | k | u
    · have eq : v=w := Fin.ext (by dsimp [tag] at same; omega)
      subst w
      exact Or.inr ⟨rfl,(F.same_block_chosen hF A v i j).mp e⟩
    · dsimp [tag] at same; omega
    · have hv := v.isLt; dsimp [tag] at same; omega
    · dsimp [tag] at same; omega
    · exact Or.inl ((unchanged _ _ rfl rfl e).resolve_left id)
    · exact Or.inl ((unchanged _ _ rfl rfl e).resolve_left id)
    · have hw := w.isLt; dsimp [tag] at same; omega
    · exact Or.inl ((unchanged _ _ rfl rfl e).resolve_left id)
    · exact Or.inl ((unchanged _ _ rfl rfl e).resolve_left id)
  · exact Or.inl (cross b a gt e.symm).symm
theorem chosen_degree (hF : F.Distinct) (A : Fin n → Fin 2) : DegreeTwo (back F.tournament (F.order A)) := by
  intro x a b c ea eb ec
  rcases F.chosen_edges hF A ea with ea|ea <;> rcases F.chosen_edges hF A eb with eb|eb <;>
    rcases F.chosen_edges hF A ec with ec|ec <;> first
    | exact Or.inl (F.forced_matching _ _ _ ea eb)
    | exact Or.inr (Or.inl (F.forced_matching _ _ _ ea ec))
    | exact Or.inr (Or.inr (F.forced_matching _ _ _ eb ec))
    | exact Or.inl (F.selected_matching A ea eb)
    | exact Or.inr (Or.inl (F.selected_matching A ea ec))
    | exact Or.inr (Or.inr (F.selected_matching A eb ec))
end PathFeedback.Formula
end
section
namespace PathFeedback.Formula

variable {n m : ℕ} (F : Formula n m)
theorem chosen_peel (hF : F.Distinct) (A : Fin n → Fin 2)
    (satisfies : ∀ c, ∃ j, A (F.variableAt (c,j)) = F.sign (c,j)) :
    Peelable (back F.tournament (F.order A)) := by
  classical
  let G := back F.tournament (F.order A)
  intro S hS
  by_contra! noEnd
  have two (x) (hx : x ∈ S) :
      ∃ a ∈ S, ∃ b ∈ S, G.Adj x a ∧ G.Adj x b ∧ a≠b := by
    have h := noEnd x hx
    simpa only [EndIn,not_forall,exists_prop,Classical.not_imp] using h
  have both (x) (hx : x∈S) :
      (∃ a ∈ S, F.forced.Adj x a) ∧ (∃ b ∈ S, G.Adj x b ∧ F.selected A x b) := by
    obtain ⟨a,ha,b,hb,ea,eb,ne⟩ := two x hx
    rcases F.chosen_edges hF A ea with u|u <;> rcases F.chosen_edges hF A eb with w|w
    · exact False.elim (ne (F.forced_matching _ _ _ u w))
    · exact ⟨⟨a,ha,u⟩,b,hb,eb,w⟩
    · exact ⟨⟨b,hb,w⟩,a,ha,ea,u⟩
    · exact False.elim (ne (F.selected_matching A u w))
  have onlyPorts (x) (hx : x∈S) : ∃ c i, x=F.portVertex c i := by
    rcases x with s | g | l
    · by_cases hs : F.IsPort s
      · obtain ⟨⟨c,i⟩,rfl⟩ := hs
        exact ⟨_,_,rfl⟩
      · obtain ⟨a,ha,ea⟩ := (both _ hx).1
        have he := (F.forced_nonport s hs a).mp ea
        subst a
        obtain ⟨b,hb,eb,sel⟩ := (both _ ha).2
        cases b <;> exact False.elim sel
    · obtain ⟨_,_,ed⟩ := (both _ hx).1
      exact False.elim (F.forced_guard g _ ed)
    · obtain ⟨b,_,_,ed⟩ := (both _ hx).2
      cases b <;> exact False.elim ed
  obtain ⟨x,hx⟩ := hS
  obtain ⟨c,i,rfl⟩ := onlyPorts x hx
  have closed (i : Fin 6) (hi : F.portVertex c i ∈ S) :
      F.portVertex c (across i)∈S ∧
      F.portVertex c (mate i)∈S ∧ G.Adj (F.portVertex c i) (F.portVertex c (mate i)) := by
    obtain ⟨⟨a,ha,ea⟩,⟨b,hb,eb,sel⟩⟩ := both _ hi
    refine ⟨?_,?_⟩
    · change F.site (F.port c (across i)) ∈ S
      rwa [← (F.forced_port c i a).mp ea]
    obtain ⟨d,j,rfl⟩ := onlyPorts _ hb
    obtain ⟨hv,adj⟩ : (F.port c i).1=(F.port d j).1 ∧
        Picks (A (F.port c i).1) (F.port c i).2.val (F.port d j).2.val := sel
    have sides : (F.port c i).2.val ≤ (F.port d j).2.val+1 ∧
        (F.port d j).2.val ≤ (F.port c i).2.val+1 := by rcases adj with e|e <;> omega
    obtain ⟨rfl,hj⟩ := F.near_ports hv sides.1 sides.2
    rcases two_sides j i hj.symm with rfl|rfl
    · exact False.elim (eb.ne rfl)
    · simpa only [(mates j).2.2] using And.intro hb eb
  have all : ∀ j, F.portVertex c j ∈ S := by
    let flag (j : Fin 6) := decide (F.portVertex c j ∈ S)
    have h := closed_six flag ⟨i,decide_eq_true hx⟩ (fun j hj => by
      obtain ⟨u,v,_⟩ := closed j (of_decide_eq_true hj)
      exact ⟨decide_eq_true v,decide_eq_true u⟩)
    exact fun j => of_decide_eq_true (h j)
  obtain ⟨j,good⟩ := satisfies c
  have bad := (F.literal_mate hF (F.order A) A (F.chosen_pattern A) c (lo j)).mp
    (closed _ (all (lo j))).2.2
  exact bad (by simpa only [(endpoints j).1] using good)
theorem back_compress {V : Type} (T : Tournament V) (r s : V → ℕ)
    (h : ∀ a b, r a < r b ↔ s a < s b) : back T r = back T s := by
  ext a b
  simp only [back,h]

/-- Correctness of the reduction on every signed three-distinct-variable-per-clause instance.
The tournament comes with an explicit order of backward degree at most two. -/
theorem reduction (hF : F.Distinct) :
    (PathFeedbackSet F.tournament ↔ F.Satisfiable) ∧
    ∃ r : F.Vertex ≃ Fin (Fintype.card F.Vertex), DegreeTwo (back F.tournament (fun v => (r v).val)) := by
  constructor
  · refine ⟨F.necessary hF,?_⟩
    rintro ⟨A,h⟩
    obtain ⟨r,hr⟩ := order_rank (F.order A)
    obtain ⟨p,hp⟩ := path_layout _ (F.chosen_degree hF A) (F.chosen_peel hF A h)
    exact ⟨r,p,fun x y e => hp x y (by rwa [back_compress F.tournament _ _ hr] at e)⟩
  · let A : Fin n → Fin 2 := fun _ => 0
    obtain ⟨r,hr⟩ := order_rank (F.order A)
    exact ⟨r,by rw [back_compress F.tournament _ _ hr]; exact F.chosen_degree hF A⟩

/-- Polynomial vertex bound. Listing every tournament arc takes at most the
square of this bound; all index operations in the construction are finite. -/
theorem size_bound :
    Fintype.card F.Vertex ≤ 2 * n * (18*m+5) + 5*n := by
  have h := Fintype.card_subtype_le (fun s : F.Site => ¬F.IsPort s)
  have sites : Fintype.card F.Site ≤ n*(18*m+5) := by
    simp only [Site,Fintype.card_sigma,Fintype.card_fin]
    calc ∑ v : Fin n, F.blockLen v ≤ ∑ _v : Fin n, (18*m+5) :=
           Finset.sum_le_sum (fun v _ => F.block_bound v)
         _ = _ := by simp
  simp only [Vertex,Leaf,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  rw [Nat.mul_assoc 2 n, Nat.mul_comm n 5]
  omega
end PathFeedback.Formula

end
