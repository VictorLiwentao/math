module

public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Tauto
public import Mathlib.Order.Minimal
public import Mathlib.Data.Fintype.Order

@[expose] public section

section

namespace FairSplits
variable {V : Type*} [DecidableEq V]

/-- A homogeneous cross cut of a two-colored complete graph. -/
structure Cut (g : V → V → Bool) (S A B : Finset V) (t : Bool) : Prop where
  left : A.Nonempty
  right : B.Nonempty
  union : A ∪ B = S
  separate : ∀ a ∈ A, a ∉ B
  cross : ∀ a ∈ A, ∀ b ∈ B, g a b = t

def Split (g : V → V → Bool) (S : Finset V) := ∃ A B t, Cut g S A B t

def Obstruct (g : V → V → Bool) (S : Finset V) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S, ∃ t,
    g a b = t ∧ g b c = t ∧ g c d = t ∧ g a c ≠ t ∧ g a d ≠ t ∧ g b d ≠ t

theorem crossing {g : V → V → Bool} {S : Finset V} (ns : ¬Split g S)
    (X : Finset V) (hX : X ⊆ S) (ne : X.Nonempty) (more : ∃ q ∈ S, q ∉ X) (t : Bool) :
    ∃ x ∈ X, ∃ y ∈ S, y ∉ X ∧ g x y ≠ t := by
  classical
  by_contra! h
  apply ns
  obtain ⟨q,hq,hqx⟩ := more
  exact ⟨X,S\X,t,ne,⟨q,Finset.mem_sdiff.mpr ⟨hq,hqx⟩⟩,Finset.union_sdiff_of_subset hX,
    fun _ hx hi => (Finset.mem_sdiff.mp hi).2 hx,
    fun x hx y hy => h x hx y (Finset.mem_sdiff.mp hy).1 (Finset.mem_sdiff.mp hy).2⟩

theorem obstruction_of_side {g : V → V → Bool} (sym : ∀ a b, g a b = g b a)
    {v : V} {A B : Finset V} {t : Bool}
    (sep : ∀ a ∈ A, a ∉ B) (cr : ∀ a ∈ A, ∀ b ∈ B, g a b=t)
    (nb : B.Nonempty) (hv : v ∉ A ∪ B) (ns : ¬ Split g (insert v (A∪B)))
    (z : V) (hz : z ∈ A) (hvz : g v z=t) :
    Obstruct g (insert v (A∪B)) := by
  classical
  let X := A.filter (fun x => g v x=t)
  have incl : X ⊆ insert v (A∪B) := fun _ hx =>
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_filter.mp hx).1)
  have vnx : v ∉ X := fun hx => hv (Finset.mem_union_left _ (Finset.mem_filter.mp hx).1)
  obtain ⟨x,hx,y,hy,yn,hxy⟩ := crossing ns X incl ⟨z,Finset.mem_filter.mpr ⟨hz,hvz⟩⟩
    ⟨v,by simp,vnx⟩ t
  obtain ⟨xa,vx⟩ := Finset.mem_filter.mp hx
  have ya : y ∈ A := by
    rcases Finset.mem_insert.mp hy with rfl | ab
    · exact False.elim (hxy ((sym x y).trans vx))
    · exact (Finset.mem_union.mp ab).resolve_right (fun yb => hxy (cr x xa y yb))
  have vy : g v y ≠ t := fun h => yn (Finset.mem_filter.mpr ⟨ya,h⟩)
  obtain ⟨b,hb,q,hq,qn,bq⟩ := crossing ns B (fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
    nb ⟨v,by simp,fun h => hv (Finset.mem_union_right _ h)⟩ t
  have eq : q=v := (Finset.mem_insert.mp hq).resolve_right (fun h =>
    bq ((sym b q).trans (cr q ((Finset.mem_union.mp h).resolve_right qn) b hb)))
  subst q
  exact ⟨v,by simp,x,incl hx,b,by simp [hb],y,hy,t,vx,cr x xa b hb,(sym b y).trans (cr y ya b hb),
    fun e => bq ((sym b v).trans e),vy,hxy⟩

theorem decompose {g : V → V → Bool} (sym : ∀ a b, g a b = g b a)
    (S : Finset V) (free : ¬Obstruct g S) (size : 2 ≤ S.card) : Split g S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at size
  | @insert v S hv ih =>
    by_cases large : 2 ≤ S.card
    · have sub : ¬Obstruct g S := by
        rintro ⟨a,ha,b,hb,c,hc,d,hd,t,p⟩
        exact free ⟨a,by simp [ha],b,by simp [hb],c,by simp [hc],d,by simp [hd],t,p⟩
      obtain ⟨A,B,t,cut⟩ := ih sub large
      obtain ⟨na,nb,uni,dis,cr⟩ := cut
      subst S
      by_contra ns
      obtain ⟨z,hz,y,hy,yn,ne⟩ := crossing ns {v} (by simp) (by simp)
        (by obtain ⟨a,ha⟩ := na
            exact ⟨a,by simp [ha],fun h => hv (by simpa [Finset.mem_singleton.mp h] using Finset.mem_union_left B ha)⟩) (!t)
      have ez := Finset.mem_singleton.mp hz
      subst z
      have vy : g v y = t := by cases t <;> cases hy' : g v y <;> simp_all
      have ab := (Finset.mem_insert.mp hy).resolve_left (fun e => yn (by simp [e]))
      rcases Finset.mem_union.mp ab with ya|yb
      · exact free (obstruction_of_side sym dis cr nb hv ns y ya vy)
      · rw [Finset.union_comm A B] at free ns hv
        exact free (obstruction_of_side sym (fun b hb a => dis b a hb)
          (fun b hb a ha => (sym b a).trans (cr a ha b hb)) na hv ns y yb vy)
    · have one : S.card=1 := by rw [Finset.card_insert_of_notMem hv] at size; omega
      obtain ⟨w,rfl⟩ := Finset.card_eq_one.mp one
      refine ⟨{v},{w},g v w,by simp,by simp,by simp,?_,?_⟩
      · simpa using hv
      · simp

end FairSplits

end

section

namespace FairOrder
variable {V : Type*} [PartialOrder V] [DecidableEq V] [DecidableLT V]

def comparable (x y : V) := x < y ∨ y < x

instance (x y : V) : Decidable (comparable x y) := inferInstanceAs (Decidable (x<y ∨ y<x))

def graph (x y : V) := decide (comparable x y)

theorem symmetric_graph (x y : V) : graph x y = graph y x := by
  exact decide_eq_decide.mpr or_comm

/-- An induced N has the three given comparabilities and no others among the
four vertices. Their distinctness also follows from these conditions. -/
def NFree (S : Finset V) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a<b → c<b → c<d →
    ¬comparable a c → ¬comparable a d → ¬comparable b d → False

theorem path_forbidden {S : Finset V} (free : NFree S)
    {a b c d : V} (ha : a∈S) (hb : b∈S) (hc : c∈S) (hd : d∈S)
    (ab : comparable a b) (bc : comparable b c) (cd : comparable c d)
    (ac : ¬comparable a c) (ad : ¬comparable a d) (bd : ¬comparable b d) : False := by
  rcases ab with ab | ba
  · have cb := bc.resolve_left (fun e => ac (Or.inl (ab.trans e)))
    exact free a ha b hb c hc d hd ab cb (cd.resolve_right (fun e => bd (Or.inr (e.trans cb)))) ac ad bd
  · have bc' := bc.resolve_right (fun e => ac (Or.inr (e.trans ba)))
    have dc := cd.resolve_left (fun e => bd (Or.inl (bc'.trans e)))
    exact free d hd c hc b hb a ha dc bc' ba
      (fun e => bd (Or.symm e)) (fun e => ad (Or.symm e)) (fun e => ac (Or.symm e))

theorem avoid_iff (S : Finset V) : NFree S ↔ ¬FairSplits.Obstruct graph S := by
  constructor
  · rintro h ⟨a,ha,b,hb,c,hc,d,hd,t,ab,bc,cd,ac,ad,bd⟩
    cases t <;> simp [graph] at ab bc cd ac ad bd
    · exact path_forbidden h hc ha hd hb (Or.symm ac) ad (Or.symm bd) cd (fun p => bc (Or.symm p)) ab
    · exact path_forbidden h ha hb hc hd ab bc cd ac ad bd
  · intro h a ha b hb c hc d hd ab cb cd ac ad bd
    apply h
    exact ⟨a,ha,b,hb,c,hc,d,hd,true,decide_eq_true (Or.inl ab),decide_eq_true (Or.inr cb),
      decide_eq_true (Or.inl cd),fun e => ac (of_decide_eq_true e),fun e => ad (of_decide_eq_true e),
      fun e => bd (of_decide_eq_true e)⟩

inductive Join (A B : Finset V) : Prop where
  | parallel (inc : ∀ a ∈ A, ∀ b ∈ B, ¬comparable a b)
  | series (cross : ∀ a ∈ A, ∀ b ∈ B, a<b)

def Decomposes (S : Finset V) : Prop :=
  ∃ A B : Finset V, A.Nonempty ∧ B.Nonempty ∧ A ∪ B = S ∧ (∀ a ∈ A, a ∉ B) ∧ Join A B

theorem ordered_cut {S A B : Finset V} {x : V} (minx : ∀ y∈S, ¬y<x)
    (xa : x∈A) (na : B.Nonempty) (uni : A ∪ B = S)
    (comp : ∀ a∈A, ∀ b∈B, comparable a b) : Decomposes S := by
  classical
  let L := A.filter (fun a => ∀ b∈B, a<b)
  have small : L ⊆ S := fun _ hm => uni ▸ (Finset.mem_union_left B (Finset.mem_filter.mp hm).1)
  have xL : x∈L := Finset.mem_filter.mpr ⟨xa,fun b hb => (comp x xa b hb).resolve_right
    (minx b (uni ▸ Finset.mem_union_right A hb))⟩
  obtain ⟨b,hb⟩ := na
  have bn : b∉L := fun h => (lt_irrefl b) ((Finset.mem_filter.mp h).2 b hb)
  refine ⟨L,S\L,⟨x,xL⟩,⟨b,Finset.mem_sdiff.mpr ⟨uni ▸ Finset.mem_union_right A hb,bn⟩⟩,
    Finset.union_sdiff_of_subset small,fun _ ha hm => (Finset.mem_sdiff.mp hm).2 ha,.series ?_⟩
  intro a ha y hy
  obtain ⟨ys,yn⟩ := Finset.mem_sdiff.mp hy
  have ah := (Finset.mem_filter.mp ha).2
  rcases Finset.mem_union.mp (uni.symm ▸ ys) with ya|yb
  · have no : ¬ ∀ j∈B, y<j := fun yes => yn (Finset.mem_filter.mpr ⟨ya,yes⟩)
    push_neg at no
    obtain ⟨j,hj,ny⟩ := no
    exact (ah j hj).trans ((comp y ya j hj).resolve_left ny)
  · exact ah y yb

theorem decomposition [Finite V] {S : Finset V} (free : NFree S) (sz : 2≤S.card) :
    Decomposes S := by
  classical
  obtain ⟨A,B,t,ha,hb,uni,dis,cr⟩ := FairSplits.decompose symmetric_graph S ((avoid_iff S).mp free) sz
  cases t with
  | false => exact ⟨A,B,ha,hb,uni,dis,.parallel (fun a ax b bx => of_decide_eq_false (cr a ax b bx))⟩
  | true =>
    have co a (aA : a∈A) b (bB : b∈B) : comparable a b := of_decide_eq_true (cr a aA b bB)
    obtain ⟨x,xmin⟩ := exists_minimal_of_wellFoundedLT (fun x => x∈S) (Finset.card_pos.mp (by omega))
    have low (y) (hy : y∈S) : ¬y<x := fun lt => lt.not_ge (xmin.2 hy lt.le)
    rcases Finset.mem_union.mp (uni.symm ▸ xmin.1) with xa | xb
    · exact ordered_cut low xa hb uni co
    · exact ordered_cut low xb ha ((Finset.union_comm B A).trans uni) (fun b h a h' => Or.symm (co a h' b h))

theorem combine_free {A B : Finset V} (ja : Join A B) (fa : NFree A) (fb : NFree B) :
    NFree (A∪B) := by
  intro a ha b hb c hc d hd ab cb cd ac ad bd
  have same {R : V → V → Prop} (forbid : ∀ x∈A, ∀ y∈B, ¬R x y ∧ ¬R y x)
      {x y} (hx : x∈A∪B) (hy : y∈A∪B) (r : R x y) : x∈A ↔ y∈A :=
    ⟨fun a => (Finset.mem_union.mp hy).resolve_right (fun b => (forbid _ a _ b).1 r),
     fun a => (Finset.mem_union.mp hx).resolve_right (fun b => (forbid _ a _ b).2 r)⟩
  have sides : (a∈A ↔ b∈A) ∧ (a∈A ↔ c∈A) ∧ (a∈A ↔ d∈A) := by
    cases ja with
    | parallel h =>
      have no x hx y hy : ¬x<y ∧ ¬y<x := ⟨fun e => h _ hx _ hy (Or.inl e), fun e => h _ hx _ hy (Or.inr e)⟩
      have p := same no ha hb ab
      have q := same no hc hb cb
      have r := same no hc hd cd
      exact ⟨p,p.trans q.symm,(p.trans q.symm).trans r⟩
    | series h =>
      have no x hx y hy : ¬(¬comparable x y) ∧ ¬(¬comparable y x) :=
        ⟨fun e => e (Or.inl (h _ hx _ hy)),fun e => e (Or.inr (h _ hx _ hy))⟩
      have p := same no ha hc ac
      have q := same no ha hd ad
      have r := same no hb hd bd
      exact ⟨q.trans r.symm,p,q⟩
  by_cases aa : a∈A
  · exact fa _ aa _ (sides.1.mp aa) _ (sides.2.1.mp aa) _ (sides.2.2.mp aa) ab cb cd ac ad bd
  · exact fb _ ((Finset.mem_union.mp ha).resolve_left aa) _ ((Finset.mem_union.mp hb).resolve_left (aa ∘ sides.1.mpr))
      _ ((Finset.mem_union.mp hc).resolve_left (aa ∘ sides.2.1.mpr)) _ ((Finset.mem_union.mp hd).resolve_left (aa ∘ sides.2.2.mpr)) ab cb cd ac ad bd

end FairOrder

end

section

namespace FairOrder
variable {V : Type*} [PartialOrder V] [DecidableEq V]

structure Cover (S : Finset V) (x y : V) : Prop where
  left : x∈S
  right : y∈S
  lt : x<y
  gap : ∀ j∈S, x<j → j<y → False

def incident (S : Finset V) (o : Bool) (x y : V) :=
  if o then Cover S x y else Cover S y x

def edgeColor (C : V → V → Bool) (o : Bool) (x y : V) :=
  if o then C x y else C y x

theorem incident_ends {S : Finset V} {o x y} (h : incident S o x y) : x∈S ∧ y∈S := by
  cases o with
  | true => exact ⟨h.left,h.right⟩
  | false => exact ⟨h.right,h.left⟩

def noFork (C : V → V → Bool) (S : Finset V) : Prop :=
  ∀ o x y z, incident S o x y → incident S o x z → edgeColor C o x y = edgeColor C o x z

def monochrome (C : V → V → Bool) (A B : Finset V) : Prop :=
  ∃ t, ∀ o, ∀ x∈A, ∀ y∈B, incident (A∪B) o x y → edgeColor C o x y = t

theorem cover_restrict {S T : Finset V} {x y} (h : Cover T x y)
    (sub : S⊆T) (hx : x∈S) (hy : y∈S) :
    Cover S x y := ⟨hx,hy,h.lt,fun j hj => h.gap j (sub hj)⟩

theorem incident_restrict {S T : Finset V} {o x y} (h : incident T o x y)
    (sub : S⊆T) (hx : x∈S) (hy : y∈S) : incident S o x y := by
  cases o with
  | true => exact cover_restrict h sub hx hy
  | false => exact cover_restrict h sub hy hx

theorem convex_left {A B : Finset V} (join : Join A B) {x y : V} (h : Cover A x y) :
    Cover (A∪B) x y := by
  refine ⟨Finset.mem_union_left _ h.left, Finset.mem_union_left _ h.right,h.lt,?_⟩
  intro j hj xj jy
  rcases Finset.mem_union.mp hj with ja|jb
  · exact h.gap _ ja xj jy
  · cases join with
    | parallel nc => exact nc _ h.left _ jb (Or.inl xj)
    | series cr => exact lt_asymm jy (cr _ h.right _ jb)

theorem convex_right {A B : Finset V} (join : Join A B) {x y : V} (h : Cover B x y) :
    Cover (A∪B) x y := by
  refine ⟨Finset.mem_union_right _ h.left, Finset.mem_union_right _ h.right,h.lt,?_⟩
  intro j hj xj jy
  rcases Finset.mem_union.mp hj with ja|jb
  · cases join with
    | parallel nc => exact nc _ ja _ h.left (Or.inr xj)
    | series cr => exact lt_asymm xj (cr _ ja _ h.left)
  · exact h.gap _ jb xj jy

theorem inherited {C : V → V → Bool} {A B : Finset V} (join : Join A B) (nf : noFork C (A∪B)) :
    noFork C A ∧ noFork C B := by
  constructor
  · intro o x y z hy hz
    cases o <;> exact nf _ x y z (convex_left join hy) (convex_left join hz)
  · intro o x y z hy hz
    cases o <;> exact nf _ x y z (convex_right join hy) (convex_right join hz)

theorem no_mixed_neighbors {A B : Finset V} (join : Join A B) {o x y z} (ya : y∈A) (zb : z∈B)
    (hy : incident (A∪B) o x y) (hz : incident (A∪B) o x z) : False := by
  cases join with
  | parallel nc =>
    obtain xa|xb := Finset.mem_union.mp (incident_ends hy).1
    · cases o with
      | false => exact nc _ xa _ zb (Or.inr hz.lt)
      | true => exact nc _ xa _ zb (Or.inl hz.lt)
    · cases o with
      | false => exact nc _ ya _ xb (Or.inl hy.lt)
      | true => exact nc _ ya _ xb (Or.inr hy.lt)
  | series cr =>
    cases o with
    | true => exact hz.gap y (Finset.mem_union_left _ ya) hy.lt (cr _ ya _ zb)
    | false => exact hy.gap z (Finset.mem_union_right _ zb) (cr _ ya _ zb) hz.lt

theorem combine_forks {C : V → V → Bool} {A B : Finset V} (join : Join A B)
    (left : noFork C A) (right : noFork C B) (mono : monochrome C A B) : noFork C (A∪B) := by
  obtain ⟨t,col⟩ := mono
  have rev (o) (x) (xb : x∈B) (y) (ya : y∈A) (hy : incident (A∪B) o x y) : edgeColor C o x y=t := by
    cases o with
    | false => exact col true y ya x xb hy
    | true => exact col false y ya x xb hy
  intro o x y z hy hz
  obtain ya|yb := Finset.mem_union.mp (incident_ends hy).2
  · obtain za|zb := Finset.mem_union.mp (incident_ends hz).2
    · obtain xa|xb := Finset.mem_union.mp (incident_ends hy).1
      · exact left o x y z (incident_restrict hy Finset.subset_union_left xa ya)
          (incident_restrict hz Finset.subset_union_left xa za)
      · exact (rev o x xb y ya hy).trans (rev o x xb z za hz).symm
    · exact False.elim (no_mixed_neighbors join ya zb hy hz)
  · obtain za|zb := Finset.mem_union.mp (incident_ends hz).2
    · exact False.elim (no_mixed_neighbors join za yb hz hy)
    · obtain xa|xb := Finset.mem_union.mp (incident_ends hy).1
      · exact (col o x xa y yb hy).trans (col o x xa z zb hz).symm
      · exact right o x y z (incident_restrict hy Finset.subset_union_right xb yb)
          (incident_restrict hz Finset.subset_union_right xb zb)

theorem rectangle {A B : Finset V} (cr : ∀ a∈A, ∀ b∈B, a<b)
    {a b c d} (aa : a∈A) (bb : b∈B) (ca : c∈A) (db : d∈B)
    (ab : Cover (A∪B) a b) (cd : Cover (A∪B) c d) : Cover (A∪B) a d := by
  refine ⟨ab.left,cd.right,cr _ aa _ db,?_⟩
  intro j hj aj jd
  rcases Finset.mem_union.mp hj with ja|jb
  · exact ab.gap j hj aj (cr _ ja _ bb)
  · exact cd.gap j hj (cr _ ca _ jb) jd

theorem construct_color {C : V → V → Bool} {A B : Finset V}
    (join : Join A B) (nf : noFork C (A∪B)) : monochrome C A B := by
  classical
  cases join with
  | parallel nc =>
    refine ⟨false,?_⟩
    intro o x xa y yb h
    cases o with
    | false => exact False.elim (nc _ xa _ yb (Or.inr h.lt))
    | true => exact False.elim (nc _ xa _ yb (Or.inl h.lt))
  | series cr =>
    by_cases hex : ∃ a∈A, ∃ b∈B, Cover (A∪B) a b
    · obtain ⟨a,aa,b,bb,ab⟩ := hex
      refine ⟨C a b,?_⟩
      intro o x xa y yb h
      cases o with
      | false => exact False.elim (lt_asymm h.lt (cr _ xa _ yb))
      | true =>
        have ay := rectangle cr aa bb xa yb ab h
        exact (nf false y x a h ay).trans (nf true a y b ay ab)
    · refine ⟨false,?_⟩
      intro o x xa y yb h
      cases o with
      | false => exact False.elim (lt_asymm h.lt (cr _ xa _ yb))
      | true => exact False.elim (hex ⟨x,xa,y,yb,h⟩)

end FairOrder

end

section

namespace FairOrder
variable {V : Type*} [PartialOrder V] [DecidableEq V] [DecidableLT V]

/-- Generate the fair series-parallel orders by singleton, disjoint union,
and ordinal sum with one common color on every new cover. A parallel join
has no cross covers and satisfies the monochrome condition vacuously. -/
inductive Fair (C : V → V → Bool) : Finset V → Prop where
  | vertex (x : V) : Fair C {x}
  | combine {A B : Finset V} (a : Fair C A) (b : Fair C B)
      (separate : ∀ x∈A, x∉B) (join : Join A B) (color : monochrome C A B) : Fair C (A∪B)

theorem fair_avoids {C : V → V → Bool} {S : Finset V} (p : Fair C S) :
    NFree S ∧ noFork C S := by
  induction p with
  | vertex x =>
    constructor
    · intro a ha b hb _ _ _ _ ab
      obtain rfl := Finset.mem_singleton.mp ha
      obtain rfl := Finset.mem_singleton.mp hb
      exact False.elim (lt_irrefl _ ab)
    · intro o a b c hb hc
      have b_eq := Finset.mem_singleton.mp (incident_ends hb).2
      have c_eq := Finset.mem_singleton.mp (incident_ends hc).2
      rw [b_eq,c_eq]
  | combine _ _ _ join color ia ib =>
    exact ⟨combine_free join ia.1 ib.1,combine_forks join ia.2 ib.2 color⟩

theorem nfree_mono {S T : Finset V} (sub : S ⊆ T) (h : NFree T) : NFree S :=
  fun a ha b hb c hc d hd => h a (sub ha) b (sub hb) c (sub hc) d (sub hd)

theorem fair_of_avoids [Finite V] {C : V → V → Bool} (S : Finset V) (ne : S.Nonempty)
    (nf : NFree S) (fork : noFork C S) : Fair C S := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases small : S.card ≤ 1
    · have one : S.card=1 := by have := Finset.card_pos.mpr ne; omega
      obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp one
      exact .vertex v
    · obtain ⟨A,B,na,nb,uni,apart,j⟩ := decomposition nf (by omega)
      subst S
      have l : A ⊂ A∪B := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left,by
        obtain ⟨b,hb⟩ := nb
        intro eq
        exact apart b (eq ▸ Finset.mem_union_right A hb) hb⟩
      have r : B ⊂ A∪B := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_right,by
        obtain ⟨a,ha⟩ := na
        intro eq
        exact apart a ha (eq ▸ Finset.mem_union_left B ha)⟩
      have forks := inherited j fork
      exact .combine (ih A l na (nfree_mono l.le nf) forks.1)
        (ih B r nb (nfree_mono r.le nf) forks.2) apart j (construct_color j fork)

/-- A nonempty finite edge-decorated poset is fair series-parallel exactly
when its underlying order has no induced N and its cover diagram contains
no two differently colored covers with a common bottom or common top. -/
theorem forbidden_subposets [Finite V] (C : V → V → Bool) (S : Finset V) (ne : S.Nonempty) :
    Fair C S ↔ NFree S ∧ noFork C S :=
  ⟨fair_avoids,fun h => fair_of_avoids S ne h.1 h.2⟩

end FairOrder

end
