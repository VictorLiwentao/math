module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Finset.SymmDiff

@[expose] public section
namespace PaletteRamsey
open Finset

structure Side (P L : Type*) where
  pts : Finset P
  lines : Finset L

variable {P L C : Type*} [DecidableEq P] [DecidableEq L]

def base (A B : Side P L) : Side P L := ⟨A.pts∩B.pts,A.lines∩B.lines⟩
def join (A B : Side P L) : Side P L := ⟨A.pts∪B.pts,A.lines∪B.lines⟩
def PointsOn (I : P → L → Prop) (U : Finset P) (l : L) := ∀ x∈U, I x l

/-- Each incidence belongs to at least one side of the free union. -/
def Free (I : P → L → Prop) (A B : Side P L) := ∀ x l, I x l →
  (x∈A.pts ∧ l∈A.lines) ∨ (x∈B.pts ∧ l∈B.lines)

def Closed (I : P → L → Prop) (r : ℕ) (A B : Side P L) :=
  (∀ x∈B.pts, ∀ l∈A.lines, ∀ m∈A.lines, l≠m → I x l → I x m → x∈A.pts) ∧
  (∀ U : Finset P, r<U.card → U⊆A.pts → ∀ l∈B.lines, PointsOn I U l → l∈A.lines)

def Bounded (I : P → L → Prop) (r : ℕ) (A : Side P L) :=
  ∀ U : Finset P, U⊆A.pts → ∀ l∈A.lines, ∀ m∈A.lines, l≠m →
    PointsOn I U l → PointsOn I U m → U.card≤r

theorem base_comm (A B : Side P L) : base A B=base B A := by simp [base,inter_comm]
theorem join_comm (A B : Side P L) : join A B=join B A := by simp [join,union_comm]
theorem free_comm {I : P → L → Prop} {A B : Side P L} (h : Free I A B) : Free I B A :=
  fun x l e => (h x l e).symm

theorem closed_left {I : P → L → Prop} {r : ℕ} {A B : Side P L}
    (free : Free I A B) (cl : Closed I r (base A B) B) : Closed I r A (join A B) := by
  classical
  constructor
  · intro x xj l la m ma ne il im
    by_contra xa
    obtain ⟨xb,lb⟩ := (free x l il).resolve_left (fun q => xa q.1)
    obtain ⟨_,mb⟩ := (free x m im).resolve_left (fun q => xa q.1)
    have mem := cl.1 x xb l (mem_inter.mpr ⟨la,lb⟩) m (mem_inter.mpr ⟨ma,mb⟩) ne il im
    exact xa (mem_inter.mp mem).1
  · intro U card ua l lj on
    by_contra la
    have lb := (mem_union.mp lj).resolve_left la
    have ub : U⊆(base A B).pts := by
      intro x hx
      exact mem_inter.mpr ⟨ua hx,((free x l (on x hx)).resolve_left (fun h => la h.2)).1⟩
    exact la (mem_inter.mp (cl.2 U card ub l lb on)).1

theorem bounded_union {I : P → L → Prop} {r : ℕ} {A B : Side P L}
    (free : Free I A B) (ca : Closed I r (base A B) A) (cb : Closed I r (base A B) B)
    (ba : Bounded I r A) (bb : Bounded I r B) : Bounded I r (join A B) := by
  have cla := closed_left free cb
  have clb : Closed I r B (join A B) := by
    rw [join_comm]; exact closed_left (free_comm free) (by simpa only [base_comm B A] using ca)
  intro U uj l lj m mj ne lin min
  classical
  by_contra! hi
  have same (S : Side P L) (cl : Closed I r S (join A B)) (bd : Bounded I r S)
      (ls : l∈S.lines) (ms : m∈S.lines) : False := by
    have s : U⊆S.pts := fun x hx => cl.1 x (uj hx) l ls m ms ne (lin x hx) (min x hx)
    exact (hi.not_ge (bd U s l ls m ms ne lin min))
  by_cases a : l∈A.lines
  · by_cases b : m∈A.lines
    · exact same A cla ba a b
    · have mb := (mem_union.mp mj).resolve_left b
      have ub : U⊆B.pts := fun x hx => ((free x m (min x hx)).resolve_left (fun h => b h.2)).1
      exact same B clb bb (clb.2 U hi ub l lj lin) mb
  · have lb := (mem_union.mp lj).resolve_left a
    have ub : U⊆B.pts := fun x hx => ((free x l (lin x hx)).resolve_left (fun h => a h.2)).1
    exact same B clb bb lb (clb.2 U hi ub m mj min)

def Mixed (A B : Side P L) (U : Finset P) := ¬U⊆A.pts ∧ ¬U⊆B.pts

theorem mixed_line {I : P → L → Prop} {A B : Side P L} {U : Finset P} {l : L}
    (free : Free I A B) (mix : Mixed A B U) (on : PointsOn I U l) :
    l∈(base A B).lines := by
  apply mem_inter.mpr
  constructor
  · by_contra la
    exact mix.2 (fun x hx => ((free x l (on x hx)).resolve_left (fun h => la h.2)).1)
  · by_contra lb
    exact mix.1 (fun x hx => ((free x l (on x hx)).resolve_right (fun h => lb h.2)).1)

theorem mixed_unique {I : P → L → Prop} {r : ℕ} {A B : Side P L} {U : Finset P} {l m : L}
    (free : Free I A B) (ca : Closed I r (base A B) A) (mix : Mixed A B U)
    (lin : PointsOn I U l) (min : PointsOn I U m) : l=m := by
  classical
  by_contra ne
  have lb := mixed_line free mix lin
  have mb := mixed_line free mix min
  apply mix.2
  intro x hx
  rcases free x l (lin x hx) with ⟨xa,_⟩|⟨xb,_⟩
  · exact (mem_inter.mp (ca.1 x xa l lb m mb ne (lin x hx) (min x hx))).2
  · exact xb

def Compatible (I : P → L → Prop) (r : ℕ) (S : Side P L) (label : L → Set C)
    (col : Finset P → C) := ∀ U : Finset P, U.card=r → U⊆S.pts →
    ∀ l∈S.lines, PointsOn I U l → col U∈label l

def Permitted (I : P → L → Prop) (label : L → Set C) (U : Finset P) (c : C) :=
  ∀ l, PointsOn I U l → c∈label l

/-- Every mixed set admits at least two colors even after fixing the incidence
graph and all existing labels. Its color can be chosen independently. -/
theorem two_choices [Nontrivial C] {I : P → L → Prop} {r : ℕ} {A B : Side P L}
    (free : Free I A B) (ca : Closed I r (base A B) A)
    (label : L → Set C) (two : ∀ l∈(base A B).lines, ∃ c∈label l, ∃ d∈label l, c≠d)
    (U : Finset P) (mix : Mixed A B U) :
    ∃ c d : C, c≠d ∧ Permitted I label U c ∧ Permitted I label U d := by
  classical
  by_cases has : ∃ l, PointsOn I U l
  · obtain ⟨l,hl⟩ := has
    obtain ⟨c,hc,d,hd,n⟩ := two l (mixed_line free mix hl)
    have all (m) (hm : PointsOn I U m) : m=l := mixed_unique free ca mix hm hl
    exact ⟨c,d,n,fun m hm => all m hm ▸ hc,fun m hm => all m hm ▸ hd⟩
  · obtain ⟨c,d,ne⟩ := exists_pair_ne C
    exact ⟨c,d,ne,fun l hl => (has ⟨l,hl⟩).elim,fun l hl => (has ⟨l,hl⟩).elim⟩

/-- Amalgamate the colorings with an arbitrary permitted mixed assignment. -/
theorem extend_colors {I : P → L → Prop} {r : ℕ} {A B : Side P L}
    (free : Free I A B) (label : L → Set C) (f g u : Finset P → C)
    (cf : Compatible I r A label f) (cg : Compatible I r B label g)
    (eq : ∀ U : Finset P, U.card=r → U⊆(base A B).pts → f U=g U)
    (chosen : ∀ U : Finset P, U.card=r → Mixed A B U → Permitted I label U (u U)) :
    ∃ h : Finset P → C, Compatible I r (join A B) label h ∧
      (∀ U : Finset P, U.card=r → U⊆A.pts → h U=f U) ∧
      (∀ U : Finset P, U.card=r → U⊆B.pts → h U=g U) ∧
      (∀ U : Finset P, U.card=r → Mixed A B U → h U=u U) := by
  classical
  let h (U : Finset P) := if U⊆A.pts then f U else if U⊆B.pts then g U else u U
  have left (U : Finset P) (a : U⊆A.pts) : h U=f U := by simp [h,a]
  have right (U : Finset P) (card : U.card=r) (b : U⊆B.pts) : h U=g U := by
    by_cases a : U⊆A.pts
    · rw [left U a]; exact eq U card (fun x hx => mem_inter.mpr ⟨a hx,b hx⟩)
    · simp [h,a,b]
  have mixed (U : Finset P) (m : Mixed A B U) : h U=u U := by simp [h,m.1,m.2]
  refine ⟨h,?_,fun U _ a => left U a,right,fun U _ m => mixed U m⟩
  intro U card uj l lj on
  by_cases la : l∈A.lines
  · by_cases ua : U⊆A.pts
    · rw [left U ua]; exact cf U card ua l la on
    · by_cases ub : U⊆B.pts
      · have lb : l∈B.lines := by
          by_contra n; exact ua (fun x hx => ((free x l (on x hx)).resolve_right (fun h => n h.2)).1)
        rw [right U card ub]; exact cg U card ub l lb on
      · rw [mixed U ⟨ua,ub⟩]; exact chosen U card ⟨ua,ub⟩ l on
  · have ub : U⊆B.pts := fun x hx => ((free x l (on x hx)).resolve_left (fun h => la h.2)).1
    rw [right U card ub]; exact cg U card ub l ((mem_union.mp lj).resolve_left la) on

end PaletteRamsey

namespace PaletteRamsey
open Finset
open scoped symmDiff

variable {P L C : Type*} [DecidableEq P] [DecidableEq L]

def glued (A B : Side P L) (I J : P → L → Prop) (x : P) (l : L) : Prop :=
  (x∈A.pts ∧ l∈A.lines ∧ I x l) ∨ (x∈B.pts ∧ l∈B.lines ∧ J x l)

def Induces (A : Side P L) (I J : P → L → Prop) := ∀ x∈A.pts, ∀ l∈A.lines, I x l ↔ J x l

theorem closed_change {I J : P → L → Prop} {r : ℕ} {A B : Side P L}
    (ap : A.pts⊆B.pts) (al : A.lines⊆B.lines) (same : Induces B I J) (cl : Closed I r A B) :
    Closed J r A B := by
  constructor
  · intro x xb l la m ma ne il im
    exact cl.1 x xb l la m ma ne ((same x xb l (al la)).2 il) ((same x xb m (al ma)).2 im)
  · intro U card ua l lb on
    exact cl.2 U card ua l lb (fun x hx => (same x (ap (ua hx)) l lb).2 (on x hx))

theorem bounded_change {I J : P → L → Prop} {r : ℕ} {A : Side P L}
    (same : Induces A I J) (bd : Bounded I r A) : Bounded J r A := by
  intro U ua l la m ma ne il im
  exact bd U ua l la m ma ne (fun x hx => (same x (ua hx) l la).2 (il x hx))
    (fun x hx => (same x (ua hx) m ma).2 (im x hx))

theorem compatible_change {I J : P → L → Prop} {r : ℕ} {A : Side P L}
    {label : L → Set C} {f : Finset P → C} (same : Induces A I J) (ok : Compatible I r A label f) :
    Compatible J r A label f := by
  intro U card ua l la on
  exact ok U card ua l la (fun x hx => (same x (ua hx) l la).2 (on x hx))

/-- Free amalgamation on finite carriers identified along their intersection,
including arbitrariness of the mixed colors. The common-base line labels
are shared; each such label need only contain two distinct colors. -/
theorem free_amalgamation [Nontrivial C] (A B : Side P L) (I J : P → L → Prop)
    (r : ℕ) (label : L → Set C) (f g : Finset P → C)
    (same : Induces (base A B) I J)
    (closedA : Closed I r (base A B) A) (closedB : Closed J r (base A B) B)
    (bdA : Bounded I r A) (bdB : Bounded J r B)
    (left : Compatible I r A label f) (right : Compatible J r B label g)
    (agree : ∀ U : Finset P, U.card=r → U⊆(base A B).pts → f U=g U)
    (two : ∀ l∈(base A B).lines, ∃ c∈label l, ∃ d∈label l, c≠d) :
    let K := glued A B I J
    Induces A I K ∧ Induces B J K ∧ Closed K r A (join A B) ∧ Closed K r B (join A B) ∧
      Bounded K r (join A B) ∧
      (∀ U : Finset P, Mixed A B U → ∃ c d : C, c≠d ∧ Permitted K label U c ∧ Permitted K label U d) ∧
      (∃ h : Finset P → C, Compatible K r (join A B) label h ∧
        (∀ U : Finset P, U.card=r → U⊆A.pts → h U=f U) ∧
        (∀ U : Finset P, U.card=r → U⊆B.pts → h U=g U)) := by
  classical
  let K := glued A B I J
  have a : Induces A I K := by
    intro x xa l la
    refine ⟨fun h => Or.inl ⟨xa,la,h⟩,?_⟩
    rintro (⟨_,_,h⟩|⟨xb,lb,h⟩)
    · exact h
    · exact (same x (mem_inter.mpr ⟨xa,xb⟩) l (mem_inter.mpr ⟨la,lb⟩)).2 h
  have b : Induces B J K := by
    intro x xb l lb
    refine ⟨fun h => Or.inr ⟨xb,lb,h⟩,?_⟩
    rintro (⟨xa,la,h⟩|⟨_,_,h⟩)
    · exact (same x (mem_inter.mpr ⟨xa,xb⟩) l (mem_inter.mpr ⟨la,lb⟩)).1 h
    · exact h
  have free : Free K A B := by
    intro x l h; rcases h with ⟨hx,hl,_⟩|⟨hx,hl,_⟩
    · exact Or.inl ⟨hx,hl⟩
    · exact Or.inr ⟨hx,hl⟩
  have ca := closed_change (fun _ h => (mem_inter.mp h).1) (fun _ h => (mem_inter.mp h).1) a closedA
  have cb := closed_change (fun _ h => (mem_inter.mp h).2) (fun _ h => (mem_inter.mp h).2) b closedB
  have mixed := two_choices free ca label two
  let u (U : Finset P) : C := if h : Mixed A B U then (mixed U h).choose else f U
  have chosen (U : Finset P) (_ : U.card=r) (h : Mixed A B U) : Permitted K label U (u U) := by
    rw [show u U=(mixed U h).choose by simp [u,h]]
    exact (mixed U h).choose_spec.choose_spec.2.1
  obtain ⟨col,comp,ea,eb,_⟩ := extend_colors free label f g u (compatible_change a left)
    (compatible_change b right) agree chosen
  refine ⟨a,b,closed_left free cb,?_,bounded_union free ca cb (bounded_change a bdA) (bounded_change b bdB),
    mixed,col,comp,ea,eb⟩
  rw [join_comm]; exact closed_left (free_comm free) (by simpa only [base_comm B A] using ca)

/-- A positive pair Ramsey property on one set, with the palette fixed. -/
def PairRamsey (P C : Type*) [DecidableEq P] :=
  ∀ f : Finset P → C, ∃ Z : Set P, Z.Infinite ∧ ∃ c : C, ∀ x∈Z, ∀ y∈Z, x≠y → f {x,y}=c

/-- One- and two-term Boolean sums of an infinite monochromatic family. -/
def TwoSummands (P C : Type*) [DecidableEq P] :=
  ∀ f : Finset P → C, ∃ H : Set (Finset P), H.Infinite ∧ ∃ c : C,
    (∀ F∈H, f F=c) ∧ ∀ F∈H, ∀ G∈H, F≠G → f (F ∆ G)=c

theorem pairs_to_two_summands (P C : Type*) [DecidableEq P] :
    PairRamsey P C → TwoSummands P C := by
  classical
  intro ram f
  obtain ⟨Z,inf,c,hom⟩ := ram f
  obtain ⟨z,hz⟩ := inf.nonempty
  let S := Z\{z}
  let star (x : P) : Finset P := {z,x}
  have infS : S.Infinite := inf.sdiff (Set.finite_singleton _)
  have nz {x : P} (hx : x∈S) : x≠z := by simpa using hx.2
  have inj : Set.InjOn star S := by
    intro x hx y hy e
    have ex : x∈star y := e ▸ (by simp [star] : x∈star x)
    simpa [star,nz hx] using ex
  refine ⟨star '' S,infS.image inj,c,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact hom z hz x hx.1 (nz hx).symm
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ ne
    have xy : x≠y := fun e => ne (e ▸ rfl)
    have eq : star x ∆ star y={x,y} := by
      ext t
      by_cases tz : t=z
      · subst t; simp [star,Finset.mem_symmDiff,(nz hx).symm,(nz hy).symm]
      · simp only [star,Finset.mem_symmDiff,mem_insert,mem_singleton,tz,false_or]
        grind
    rw [eq]
    exact hom x hx.1 y hy.1 xy

end PaletteRamsey
