module

public import SolvedProblems.PaletteAmalgamation

@[expose] public section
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
