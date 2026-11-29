module

public import SolvedProblems.FairOrder

@[expose] public section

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
