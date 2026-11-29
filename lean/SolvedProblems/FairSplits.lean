module

public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Tauto

@[expose] public section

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
