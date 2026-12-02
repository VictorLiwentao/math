module

public import Mathlib.Logic.Relation
public import Mathlib.Data.Set.Function

@[expose] public section
noncomputable section
namespace HypergraphDiagonal
open Set Classical

abbrev Index := ℕ → ℕ
abbrev Cantor := ℕ → Bool
abbrev Vertex := Index × Bool × Cantor
abbrev Family := (n : ℕ) → Set (Fin n → Vertex)

def Adjacent (H : Family) (x y : Vertex) : Prop :=
  ∃ n,∃ t ∈ H n,∃ i j : Fin n,t i=x ∧ t j=y
def Generates (H : Family) (E : Vertex → Vertex → Prop) : Prop :=
  ∀ x y, Relation.ReflTransGen (Adjacent H) x y ↔ E x y

def Mixed (H : Family) (c : Index) (P : Set Cantor) : Prop :=
  ∃ n,∃ t ∈ H n,(∀ i,(t i).1=c ∧ (t i).2.2 ∈ P) ∧ ∃ i j,(t i).2.1 ≠ (t j).2.1

/-- On an ordinary fiber all outside points form one class. The mixed-edge bit
determines whether the two copies of the inner set form one class or two. -/
def sameClass (P : Set Cantor) (b : Bool) (u v : Bool × Cantor) : Prop :=
  (u.2 ∈ P ↔ v.2 ∈ P) ∧ (u.2 ∈ P → b=true → u.1=v.1)

theorem sameClass_equivalence (P : Set Cantor) (b : Bool) : Equivalence (sameClass P b) where
  refl _ := ⟨Iff.rfl,fun _ _ => rfl⟩
  symm := fun ⟨h,k⟩ => ⟨h.symm,fun hv hb => (k (h.mpr hv) hb).symm⟩
  trans := fun ⟨h₁,k₁⟩ ⟨h₂,k₂⟩ =>
    ⟨h₁.trans h₂,fun hx hb => (k₁ hx hb).trans (k₂ (h₁.mp hx) hb)⟩

/-- The proposed edge predicate fails in its own fiber, regardless of what happens
in all other fibers. Hyperedges have arbitrary finite arity. -/
theorem own_fiber_obstruction {E : Vertex → Vertex → Prop} {H : Family} {c : Index}
    {P : Set Cantor} {b : Bool} (inside : P.Nonempty)
    (fiber : ∀ u v : Bool × Cantor, E (c,u) (c,v) ↔ sameClass P b u v)
    (separate : ∀ x y,E x y → x.1=y.1)
    (bit : b=true ↔ Mixed H c P) : ¬ Generates H E := by
  intro gen
  have adj (n : ℕ) (t : Fin n → Vertex) (ht : t ∈ H n) (i j : Fin n) :
      E (t i) (t j) := (gen _ _).mp (.single ⟨n,t,ht,i,j,rfl,rfl⟩)
  cases b with
  | true =>
    obtain ⟨n,t,ht,all,i,j,diff⟩ := bit.mp rfl
    have h := adj n t ht i j
    have eq (k : Fin n) : t k = (c,(t k).2) := Prod.ext (all k).1 rfl
    rw [eq i,eq j] at h
    exact diff (((fiber _ _).mp h).2 (all i).2 rfl)
  | false =>
    obtain ⟨p,hp⟩ := inside
    let start : Vertex := (c,false,p)
    let stop : Vertex := (c,true,p)
    have conn : Relation.ReflTransGen (Adjacent H) start stop :=
      (gen _ _).mpr ((fiber _ _).mpr ⟨Iff.rfl,by simp⟩)
    have step : ∀ {x y},x.1=c ∧ x.2.2 ∈ P ∧ x.2.1=false → Adjacent H x y →
        y.1=c ∧ y.2.2 ∈ P ∧ y.2.1=false := by
      intro x y hx edge
      obtain ⟨n,t,ht,i,j,hi,hj⟩ := edge
      have all (k : Fin n) : (t k).1=c ∧ (t k).2.2 ∈ P := by
        have h := adj n t ht i k
        rw [hi] at h
        have eq : (t k).1=c := (separate _ _ h).symm.trans hx.1
        rw [show x=(c,x.2) from Prod.ext hx.1 rfl,show t k=(c,(t k).2) from Prod.ext eq rfl] at h
        exact ⟨eq,((fiber _ _).mp h).1.mp hx.2.1⟩
      have tags : (t j).2.1=false := by
        by_contra no
        have mix : Mixed H c P := ⟨n,t,ht,all,j,i,by simpa [hi,hx.2.2] using no⟩
        exact Bool.noConfusion (bit.mpr mix)
      exact hj ▸ ⟨(all j).1,(all j).2,tags⟩
    have inv {y : Vertex} (path : Relation.ReflTransGen (Adjacent H) start y) :
        y.1=c ∧ y.2.2 ∈ P ∧ y.2.1=false := by
      induction path with
      | refl => exact ⟨rfl,hp,rfl⟩
      | tail _ edge ih => exact step ih edge
    exact Bool.noConfusion (inv conn).2.2

abbrev Entry := Option (Set Cantor × Bool)
def relationOf (T : Index → Entry) (x y : Vertex) : Prop :=
  x.1=y.1 ∧ match T x.1 with
    | none => True
    | some (P,b) => sameClass P b x.2 y.2

theorem relation_equivalence (T : Index → Entry) : Equivalence (relationOf T) where
  refl x := by
    refine ⟨rfl,?_⟩
    cases T x.1 with
    | none => trivial
    | some p => exact (sameClass_equivalence ..).refl _
  symm := by
    rintro x y ⟨eq,h⟩
    refine ⟨eq.symm,?_⟩; rw [←eq]
    cases he : T x.1 with
    | none => trivial
    | some p => rw [he] at h; exact (sameClass_equivalence ..).symm h
  trans := by
    rintro x y z ⟨xy,h⟩ ⟨yz,k⟩
    refine ⟨xy.trans yz,?_⟩
    rw [←xy] at k
    cases he : T x.1 with
    | none => trivial
    | some p => rw [he] at h k; exact (sameClass_equivalence ..).trans h k

theorem own_entry {T : Index → Entry} {H : Family} {c : Index} {P : Set Cantor} {b : Bool}
    (entry : T c=some (P,b)) (inside : P.Nonempty) (bit : b=true ↔ Mixed H c P) :
    ¬ Generates H (relationOf T) :=
  own_fiber_obstruction inside (fun u v => by simp [relationOf,entry]) (fun _ _ h => h.1) bit

theorem continuum_classes (T : Index → Entry)
    (rich : ∀ c P b,T c=some (P,b) → (∃ f : Cantor → Cantor,Function.Injective f ∧ ∀ z,f z ∈ P) ∧
      (∃ f : Cantor → Cantor,Function.Injective f ∧ ∀ z,f z ∉ P)) :
    ∀ x : Vertex,∃ f : Cantor → Vertex,Function.Injective f ∧ ∀ z,relationOf T x (f z) := by
  intro x
  have inject (f : Cantor → Cantor) (inj : Function.Injective f) :
      Function.Injective (fun z => ((x.1,x.2.1,f z) : Vertex)) :=
    fun _ _ eq => inj (congrArg (fun q : Vertex => q.2.2) eq)
  cases he : T x.1 with
  | none => exact ⟨_,inject id Function.injective_id,fun _ => by simp [relationOf,he]⟩
  | some p =>
    obtain ⟨P,b⟩ := p
    obtain ⟨⟨f,fi,fr⟩,⟨g,gi,gr⟩⟩ := rich _ _ _ he
    by_cases hx : x.2.2 ∈ P
    · exact ⟨_,inject f fi,fun z => by simp [relationOf,he,sameClass,hx,fr]⟩
    · exact ⟨_,inject g gi,fun z => by simp [relationOf,he,sameClass,hx,gr]⟩
end HypergraphDiagonal
