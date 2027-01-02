import DMM.Orbit
import Mathlib.Data.Fintype.Pigeonhole

/-! Finiteness steps in the extraction of a periodic component (Lemma 3.1). -/
namespace DMM
open Function Set
variable {X Y : Type*}

theorem return_in_finite_set {s : Set X} (hs : s.Finite) {u : ℕ → X}
    (hu : ∀ i, u i ∈ s) : ∃ i j, i < j ∧ u i = u j := by
  let := hs.fintype
  obtain ⟨i,j,hne,e⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i => (⟨u i,hu i⟩ : s))
  have he : u i = u j := congrArg Subtype.val e
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨i,j,h,he⟩
  · exact ⟨j,i,h,he.symm⟩

/-- A sequence of paired curves runs through finitely many components.
Here `contained c i` means that the i-th pair lies on the c-th component.
The forward condition is the consequence of equivariance. -/
theorem periodic_carrier (s : Set X) (hs : s.Finite) (next : X → X)
    (closed : MapsTo next s s) (contained : X → ℕ → Prop)
    (cover : ∀ i, ∃ c ∈ s, contained c i)
    (forward : ∀ c ∈ s, ∀ i, contained c i → contained (next c) (i+1)) :
    ∃ c ∈ s, (∃ m > 0, next^[m] c = c) ∧ {i | contained c i}.Infinite := by
  have ex : ∃ c ∈ s, {i | contained c i}.Infinite := by
    by_contra! bad
    apply (infinite_univ (α := ℕ))
    apply (hs.biUnion (t := fun c => {i | contained c i}) (fun c hc => bad c hc)).subset
    intro i _
    obtain ⟨c,hc,h⟩ := cover i
    exact mem_iUnion₂.mpr ⟨c,hc,h⟩
  obtain ⟨c,hc,inf⟩ := ex
  have orbit (i : ℕ) := closed.iterate i hc
  obtain ⟨i,j,hij,he⟩ := return_in_finite_set hs (u := fun i => next^[i] c) orbit
  refine ⟨next^[i] c, orbit i, ⟨j-i,Nat.sub_pos_of_lt hij,?_⟩,?_⟩
  · rw [← iterate_add_apply,Nat.sub_add_cancel hij.le,he]
  · have move (n k : ℕ) (h : contained c k) : contained (next^[n] c) (k+n) := by
      induction n with
      | zero => exact h
      | succ n ih =>
        rw [iterate_succ_apply']
        exact forward _ (orbit n) _ ih
    intro fin
    exact inf (Set.Finite.of_injOn (f := fun k => k+i) (fun _ h => move _ _ h)
      (fun _ _ _ _ h => Nat.add_right_cancel h) fin)

/-- The orbit above a point of bounded torsion is contained in finitely
many finite fibers. The assertion concerns points of the correspondence. -/
theorem finite_lift {u : X → Y} {F : X → X} {A : Y → Y} (h : Semiconj u F A)
    (finite : ∀ y, {x | u x = y}.Finite)
    (s : Set Y) (hs : s.Finite) (invar : MapsTo A s s) {x : X} (hx : u x ∈ s) :
    Preper F x := by
  apply return_in_finite_set (hs.biUnion (t := fun y => {z | u z = y})
    (fun y _ => finite y)) (u := fun i => F^[i] x)
  intro i
  refine mem_iUnion₂.mpr ⟨A^[i] (u x),invar.iterate i hx,?_⟩
  exact h.iterate_right i x

theorem project_preper {u : X → Y} {F : X → X} {A : Y → Y}
    (h : Semiconj u F A) {x : X} (hx : Preper F x) : Preper A (u x) := by
  obtain ⟨a,b,hab,he⟩ := hx
  exact ⟨a,b,hab,by rw [← h.iterate_right a x,← h.iterate_right b x,he]⟩

/-- A group endomorphism with finite difference kernels has only torsion
preperiodic points. The exponent need not be supplied. -/
theorem torsion_of_preper [AddCommGroup X] (A : X →+ X)
    (kernels : ∀ a b : ℕ, a < b → {z | A^[a] z = A^[b] z}.Finite)
    {x : X} (hx : Preper A x) : ∃ n : ℕ, 0 < n ∧ n • x = 0 := by
  obtain ⟨a,b,hab,e⟩ := hx
  have lin (k n : ℕ) : A^[k] (n • x) = n • A^[k] x := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply',iterate_succ_apply' A k x,ih,map_nsmul]
  obtain ⟨i,j,hij,he⟩ := return_in_finite_set (kernels a b hab)
    (u := fun n : ℕ => n • x) (fun n => show A^[a] (n • x) = A^[b] (n • x) by
      rw [lin,lin,e])
  refine ⟨j-i,Nat.sub_pos_of_lt hij,?_⟩
  suffices h : (j-i) • x + i • x = 0 + i • x from add_right_cancel h
  rw [← add_nsmul, Nat.sub_add_cancel hij.le, zero_add,he]

end DMM
