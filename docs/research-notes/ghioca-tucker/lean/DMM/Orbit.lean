import Mathlib.Topology.Irreducible
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith

/-! Topological reductions for Lemma 2.2 and the varying family. The
dimension inputs used here are stated directly as incidence properties. -/
namespace DMM
open Set Function

variable {X : Type*}

/-- Finite forward orbit, in the equivalent form of two equal iterates. -/
def Preper (f : X → X) (x : X) : Prop := ∃ a b : ℕ, a < b ∧ f^[a] x = f^[b] x

lemma preper_lift {f : X → X} {x : X} (h : Preper f (f x)) : Preper f x := by
  obtain ⟨a,b,hab,e⟩ := h
  exact ⟨a+1,b+1,Nat.succ_lt_succ hab, by simp only [iterate_succ_apply,e]⟩

theorem lift_infinite (f : X → X) (Z : Set X)
    (h : {y ∈ f '' Z | Preper f y}.Infinite) : {x ∈ Z | Preper f x}.Infinite := by
  intro hf
  apply h
  apply (hf.image f).subset
  rintro _ ⟨⟨x,hx,rfl⟩,hp⟩
  exact ⟨x, ⟨hx,preper_lift hp⟩,rfl⟩

/-- A collision on Z propagates to every f^n-iterate of Z. -/
theorem propagate {f g : X → X} {a b n : ℕ} (h : Function.Commute (f^[n]) g)
    {Z : Set X} (e : g^[a] '' Z = g^[b] '' Z) (k : ℕ) :
    g^[a] '' (f^[n*k] '' Z) = g^[b] '' (f^[n*k] '' Z) := by
  rw [iterate_mul, ← (h.iterate_iterate k a).set_image Z, e,
    (h.iterate_iterate k b).set_image Z]

variable [TopologicalSpace X]

theorem lift_dense (f : X → X) (Z : Set X)
    (curve : ∀ W : Set X, IsClosed W → ¬ Z ⊆ W → (Z ∩ W).Finite)
    (h : {y ∈ f '' Z | Preper f y}.Infinite) :
    Z ⊆ closure {x ∈ Z | Preper f x} := by
  by_contra bad
  apply lift_infinite f Z h
  exact (curve _ isClosed_closure bad).subset (fun _ hx => ⟨hx.1,subset_closure hx⟩)

/-- A closed set covering every parameter fiber contains the entire family.
No product-topology identification for the Zariski topology is needed. -/
theorem family_density {S Y : Type*} [TopologicalSpace Y]
    (F : Y → Y) (𝒵 : Set Y) (Z : S → Set X) (f : S → X → X)
    (ι : S → X → Y) (hc : ∀ s, Continuous (ι s))
    (total : ∀ y ∈ 𝒵, ∃ s, ∃ x ∈ Z s, ι s x = y)
    (incl : ∀ s, MapsTo (ι s) (Z s) 𝒵)
    (comm : ∀ s, Semiconj (ι s) (f s) F)
    (fibers : ∀ s, Z s ⊆ closure {x ∈ Z s | Preper (f s) x}) :
    𝒵 ⊆ closure {y ∈ 𝒵 | Preper F y} := by
  intro y hy
  obtain ⟨s,x,hx,rfl⟩ := total y hy
  apply closure_minimal (s := {x ∈ Z s | Preper (f s) x})
    (t := ι s ⁻¹' closure {y ∈ 𝒵 | Preper F y}) _ (isClosed_closure.preimage (hc s)) (fibers s hx)
  rintro p ⟨hp,a,b,hab,e⟩
  apply subset_closure
  exact ⟨incl s hp,a,b,hab,by rw [← (comm s).iterate_right a p, ← (comm s).iterate_right b p,e]⟩

/-- A finite set contained in its image is a union of periodic orbits. -/
theorem recurrent {α : Type*} (g : α → α) (C : Set α) (hc : C.Finite)
    (hs : C ⊆ g '' C) {x : α} (hx : x ∈ C) : ∃ m : ℕ, 0 < m ∧ g^[m] x = x := by
  classical
  let := hc.fintype
  have pre (z : C) : ∃ y : C, g y = z.val := by
    obtain ⟨y,hy,e⟩ := hs z.property
    exact ⟨⟨y,hy⟩,e⟩
  choose u hu using pre
  have hi : Injective u := by
    intro i j eq
    apply Subtype.ext
    rw [← hu i, ← hu j, eq]
  obtain ⟨m,hm,he⟩ := mem_periodicPts.mp (hi.mem_periodicPts ⟨x,hx⟩)
  have inv (n : ℕ) (z : C) : g^[n] (u^[n] z : C).val = z.val := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply g,iterate_succ_apply' u,hu,ih]
  refine ⟨m,hm,?_⟩
  change u^[m] ⟨x,hx⟩ = ⟨x,hx⟩ at he
  have t := inv m ⟨x,hx⟩
  rw [he] at t
  exact t

/-- Component permutation works with reducible Y. -/
lemma periodic_component {f : X → X} (hf : Continuous f) (hclosed : IsClosedMap f)
    {Y : Set X} (hy : f '' Y = Y)
    (C : Finset (Set X)) (cover : ⋃₀ (C : Set (Set X)) = Y)
    (components : ∀ W ∈ C, IsClosed W ∧ IsIrreducible W ∧
        ∀ R, IsIrreducible R → W ⊆ R → R ⊆ Y → R = W)
    {Z : Set X} (hz : IsIrreducible Z) (hz' : Z ⊆ Y) :
    ∃ W ∈ C, Z ⊆ W ∧ ∃ m : ℕ, 0 < m ∧ f^[m] '' W = W := by
  classical
  obtain ⟨W,hw,hin⟩ := isIrreducible_iff_sUnion_isClosed.mp hz C
    (fun R hr => (components R hr).1) (cover.symm ▸ hz')
  have pre : (C : Set (Set X)) ⊆ image f '' (C : Set (Set X)) := by
    intro R hr
    have sub : R ⊆ Y := (subset_sUnion_of_mem hr).trans cover.subset
    have im : ⋃₀ ((C.image (image f)) : Set (Set X)) = Y := by
      rw [Finset.coe_image,← image_sUnion,cover,hy]
    have cls : ∀ B ∈ C.image (image f), IsClosed B := by
      intro B hb
      obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp hb
      exact hclosed _ (components A ha).1
    obtain ⟨B,hb,hsub⟩ := isIrreducible_iff_sUnion_isClosed.mp (components R hr).2.1
      _ cls (sub.trans im.symm.subset)
    have inside := (subset_sUnion_of_mem (show B ∈ (↑(C.image (image f)) : Set (Set X)) from hb)).trans im.subset
    obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp hb
    exact ⟨A,ha,(components R hr).2.2 _ ((components A ha).2.1.image f hf.continuousOn)
      hsub inside⟩
  obtain ⟨m,hm,he⟩ := recurrent (image f) _ C.finite_toSet pre hw
  exact ⟨W,hw,hin,m,hm,by rw [image_iterate_eq,he]⟩

omit [TopologicalSpace X] in
/-- The orbit of a curve enters the quadric at time one. A proper closed
subset of the surface contains only finitely many of the distinct curves.
The last hypothesis expresses that Q is a hypersurface. -/
theorem ambient {f : X → X} {Q Z W : Set X} {m : ℕ} (hm : 0 < m)
    (period : f^[m] '' W = W) (incl : Z ⊆ W)
    (out : ¬ Z ⊆ Q)
    (surface : ¬ Q ⊆ W → {j : ℕ | f^[j+1] '' Z ⊆ W}.Finite)
    (maximal : Q ⊆ W → Q ≠ W → W = univ) : W = univ := by
  have all (k : ℕ) : f^[m*k] '' W = W := by
    rw [iterate_mul,image_iterate_eq,iterate_fixed period]
  have hq : Q ⊆ W := by
    by_contra bad
    apply (infinite_of_injective_forall_mem (f := fun k : ℕ => m*(k+1)-1) _ _)
      (surface bad)
    · intro i j e
      have h1 := Nat.mul_pos hm (Nat.succ_pos i)
      have h2 := Nat.mul_pos hm (Nat.succ_pos j)
      change m*(i+1)-1 = m*(j+1)-1 at e
      have eq : m*(i+1) = m*(j+1) := (Nat.sub_add_cancel h1).symm.trans
        ((congrArg (· + 1) e).trans (Nat.sub_add_cancel h2))
      exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hm eq)
    · intro i
      change f^[m*(i+1)-1+1] '' Z ⊆ W
      rw [Nat.sub_add_cancel (Nat.mul_pos hm (Nat.succ_pos i))]
      exact (image_mono incl).trans (all (i+1)).subset
  exact maximal hq (by intro eq; exact out (incl.trans eq.symm.subset))

end DMM
