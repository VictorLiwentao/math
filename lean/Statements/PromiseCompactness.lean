module

public import Mathlib.Order.Filter.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.Tauto
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

section

namespace PromiseCharge
open Set Filter
universe u

/-- The ultrafilter extension principle, stated for arbitrary proper filters. -/
def UltrafilterLemma : Prop := ∀ (X : Type u) (F : Filter X), F.NeBot →
  ∃ U : Filter X, U ≤ F ∧ U.NeBot ∧ ∀ s : Set X, s ∈ U ∨ sᶜ ∈ U

inductive Clause (X : Type u)
  | zero (x : X)
  | full (x : X)
  | plus (x y z : X)

def sat {X : Type u} (d : ℕ) (v : X → ℕ) : Clause X → Prop
  | .zero x => v x = 0
  | .full x => v x = d
  | .plus x y z => v x + v y = v z

/-- Every finite list of constraints in the instance has a strict bit solution. -/
def localSat {X : Type u} (C : Set (Clause X)) : Prop :=
  ∀ l : List (Clause X), (∀ q ∈ l, q ∈ C) → ∃ v : X → Bool, ∀ q ∈ l, sat 1 (fun x => (v x).toNat) q

def Compact (d : ℕ) : Prop := ∀ (X : Type u) (C : Set (Clause X)), localSat C →
  ∃ v : X → ℕ, (∀ x, v x ≤ d) ∧ ∀ q ∈ C, sat d v q

/-- The least-positive-mass cell of a finite-valued charge gives an
ultrafilter; this uses only the given charge and one existential witness. -/
theorem extract {X : Type u} {m : ℕ} (pos : 0 < m) (F : Filter X) (w : Set X → ℕ)
    (empty : w ∅ = 0) (full : w univ = m) (pins : ∀ s ∈ F, w s = m)
    (add : ∀ s t : Set X, Disjoint s t → w s + w t = w (s ∪ t)) :
    ∃ U : Filter X, U ≤ F ∧ U.NeBot ∧ ∀ s : Set X, s ∈ U ∨ sᶜ ∈ U := by
  classical
  let P (n : ℕ) := ∃ s : Set X, w s = n ∧ n > 0
  have existsP : ∃ n, P n := ⟨m,univ,full,pos⟩
  obtain ⟨D,hd,positive⟩ := Nat.find_spec existsP
  have low (s : Set X) (hs : 0 < w s) : w D ≤ w s := hd.trans_le (Nat.find_min' existsP ⟨s,rfl,hs⟩)
  have split (s t : Set X) : w (s ∩ t) + w (s \ t) = w s := by
    convert add (s ∩ t) (s \ t) (by rw [Set.disjoint_left]; exact fun _ h k => k.2 h.2) using 2
    ext; simp
  have mono : Monotone w := by
    intro s t st
    have h := split t s
    rw [inter_eq_right.mpr st] at h
    omega
  have sub (s t : Set X) : w (s ∪ t) ≤ w s + w t := by
    have h := split (s ∪ t) s
    rw [inter_eq_right.mpr subset_union_left] at h
    have le : w ((s ∪ t) \ s) ≤ w t := mono (by intro x hx; exact hx.1.resolve_left hx.2)
    omega
  let U : Filter X := {
    sets := {s | w (D \ s) = 0}
    univ_sets := by simp [empty]
    sets_of_superset := by
      intro s t hs st
      exact Nat.eq_zero_of_le_zero ((mono (sdiff_subset_sdiff_right st)).trans_eq hs)
    inter_sets := by
      intro s t hs ht
      change w (D \ (s ∩ t)) = 0
      have he : D \ (s ∩ t) = (D \ s) ∪ (D \ t) := by ext; simp; tauto
      rw [he]; exact Nat.eq_zero_of_le_zero ((sub _ _).trans_eq (by rw [hs,ht,Nat.zero_add])) }
  refine ⟨U,?_,?_,?_⟩
  · intro s hs
    change w (D \ s) = 0
    have he := split univ s
    rw [univ_inter,pins _ hs,full] at he
    have hmono : w (D \ s) ≤ w (univ \ s) := mono (sdiff_subset_sdiff_left (subset_univ _))
    omega
  · refine ⟨fun eq => ?_⟩
    have hem : ∅ ∈ U := eq ▸ mem_bot
    change w (D \ ∅) = 0 at hem
    simp only [sdiff_empty] at hem
    omega
  · intro s
    change w (D \ s) = 0 ∨ w (D \ sᶜ) = 0
    have h := split D s
    have he : D \ sᶜ = D ∩ s := by ext; simp
    rw [he]
    by_contra! bad
    have h₁ := low _ (Nat.pos_of_ne_zero bad.1)
    have h₂ := low _ (Nat.pos_of_ne_zero bad.2)
    omega

/-- Boolean-algebra constraints are finitely satisfiable by evaluation at
one point in the intersection of the finitely many prescribed filter sets. -/
inductive Requirements {X : Type u} (F : Filter X) : Clause (Set X) → Prop
  | null : Requirements F (.zero ∅)
  | pin (s : Set X) (h : s ∈ F) : Requirements F (.full s)
  | add (s t : Set X) (h : Disjoint s t) : Requirements F (.plus s t (s ∪ t))

theorem local_points {X : Type u} (F : Filter X) (proper : F.NeBot) :
    localSat (Requirements F) := by
  classical
  intro l ok
  let pins : Clause (Set X) → Set X
    | .full s => s
    | _ => univ
  have large (q) (hq : Requirements F q) : pins q ∈ F := by
    cases hq with
    | null => exact univ_mem
    | pin _ h => exact h
    | add => exact univ_mem
  have inter (v : List (Clause (Set X))) (okv : ∀ q ∈ v, Requirements F q) :
      {x | ∀ q ∈ v, x ∈ pins q} ∈ F := by
    induction v with
    | nil => simpa using (univ_mem : (univ : Set X) ∈ F)
    | cons q qs ih =>
      apply mem_of_superset (inter_mem (large q (okv q List.mem_cons_self))
        (ih (fun p hp => okv p (List.mem_cons_of_mem q hp))))
      exact fun x hx p hp => (List.mem_cons.mp hp).elim (fun eq => eq ▸ hx.1) (hx.2 p)
  obtain ⟨x,hx⟩ := Filter.nonempty_of_mem (f := F) (inter l ok)
  refine ⟨fun s => decide (x ∈ s),?_⟩
  intro q hq
  have satq := ok q hq
  change Requirements F q at satq
  cases satq with
  | null => simp [sat]
  | pin s hs => exact (by simpa [sat] using hx (.full s) hq)
  | add s t d =>
    by_cases hs : x ∈ s <;> by_cases ht : x ∈ t <;> simp_all [sat,Set.disjoint_left]

theorem implication {m : ℕ} (hm : 0 < m) (compact : Compact.{u} m) : UltrafilterLemma.{u} := by
  intro X F proper
  obtain ⟨w,_,h⟩ := compact (Set X) (Requirements F) (local_points F proper)
  exact extract hm F w (h _ .null) (h _ (.pin univ univ_mem)) (fun s hs => h _ (.pin s hs))
    (fun s t d => h _ (.add s t d))

end PromiseCharge

end

section

namespace PromiseCharge
open Set Filter
universe u

def solutions {X : Type u} (C : Set (Clause X)) : Filter (X → Bool) where
  sets P := ∃ l : List (Clause X), (∀ q ∈ l, q ∈ C) ∧
    ∀ v : X → Bool, (∀ q ∈ l, sat 1 (fun x => (v x).toNat) q) → v ∈ P
  univ_sets := ⟨[],by simp,fun _ _ => trivial⟩
  sets_of_superset := fun ⟨l,hl,hp⟩ inc => ⟨l,hl,fun v hv => inc (hp v hv)⟩
  inter_sets := by
    rintro p q ⟨l,hl,lp⟩ ⟨r,hr,rp⟩
    exact ⟨l++r,fun c hc => (List.mem_append.mp hc).elim (hl _) (hr _),
      fun v hv => ⟨lp v fun c hc => hv c (List.mem_append_left _ hc),
        rp v fun c hc => hv c (List.mem_append_right _ hc)⟩⟩

theorem converse (d : ℕ) (extend : UltrafilterLemma.{u}) : Compact.{u} d := by
  classical
  intro X C localC
  have proper : (solutions C).NeBot := by
    refine ⟨fun eq => ?_⟩
    have hem : (∅ : Set (X → Bool)) ∈ solutions C := eq ▸ mem_bot
    obtain ⟨l,hl,impossible⟩ := hem
    obtain ⟨v,hv⟩ := localC l hl
    exact impossible v hv
  obtain ⟨U,ext,proper,ultra⟩ := extend (X → Bool) (solutions C) proper
  let bit (x : X) : Bool := decide ({v : X → Bool | v x = true} ∈ U)
  have agree (x : X) : ∀ᶠ v : X → Bool in U, v x = bit x := by
    by_cases h : {v : X → Bool | v x = true} ∈ U
    · change {v : X → Bool | v x = bit x} ∈ U
      simpa only [bit,decide_eq_true h] using h
    · have no := (ultra {v : X → Bool | v x = true}).resolve_left h
      filter_upwards [no] with v hv
      simpa [bit,h] using Bool.eq_false_iff.mpr hv
  have realC (q) (hq : q ∈ C) : sat 1 (fun x => (bit x).toNat) q := by
    have hq' : ∀ᶠ v : X → Bool in U, sat 1 (fun x => (v x).toNat) q :=
      ext ⟨[q],fun r hr => (List.mem_singleton.mp hr) ▸ hq,fun v hv => hv q List.mem_cons_self⟩
    haveI : U.NeBot := proper
    cases q with
    | zero x =>
      obtain ⟨v,hv,eq⟩ := (hq'.and (agree x)).exists
      change (bit x).toNat = 0
      exact eq ▸ hv
    | full x =>
      obtain ⟨v,hv,eq⟩ := (hq'.and (agree x)).exists
      change (bit x).toNat = 1
      exact eq ▸ hv
    | plus x y z =>
      obtain ⟨v,hv,hx,hy,hz⟩ := (hq'.and ((agree x).and ((agree y).and (agree z)))).exists
      change (bit x).toNat + (bit y).toNat = (bit z).toNat
      change (v x).toNat + (v y).toNat = (v z).toNat at hv
      rwa [hx,hy,hz] at hv
  have bd (v : Bool) : d * v.toNat ≤ d := by cases v <;> simp
  refine ⟨fun x => d * (bit x).toNat,fun x => bd (bit x),?_⟩
  intro q hq
  have h := realC q hq
  cases q with
  | zero x => change (bit x).toNat = 0 at h; simp [sat,h]
  | full x => change (bit x).toNat = 1 at h; simp [sat,h]
  | plus x y z =>
    change (bit x).toNat + (bit y).toNat = (bit z).toNat at h
    simp only [sat,← Nat.mul_add,h]

theorem equivalence (d : ℕ) (pos : 0 < d) : Compact.{u} d ↔ UltrafilterLemma.{u} :=
  ⟨implication pos,converse d⟩

/-- Summing the input bits and scaling their sum gives a symmetric operation
preserving both endpoint predicates and the partial-addition relation. -/
theorem symmetric_operation (k m : ℕ) (h : k ∣ m) :
    ∃ g : (Fin k → Bool) → ℕ, (∀ v, g v ≤ m) ∧ g (fun _ => false) = 0 ∧
      g (fun _ => true) = m ∧ (∀ (p : Equiv.Perm (Fin k)) v, g (v ∘ p) = g v) ∧
      ∀ x y z, (∀ i, (x i).toNat + (y i).toNat = (z i).toNat) → g x + g y = g z := by
  obtain ⟨a,rfl⟩ := h
  let g (v : Fin k → Bool) := (∑ i, (v i).toNat) * a
  refine ⟨g,?_,by simp [g],by simp [g],?_,?_⟩
  · intro v
    apply Nat.mul_le_mul_right
    calc _ ≤ ∑ _ : Fin k, 1 := Finset.sum_le_sum fun i _ => by cases v i <;> decide
         _ = k := by simp
  · intro p v
    exact congrArg (· * a) (Equiv.sum_comp p (fun i => (v i).toNat))
  · intro x y z hz
    dsimp [g]
    rw [← Nat.add_mul,← Finset.sum_add_distrib]
    exact congrArg (· * a) (Finset.sum_congr rfl fun i _ => hz i)

/-- The positive examples for the original questions: each finite list of
positive arities occurs together in a template whose compactness implies UFL. -/
theorem finite_arities (L : List ℕ) (pos : ∀ k ∈ L, 0 < k) :
    ∃ m > 0, (Compact.{u} m ↔ UltrafilterLemma.{u}) ∧
      ∀ k ∈ L, ∃ g : (Fin k → Bool) → ℕ, (∀ v, g v ≤ m) ∧ g (fun _ => false) = 0 ∧
        g (fun _ => true) = m ∧ (∀ (p : Equiv.Perm (Fin k)) v, g (v ∘ p) = g v) ∧
        ∀ x y z, (∀ i, (x i).toNat + (y i).toNat = (z i).toNat) → g x + g y = g z := by
  have hp := List.prod_pos pos
  exact ⟨L.prod,hp,equivalence _ hp,fun k hk => symmetric_operation k _ (List.dvd_prod hk)⟩

end PromiseCharge

end
