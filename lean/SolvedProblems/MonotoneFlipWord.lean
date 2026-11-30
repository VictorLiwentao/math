module

public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Group
public import Mathlib.Algebra.Group.Conj

@[expose] public section

namespace MonotoneFlip

open Equiv Equiv.Perm

/-- The Bool distinguishes the odd and even labels of a standard pair. -/
abbrev Vertex (k : ℕ) := Fin k × Bool

def label {k : ℕ} (x : Vertex k) := 2*x.1.val+1+(if x.2 then 1 else 0)

def partner {k : ℕ} : Perm (Vertex k) where
  toFun x := (x.1,!x.2)
  invFun x := (x.1,!x.2)
  left_inv x := by simp
  right_inv x := by simp

@[simp] theorem partner_twice {k : ℕ} (x : Vertex k) : partner (partner x) = x := by
  simp [partner]

theorem partner_ne {k : ℕ} (x : Vertex k) : partner x ≠ x := by
  obtain ⟨i,b⟩ := x
  cases b <;> simp [partner]

structure Matching (k : ℕ) where
  perm : Perm (Vertex k)
  invol : ∀ x, perm (perm x) = x
  free : ∀ x, perm x ≠ x

namespace Matching
variable {k : ℕ} (m : Matching k)

def twoStep : Perm (Vertex k) := partner * m.perm

@[simp] theorem step_apply (x : Vertex k) : m.twoStep x = partner (m.perm x) := rfl

theorem flip_step (x : Vertex k) : partner (m.twoStep x) = m.perm x := by simp

theorem step_flip_step (x : Vertex k) : m.twoStep (partner (m.twoStep x)) = partner x := by
  simp [m.invol]

theorem flip_pow (n : ℤ) (x : Vertex k) :
    partner ((m.twoStep^n) x) = (m.twoStep^(-n)) (partner x) := by
  have cancel : partner * m.twoStep * partner⁻¹ = m.twoStep⁻¹ := by
    apply mul_left_cancel (a := m.twoStep)
    apply Equiv.ext
    intro t
    change m.twoStep (partner (m.twoStep (partner t))) = m.twoStep (m.twoStep⁻¹ t)
    rw [m.step_flip_step, partner_twice]
    simp
  have eq : partner * m.twoStep^n * partner⁻¹ = m.twoStep^(-n) := by
    rw [← conj_zpow, cancel, zpow_neg, inv_zpow]
  have := DFunLike.congr_fun eq (partner x)
  simpa [mul_apply] using this

theorem no_opposite (x : Vertex k) : ¬ m.twoStep.SameCycle x (partner x) := by
  rintro ⟨n, hn⟩
  let j := n / 2
  have cases' : n = j+j ∨ n = j+j+1 := by dsimp [j]; omega
  rcases cases' with e | e
  · apply partner_ne ((m.twoStep^j) x)
    rw [m.flip_pow, ← hn, ← mul_apply, ← zpow_add]
    congr 2
    omega
  · apply m.free ((m.twoStep^j) x)
    have step : m.twoStep ((m.twoStep^j) x) = (m.twoStep^(1+j)) x := by
      rw [zpow_add,zpow_one,mul_apply]
    rw [←m.flip_step, step, m.flip_pow, ← hn,
      ← mul_apply, ← zpow_add]
    congr 2
    omega

/-- Parity of length in the undirected graph of the two matchings. Both edges
are available in both directions since both matchings are involutions. -/
inductive Walk (m : Matching k) (x : Vertex k) : Bool → Vertex k → Prop where
  | nil : Walk m x false x
  | standard {b y} : Walk m x b y → Walk m x (!b) (partner y)
  | other {b y} : Walk m x b y → Walk m x (!b) (m.perm y)

theorem walk_cycle {x y : Vertex k} {b : Bool} (h : Walk m x b y) :
    m.twoStep.SameCycle x (if b then partner y else y) := by
  induction h with
  | nil => exact SameCycle.rfl
  | standard w ih => cases ‹Bool› <;> simpa using ih
  | @other b y w ih =>
    cases b
    · exact ih.apply_right
    · apply SameCycle.of_apply_right
      simpa [m.invol] using ih

theorem cycle_walk {x y : Vertex k} (h : m.twoStep.SameCycle x y) : Walk m x false y := by
  obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => simpa using (Walk.nil : Walk m x false x)
  | succ n ih =>
    rw [pow_succ', mul_apply]
    exact (ih.other).standard

theorem equal_pair {x y : Vertex k} (h : x.1 = y.1) : x=y ∨ x=partner y := by
  obtain ⟨i,b⟩ := x
  obtain ⟨j,c⟩ := y
  change i=j at h
  subst j
  cases b <;> cases c <;> simp [partner]

theorem card_cycle_le (x : Vertex k) : (m.twoStep.cycleOf x).support.card ≤ k := by
  classical
  let S := (m.twoStep.cycleOf x).support
  have h (v : ↥S) := (mem_support_cycleOf_iff.mp v.property).1
  have inj : Function.Injective (fun v : ↥S => v.val.1) := by
    intro u v eq
    rcases equal_pair eq with hv | hv
    · exact Subtype.ext hv
    · have bad := (h v).symm.trans (h u)
      rw [hv] at bad
      exact (m.no_opposite v bad).elim
  simpa only [Fintype.card_coe,Fintype.card_fin,S] using Fintype.card_le_of_injective _ inj

theorem bounded_iff (x y : Vertex k) :
    m.twoStep.SameCycle x y ↔ ∃ i < k, (m.twoStep^i) x = y := by
  constructor
  · intro h
    by_cases eq : m.twoStep x=x
    · exact ⟨0, Nat.zero_lt_of_lt x.1.isLt, by simpa using h.eq_of_left eq⟩
    · obtain ⟨i,hi,e⟩ := h.exists_pow_eq_of_mem_support (mem_support.mpr eq)
      exact ⟨i,hi.trans_le (m.card_cycle_le x),e⟩
  · rintro ⟨i,_,rfl⟩
    exact SameCycle.rfl.pow_right

/-- The graph convention gives positive charge to the color class reached by
even walks from the largest label in the component. -/
def Positive (x : Vertex k) : Prop :=
  ∃ z, Walk m x false z ∧ ∀ b y, Walk m x b y → label y ≤ label z

def orbitMax (x : Vertex k) : ℕ :=
  (Finset.range k).sup fun j => label ((m.twoStep^j) x)

theorem orbit_le {x y : Vertex k} (h : m.twoStep.SameCycle x y) :
    label y ≤ m.orbitMax x := by
  obtain ⟨j,hj,rfl⟩ := (m.bounded_iff _ _).mp h
  exact Finset.le_sup (f := fun j => label ((m.twoStep^j) x)) (Finset.mem_range.mpr hj)

theorem max_attained (x : Vertex k) :
    ∃ y, m.twoStep.SameCycle x y ∧ m.orbitMax x = label y := by
  have hk : 0<k := Nat.zero_lt_of_lt x.1.isLt
  obtain ⟨i,hi,e⟩ := (Finset.range k).exists_mem_eq_sup (Finset.nonempty_range_iff.mpr hk.ne')
    (fun j => label ((m.twoStep^j) x))
  exact ⟨_, SameCycle.rfl.pow_right, e⟩

theorem positive_iff_even (x : Vertex k) : m.Positive x ↔ m.orbitMax x % 2 = 0 := by
  obtain ⟨z,hz,ez⟩ := m.max_attained x
  constructor
  · rintro ⟨y,hy,top⟩
    have ey : label y = m.orbitMax x :=
      (m.orbit_le (m.walk_cycle hy)).antisymm (ez ▸ top _ _ (m.cycle_walk hz))
    have bound := top _ _ hy.standard
    rw [←ey]
    obtain ⟨i,b⟩ := y
    cases b <;> simp [label,partner] at bound ⊢ <;> omega
  · intro even
    refine ⟨z,m.cycle_walk hz,?_⟩
    intro b y hw
    have e := m.orbit_le (m.walk_cycle hw)
    cases b
    · simpa [ez] using e
    · change label (partner y) ≤ m.orbitMax x at e
      rw [ez] at e even
      obtain ⟨i,b⟩ := y
      obtain ⟨j,c⟩ := z
      cases b <;> cases c <;> simp [label,partner] at * <;> omega

end Matching
open Matching
variable {k : ℕ} (m : Matching k)

/-- The matching at a prefixPerm s of the word is s ι s⁻¹. -/
def matchingOf (s : Perm (Vertex k)) : Matching k where
  perm := s * partner * s⁻¹
  invol x := by simp [mul_apply]
  free x eq := by
    apply partner_ne (s⁻¹ x)
    apply s.injective
    simpa [mul_apply] using eq

/-- A transposition from a to an odd, strictly higher label. -/
structure Gate (k : ℕ) where
  a : Vertex k
  row : Fin k
  lower : a.1 < row

def high (g : Gate k) : Vertex k := (g.row,false)
def transposition (g : Gate k) : Perm (Vertex k) := Equiv.swap g.a (high g)

/-- Read the word from right to left, so the head is the last applied step. -/
def prefixPerm : List (Gate k) → Perm (Vertex k)
  | [] => 1
  | g::tail => transposition g * prefixPerm tail

def MonotoneWord (word : List (Gate k)) :=
  word.Pairwise fun later earlier => earlier.row ≤ later.row

theorem prefix_above (word : List (Gate k)) (cut : Fin k)
    (bound : ∀ g∈word, g.row ≤ cut) (x : Vertex k) (hx : cut<x.1) :
    prefixPerm word x=x := by
  induction word with
  | nil => rfl
  | cons g tail ih =>
    have hr := bound g List.mem_cons_self
    rw [prefixPerm,mul_apply,ih (fun t ht => bound t (List.mem_cons_of_mem g ht))]
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h
      have := h ▸ hx
      exact (not_lt_of_ge (g.lower.le.trans hr)) this
    · intro h
      have hh := congrArg (fun v : Vertex k => v.1) h
      change x.1=g.row at hh
      exact hx.not_ge (hh ▸ hr)

theorem above_matching (s : Perm (Vertex k)) (cut : Fin k)
    (fixed : ∀ v : Vertex k, cut<v.1 → s v=v) (v : Vertex k) (hv : cut<v.1) :
    (matchingOf s).perm v = partner v := by
  have iv : s⁻¹ v = v := by
    apply s.injective
    simpa using (fixed v hv).symm
  change s (partner (s⁻¹ v)) = partner v
  rw [iv]
  exact fixed _ hv

theorem row_bound (cut : Fin k) (hm : ∀ v : Vertex k, cut<v.1 → m.perm v=partner v)
    {x y : Vertex k} (hx : x.1≤cut) {b : Bool} (w : Walk m x b y) : y.1≤cut := by
  induction w with
  | nil => exact hx
  | standard _ ih => exact ih
  | @other b z _ ih =>
    by_contra! bad
    have eq := hm (m.perm z) bad
    rw [m.invol] at eq
    have ep := congrArg (fun v : Vertex k => v.1) eq
    change z.1=(m.perm z).1 at ep
    exact bad.not_ge (ep ▸ ih)

theorem high_negative (s : Perm (Vertex k)) (cut : Fin k)
    (fix : ∀ x : Vertex k, cut < x.1 → s x=x) :
    ¬ (matchingOf s).Positive (cut,false) := by
  rintro ⟨y,hy,emax⟩
  have upper := row_bound (matchingOf s) cut (above_matching s cut fix) (x := (cut,false)) le_rfl hy
  have lower := emax _ _ (Walk.standard (Walk.nil : Walk (matchingOf s) (cut,false) false (cut,false)))
  have eq : y=partner (cut,false) := by
    obtain ⟨i,b⟩ := y
    change i≤cut at upper
    have iv : i.val ≤ cut.val := upper
    obtain hi : i=cut := by
      apply Fin.ext
      cases b <;> simp [label,partner] at lower <;> omega
    subst i
    cases b <;> simp [label,partner] at lower ⊢
  have h := (matchingOf s).walk_cycle hy
  rw [eq] at h
  exact (matchingOf s).no_opposite _ h

/-- The graph edge has weight b precisely when its two ends have different charges. -/
noncomputable def graphEdge (s : Perm (Vertex k)) (g : Gate k) : ℕ := by
  classical
  exact if ((matchingOf s).Positive g.a ↔ (matchingOf s).Positive (high g)) then 0 else 1

/-- Undo the last transposition, updating the matching by conjugation. -/
noncomputable def graphFlips : Perm (Vertex k) → List (Gate k) → ℕ
  | _, [] => 0
  | s, g::tail => graphEdge s g + graphFlips (transposition g * s) tail

/-- Direct sum of the even-maximum indicators, one per prefixPerm. -/
def wordFlips : List (Gate k) → ℕ
  | [] => 0
  | g::tail =>
    (if (matchingOf (prefixPerm (g::tail))).orbitMax g.a % 2 = 0 then 1 else 0) + wordFlips tail

/-- Coulter–Do's graph flip statistic equals the direct word formula. -/
theorem monotone_flip_formula (word : List (Gate k)) (valid : MonotoneWord word) :
    graphFlips (prefixPerm word) word = wordFlips word := by
  induction word with
  | nil => rfl
  | cons g tail ih =>
    obtain ⟨head,rest⟩ := List.pairwise_cons.mp valid
    have bound : ∀ t∈g::tail, t.row ≤ g.row := by
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · rfl
      · exact head _ ht
    have highNeg := high_negative (prefixPerm (g::tail)) g.row (prefix_above _ _ bound)
    change ¬ (matchingOf (prefixPerm (g::tail))).Positive (high g) at highNeg
    have cancel : transposition g * prefixPerm (g::tail) = prefixPerm tail := by
      rw [prefixPerm,←mul_assoc]
      simp [transposition]
    rw [graphFlips,wordFlips,cancel,ih rest]
    congr 1
    unfold graphEdge
    by_cases positive : (matchingOf (prefixPerm (g::tail))).Positive g.a
    · simp [positive,highNeg,((matchingOf _).positive_iff_even _).mp positive]
    · simp [positive,highNeg,mt ((matchingOf _).positive_iff_even _).mpr positive]

end MonotoneFlip

