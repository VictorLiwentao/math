module

public import Mathlib.Algebra.Order.BigOperators.Group.Multiset
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Topology.Defs.Filter

@[expose] public section

section

namespace DifferenceCompact

def power (i : ℕ) := 10^i

theorem power_strict : StrictMono power := pow_right_strictMono₀ (by decide)

def mass (a : Multiset ℕ) := (a.map power).sum

@[simp] theorem mass_cons (i : ℕ) (s : Multiset ℕ) : mass (i ::ₘ s) = power i + mass s := by
  simp [mass]

theorem digit_bound {s : Multiset ℕ} (size : s.card ≤ 3) {k : ℕ} (bound : ∀ i ∈ s, i < k) :
    mass s < power k := by
  cases k with
  | zero =>
    have eq : s = 0 := Multiset.eq_zero_of_forall_notMem (fun i hi => Nat.not_lt_zero i (bound i hi))
    simp [eq,power,mass]
  | succ k =>
    have h := (s.map power).sum_le_card_nsmul (power k) (by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hz
      exact power_strict.monotone (Nat.le_of_lt_succ (bound i hi)))
    rw [Multiset.card_map] at h
    change mass s ≤ s.card * power k at h
    change _ < 10^k*10
    have le := Nat.mul_le_mul_right (power k) size
    have pos : 0 < 10^k := Nat.pow_pos (by decide)
    dsimp [mass,power] at *
    omega

/-- Three powers of ten retain all of their exponents, including repetitions. -/
theorem sparse_digits {s t : Multiset ℕ} (ss : s.card ≤ 3) (st : t.card ≤ 3) (eq : mass s = mass t) :
    s = t := by
  classical
  generalize hn : s.card + t.card = n
  induction n using Nat.strong_induction_on generalizing s t with
  | h n ih =>
    by_cases emp : s + t = 0
    · have h := congrArg Multiset.card emp
      simp at h
      simp [h.1,h.2]
    let F := (s+t).toFinset
    have ne : F.Nonempty := by
      by_contra h
      have z : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      apply emp
      exact Multiset.eq_zero_of_forall_notMem (fun i hi => by have hh : i ∈ F := Multiset.mem_toFinset.mpr hi; simp [z] at hh)
    let k := F.max' ne
    have upper {i} (hi : i ∈ s+t) : i ≤ k := Finset.le_max' F _ (Multiset.mem_toFinset.mpr hi)
    have top : k ∈ s+t := Multiset.mem_toFinset.mp (Finset.max'_mem F ne)
    have lower {v : Multiset ℕ} (hv : k ∈ v) : power k ≤ mass v := by
      obtain ⟨w,rfl⟩ := Multiset.exists_cons_of_mem hv
      simp
    have sk : k ∈ s := by
      by_contra miss
      have lt := digit_bound ss (k := k) (fun i hi => lt_of_le_of_ne
        (upper (Multiset.mem_add.mpr (.inl hi))) (fun e => miss (e ▸ hi)))
      have le := lower ((Multiset.mem_add.mp top).resolve_left miss)
      omega
    have tk : k ∈ t := by
      by_contra miss
      have lt := digit_bound st (k := k) (fun i hi => lt_of_le_of_ne
        (upper (Multiset.mem_add.mpr (.inr hi))) (fun e => miss (e ▸ hi)))
      have le := lower sk
      omega
    have es := Multiset.cons_erase sk
    have et := Multiset.cons_erase tk
    have cs := congrArg Multiset.card es
    have ct := congrArg Multiset.card et
    simp only [Multiset.card_cons] at cs ct
    have hm := congrArg mass es
    have ht := congrArg mass et
    simp only [mass_cons] at hm ht
    have reduction := ih _ (show (s.erase k).card + (t.erase k).card < n by omega)
      (by omega : (s.erase k).card ≤ 3) (by omega : (t.erase k).card ≤ 3)
      (show mass (s.erase k) = mass (t.erase k) by omega) rfl
    exact es.symm.trans ((congrArg (Multiset.cons k) reduction).trans et)

def gap (a b : ℕ) := power b - power a

theorem gap_unique {a b c d : ℕ} (ab : a < b) (cd : c < d) (eq : gap a b = gap c d) :
    a = c ∧ b = d := by
  have h := power_strict ab
  have j := power_strict cd
  unfold gap at eq
  have digits : ({b,c} : Multiset ℕ) = {d,a} := sparse_digits (by simp) (by simp)
    (by simp [mass]; omega)
  have mem : b ∈ ({d,a} : Multiset ℕ) := digits ▸ (by simp)
  simp only [Multiset.insert_eq_cons,Multiset.mem_cons,Multiset.mem_singleton] at mem
  have bd := mem.resolve_right (ne_of_gt ab)
  subst d
  exact ⟨power_strict.injective (by omega),rfl⟩

theorem gap_sum {a b c d e f : ℕ} (ab : a < b) (cd : c < d) (ef : e < f)
    (eq : gap a b + gap c d = gap e f) : a = e ∨ b = f := by
  have h := power_strict ab
  have j := power_strict cd
  have k := power_strict ef
  unfold gap at eq
  have digits : ({b,d,e} : Multiset ℕ) = {a,c,f} := sparse_digits (by simp) (by simp)
    (by simp [mass]; omega)
  have em : e ∈ ({a,c,f} : Multiset ℕ) := digits ▸ (by simp)
  have fm : f ∈ ({b,d,e} : Multiset ℕ) := digits.symm ▸ (by simp)
  simp only [Multiset.insert_eq_cons,Multiset.mem_cons,Multiset.mem_singleton] at em fm
  by_contra! contra
  have ec : e = c := by omega
  have fd : f = d := by omega
  subst e
  subst f
  omega

end DifferenceCompact

end

section

namespace DifferenceCompact

open Topology Filter

/-- Inclusion of the difference sets of two increasing enumerations; it
does not assume that any vertices of the enumerations agree. -/
def Included (e b : ℕ → ℕ) : Prop :=
  ∀ i j, i < j → ∃ u v, u < v ∧ e j - e i = b v - b u

/-- All pair differences of a tail of the generator have a common sparse
translation. It is enough to discard the initial generator in this form. -/
theorem sparse_translation (e : ℕ → ℕ) (strict : StrictMono e) (inc : Included e power) :
    ∃ b : ℕ → ℕ, StrictMono b ∧ ∀ i j, i < j → e (j+1) - e (i+1) = gap (b i) (b j) := by
  choose a b lt eq using fun i => inc 0 (i+1) (Nat.zero_lt_succ i)
  have orig (i) : e (i+1) - e 0 = gap (a i) (b i) := eq i
  have aligned {i j : ℕ} (ij : i < j) : a i = a j ∨ b i = b j := by
    obtain ⟨u,v,uv,h⟩ := inc (i+1) (j+1) (Nat.succ_lt_succ ij)
    have hh : gap (a i) (b i) + gap u v = gap (a j) (b j) := by
      rw [← orig,← orig,show gap u v = _ from h.symm]
      have h0 := strict.monotone (Nat.zero_le (i+1))
      have h1 : e (i+1) ≤ e (j+1) := strict.monotone (by omega)
      omega
    exact gap_sum (lt i) uv (lt j) hh
  have const (i : ℕ) : a i = a 0 := by
    let k := i + e 0 + power (b i) + power (b 0) + 1
    have ik : i < k := by dsimp [k]; omega
    have high : max (power (b i)) (power (b 0)) < e (k+1) - e 0 := by
      have := strict.id_le (k+1)
      dsimp [k] at *
      omega
    have bound : e (k+1) - e 0 ≤ power (b k) := (orig k).le.trans (Nat.sub_le ..)
    have ne1 : b i ≠ b k := fun h =>
      (not_lt_of_ge bound) ((le_max_left ..).trans_lt high |> (fun e => h ▸ e))
    have ne0 : b 0 ≠ b k := fun h =>
      (not_lt_of_ge bound) ((le_max_right ..).trans_lt high |> (fun e => h ▸ e))
    exact ((aligned ik).resolve_right ne1).trans ((aligned ((Nat.zero_le i).trans_lt ik)).resolve_right ne0).symm
  have ident (i) : e (i+1) + power (a 0) = e 0 + power (b i) := by
    have h := orig i
    have hle := (power_strict (lt i)).le
    rw [const i] at hle
    unfold gap at h
    rw [const i] at h
    have := strict.monotone (Nat.zero_le (i+1))
    omega
  refine ⟨b,fun i j ij => power_strict.lt_iff_lt.mp ?_,fun i j ij => ?_⟩
  · have hlt : e (i+1) < e (j+1) := strict (by omega)
    have := ident i
    have := ident j
    omega
  · have := ident i
    have := ident j
    unfold gap
    omega

def RamseyCompact (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ c : ℕ → ℕ → X, ∃ e : ℕ → ℕ, StrictMono e ∧ ∃ x : X,
    ∀ U ∈ 𝓝 x, ∃ n, ∀ i j, n ≤ i → i < j → c (e i) (e j) ∈ U

def HereditaryDifferenceCompact (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ b : ℕ → ℕ, StrictMono b → ∀ f : ℕ → X, ∃ e : ℕ → ℕ, StrictMono e ∧ Included e b ∧
    ∃ x : X, ∀ U ∈ 𝓝 x, ∃ n, ∀ i j, n ≤ i → i < j → f (e j - e i) ∈ U

/-- Ramsey compactness and hereditary differential compactness agree on
every space, with no separation or countability hypotheses on its topology. -/
theorem equivalence (X : Type*) [TopologicalSpace X] :
    HereditaryDifferenceCompact X ↔ RamseyCompact X := by
  classical
  constructor
  · intro hd c
    let rep (d : ℕ) (p : ℕ × ℕ) := p.1 < p.2 ∧ gap p.1 p.2 = d
    let f (d : ℕ) := if h : ∃ p, rep d p then c h.choose.1 h.choose.2 else c 0 1
    have decode {u v} (uv : u < v) : f (gap u v) = c u v := by
      have h : ∃ p, rep (gap u v) p := ⟨(u,v),uv,rfl⟩
      have e := gap_unique h.choose_spec.1 uv h.choose_spec.2
      simp only [f,h,dite_true,e.1,e.2]
    obtain ⟨e,se,inc,x,conv⟩ := hd power power_strict f
    obtain ⟨b,sb,eq⟩ := sparse_translation e se inc
    refine ⟨b,sb,x,fun U hU => ?_⟩
    obtain ⟨n,hn⟩ := conv U hU
    refine ⟨n,fun i j ni ij => ?_⟩
    have h := hn (i+1) (j+1) (by omega) (Nat.succ_lt_succ ij)
    rwa [eq i j ij,decode (sb ij)] at h
  · intro hr b sb f
    obtain ⟨v,sv,x,conv⟩ := hr (fun i j => f (b j - b i))
    exact ⟨b ∘ v,sb.comp sv,fun i j ij => ⟨v i,v j,sv ij,rfl⟩,x,conv⟩

/-- The original indexing domain of a sequence in the hereditary property. -/
def DifferenceSet (b : ℕ → ℕ) := {d : ℕ | ∃ u v, u < v ∧ d = b v - b u}

def OnDifferenceSets (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ b : ℕ → ℕ, StrictMono b → ∀ f : DifferenceSet b → X, ∃ e : ℕ → ℕ, StrictMono e ∧
    ∃ h : Included e b, ∃ x : X, ∀ U ∈ 𝓝 x, ∃ n, ∀ i j, n ≤ i → (ij : i < j) →
      f ⟨e j - e i,h i j ij⟩ ∈ U

theorem hereditary_iff_ramsey (X : Type*) [TopologicalSpace X] :
    OnDifferenceSets X ↔ RamseyCompact X := by
  classical
  rw [← equivalence]
  constructor
  · intro h b sb f
    obtain ⟨e,se,inc,x,conv⟩ := h b sb (fun d => f d.val)
    exact ⟨e,se,inc,x,conv⟩
  · intro h b sb f
    let f' (d : ℕ) := if hd : d ∈ DifferenceSet b then f ⟨d,hd⟩ else
      f ⟨b 1-b 0,0,1,Nat.zero_lt_one,rfl⟩
    obtain ⟨e,se,inc,x,conv⟩ := h b sb f'
    refine ⟨e,se,inc,x,fun U hu => ?_⟩
    obtain ⟨n,hn⟩ := conv U hu
    refine ⟨n,fun i j ni ij => ?_⟩
    have mem : e j - e i ∈ DifferenceSet b := inc i j ij
    simpa only [f',mem,dite_true] using hn i j ni ij

end DifferenceCompact

end
