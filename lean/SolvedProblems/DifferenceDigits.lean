module

public import Mathlib.Algebra.Order.BigOperators.Group.Multiset
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Algebra.Order.GroupWithZero.Basic

@[expose] public section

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
