module

public import SolvedProblems.DifferenceDigits
public import Mathlib.Topology.Defs.Filter

@[expose] public section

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
