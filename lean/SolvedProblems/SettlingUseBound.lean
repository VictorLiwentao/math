module

public import SolvedProblems.SettlingBoundedSearch

@[expose] public section
open Nat.Partrec.Code Filter
namespace StrongSettling
open Enumeration

/-- A total computable stage bound for all prefix simulations of size at most
s. If the oracle prefix has changed, its obsolete computation may diverge. -/
private theorem search_bound (A B : Enumeration) (h : ℕ → ℕ) (comp : Computable h) (mono : Monotone h)
    (c : Program) (ok : ∀ i, A.answer i ∈ eval c (Nat.pair i (prefixCode B.answer (h i)))) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ s, s ≤ f s ∧ ready A B h c s (f s) := by
  let test (s t : ℕ) := decide (s ≤ t) && ready A B h c s t
  have effective : Computable₂ test :=
    ((Primrec.to_comp (Primrec.dom_bool₂ (· && ·))).to₂.comp
      (Primrec.to_comp Primrec.nat_le.decide) (ready_computable A B comp c)).to₂
  have finds (s : ℕ) : ∃ t, test s t = true := by
    obtain ⟨k,hk⟩ := eventually_atTop.mp (ready_eventually A B h mono c ok s)
    use max s k
    simp [test,hk _ (le_max_right ..)]
  let f (s : ℕ) := Nat.find (finds s)
  have success (s : ℕ) : test s (f s) = true := Nat.find_spec (finds s)
  have prog := Partrec.rfind effective.partrec.to₂
  refine ⟨f,prog.of_eq_tot (fun s => ?_),fun s => by simpa [test] using success s⟩
  apply Nat.mem_rfind.mpr
  constructor
  · exact Part.mem_some_iff.mpr (success s).symm
  · intro t ht
    apply Part.mem_some_iff.mpr
    have no := Nat.find_min (finds s) ht
    cases e : test s t <;> simp_all

/-- The bounded-use settling lemma used to rule out weak truth-table reductions.
The source oracle has a modulus eventually at least the identity. -/
theorem bounded_use_moduli (A B : Enumeration) (W : BoundedUse A.answer B.answer)
    (late : ∀ᶠ n in atTop, n ≤ B.modulus n) :
    ∃ f h : ℕ → ℕ, Computable f ∧ Computable h ∧ Monotone h ∧
      ∀ᶠ n in atTop, A.modulus n ≤ f (B.modulus (h n)) := by
  obtain ⟨h,hc,hm,hu,c,ok⟩ := W
  obtain ⟨f,fc,search⟩ := search_bound A B h hc hm c ok
  refine ⟨f,h,fc,hc,hm,late.mono (fun n lower => ?_)⟩
  let s := B.modulus (h n)
  have atS : ∀ i ≤ n, prefixCode (B.read s) (h i) = prefixCode B.answer (h i) :=
    fun i hi => (prefix_eq _).mpr (fun j hj => B.final_at le_rfl j (hj.trans (hm hi)))
  have can : n ≤ s := lower.trans (B.modulus_mono (hu n))
  have result := (allThrough_iff _ s).mp (search s).2 n can
  have eq : prefixCode (B.read s) (h n) = prefixCode (B.read (f s)) (h n) :=
    (atS n le_rfl).trans ((prefix_eq _).mpr (B.final_at (search s).1)).symm
  simp only [eq,ne_self_iff_false,decide_false,Bool.false_or] at result
  apply (A.modulus_le_iff n (f s)).mpr
  intro i hi
  have computation := of_decide_eq_true ((allThrough_iff _ n).mp result i hi)
  rw [atS i hi] at computation
  exact Part.mem_unique (evaln_sound computation) (ok i)

/-- Arbitrarily large violations of every computable two-function bound
exclude every weak truth-table reduction of characteristic oracles. -/
theorem no_bounded_use_of_gaps (A B : Enumeration) (late : ∀ᶠ n in atTop, n ≤ B.modulus n)
    (gaps : ∀ f g : ℕ → ℕ, Computable f → Computable g →
      ∃ᶠ n in atTop, f (B.modulus (g n)) < A.modulus n) : ¬BoundedUse A.answer B.answer := by
  intro W
  obtain ⟨f,h,cf,ch,_,upper⟩ := bounded_use_moduli A B W late
  exact (gaps f h cf ch) (upper.mono (fun _ h => Nat.not_lt.mpr h))

end StrongSettling
