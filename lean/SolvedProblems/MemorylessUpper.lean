module

public import SolvedProblems.MemorylessOracle

@[expose] public section

namespace MemorylessOracle

open Nat.Partrec.Code
open scoped Computability
open Set

/-- The first jump decides whether the computable stage test ever succeeds.
Inputs and indices of ordinary programs use Mathlib's actual interpreter. -/
theorem jump_exists (p : ℕ → ℕ → Bool) (hp : Computable₂ p) :
    ∃ h : ℕ → ℕ, Rel halts h ∧ ∀ n, (h n = 0 ↔ ¬∃ s, p n s = true) := by
  let search (n : ℕ) := Nat.rfind (fun s => Part.some (p n s))
  have pc : Partrec search := Partrec.rfind hp.partrec
  obtain ⟨c,hc⟩ := exists_code.mp (Partrec.nat_iff.mp pc)
  let query n := Nat.pair (Encodable.encode c) n
  have query_comp : Computable query :=
    (Primrec.to_comp Primrec₂.natPair).to₂.comp (Computable.const _) Computable.id
  have self : Rel halts halts := Nat.RecursiveIn.oracle _ (Set.mem_singleton _)
  refine ⟨fun n => halts (query n),rel_comp self (rel_of_comp query_comp),fun n => ?_⟩
  have dom : (search n).Dom ↔ ∃ s, p n s = true := by
    constructor
    · intro d
      obtain ⟨s,hs,_⟩ := Nat.rfind_dom.mp d
      exact ⟨s,(Part.mem_some_iff.mp hs).symm⟩
    · rintro ⟨s,hs⟩
      exact Nat.rfind_dom.mpr ⟨s,Part.mem_some_iff.mpr hs.symm,fun {_} _ => trivial⟩
  classical
  unfold halts query
  simp only [Nat.unpair_pair,Denumerable.ofNat_encode,hc]
  by_cases d : (search n).Dom <;> simp [d,← dom]

theorem decidable_upper : Universal halts := by
  classical
  rintro L ⟨m,hm,read⟩ _ ⟨G,good⟩
  let neg (q i : ℕ) := m (Nat.pair i q.unpair.1) && !(m (Nat.pair i q.unpair.2))
  let pair := (Primrec.to_comp Primrec₂.natPair).to₂
  have xy := Computable.unpair.comp (@Computable.fst ℕ ℕ _ _)
  have pred : Computable₂ neg :=
    ((Primrec.to_comp (Primrec.dom_bool₂ (fun a b => a && !b))).to₂.comp
      (hm.comp (pair.comp Computable.snd (Computable.fst.comp xy)))
      (hm.comp (pair.comp Computable.snd (Computable.snd.comp xy)))).to₂
  obtain ⟨h,hr,hp⟩ := jump_exists neg pred
  have test (x y : ℕ) : h (Nat.pair x y) = 0 ↔ y ∈ Intersection L x := by
    rw [hp]
    simp [neg,Intersection,read]
  let e (q : ℕ) := bif decide (h q = 0) then q.unpair.2 else q.unpair.1
  have out : Rel halts e := by
    let select (p : ℕ) := bif decide (p.unpair.1=0) then p.unpair.2.unpair.2 else p.unpair.2.unpair.1
    have s := Computable.snd.comp (@Computable.unpair)
    have y := Computable.unpair.comp s
    have ec : Computable select :=
      Computable.cond ((Primrec.to_comp Primrec.eq.decide).to₂.comp
        (Computable.fst.comp Computable.unpair) (Computable.const 0))
        (Computable.snd.comp y) (Computable.fst.comp y)
    have main := rel_comp (rel_of_comp (O := (halts : ℕ →. ℕ)) ec)
      (rel_pair hr (rel_of_comp Computable.id))
    simpa only [select,e,Nat.unpair_pair,id_eq] using main
  refine ⟨e,(rel_iff _ _).mp out,(semantic _ _).mpr ?_⟩
  have image (x : ℕ) : range (fun n => e (Nat.pair x n)) = Intersection L x := by
    ext y
    constructor
    · rintro ⟨n,rfl⟩
      by_cases hit : h (Nat.pair x n) = 0
      · simpa [e,hit] using (test x n).mp hit
      · simp [e,hit,Intersection]
    · intro mem
      exact ⟨y,by simp [e,(test x y).mpr mem]⟩
  exact ⟨fun x => (image x).symm ▸ (((semantic L G).mp good).1 x).mono (((semantic L G).mp good).2 x),
    fun x => (image x).subset⟩

end MemorylessOracle
