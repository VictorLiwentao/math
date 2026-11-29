module

public import SolvedProblems.MemorylessOracle
public import SolvedProblems.SettlingEnumeration

@[expose] public section

namespace MemorylessOracle

open StrongSettling StrongSettling.Enumeration Set

abbrev stageWord (E : Enumeration) (s m : ℕ) := prefixCode (E.read s) m

theorem computableWord (E : Enumeration) : Computable₂ (stageWord E) := by
  let step (p : ℕ × ℕ) (t : ℕ × ℕ) := Nat.pair t.2 (E.read p.1 (t.1+1))
  have st : Computable₂ step := ((Primrec.to_comp Primrec₂.natPair).to₂.comp
    (Computable.snd.comp Computable.snd) (E.effective.comp (Computable.fst.comp Computable.fst)
      (Computable.succ.comp (Computable.fst.comp Computable.snd)))).to₂
  have c := Computable.nat_rec (α := ℕ × ℕ) Computable.snd (E.effective.comp Computable.fst (Computable.const 0)) st
  apply c.of_eq
  rintro ⟨s,m⟩
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (fun p => Nat.pair p (E.read s (m+1))) ih

def markCode (m s : ℕ) := (Nat.pair m s)+1

def Candidate (E : Enumeration) (j x : ℕ) : Prop :=
  x = 0 ∨
    let m := (x-1).unpair.1
    let s := (x-1).unpair.2
    (s=0 ∨ stageWord E (s-1) m ≠ stageWord E s m) ∧ stageWord E s m = stageWord E (s+j) m

def hardFamily (E : Enumeration) (j : ℕ) := {x | Candidate E j x}

theorem mark_criterion (E : Enumeration) (s m j : ℕ) :
    markCode m s ∈ hardFamily E j ↔
      (s=0 ∨ stageWord E (s-1) m ≠ stageWord E s m) ∧ stageWord E s m = stageWord E (s+j) m := by
  simp [hardFamily,Candidate,markCode]

theorem final_word (E : Enumeration) {s m : ℕ} (h : E.modulus m ≤ s) :
    stageWord E s m = prefixCode E.answer m :=
  (prefix_eq _).mpr (E.final_at h)

theorem mark_final (E : Enumeration) (s m : ℕ) :
    (∀ j, markCode m s ∈ hardFamily E j) ↔ s = E.modulus m := by
  constructor
  · intro all
    have h := (mark_criterion E s m (E.modulus m)).mp (all _)
    have eq := h.2.trans (final_word E (by omega : E.modulus m ≤ s+E.modulus m))
    have low := (E.modulus_le_iff _ _).mpr ((prefix_eq _).mp eq)
    by_contra! ne
    have prev := final_word E (by omega : E.modulus m ≤ s-1)
    rcases h.1 with z|nz
    · omega
    · exact nz (prev.trans eq.symm)
  · rintro rfl j
    apply (mark_criterion ..).mpr
    have a := final_word E (le_refl (E.modulus m))
    refine ⟨?_,a.trans (final_word E (Nat.le_add_right ..)).symm⟩
    by_cases z : E.modulus m=0
    · exact Or.inl z
    · right
      intro eq
      have := (E.modulus_le_iff _ _).mpr ((prefix_eq _).mp (eq.trans a))
      omega

theorem hard_effective (E : Enumeration) : DecidablePresentation (hardFamily E) := by
  let p := (fun n : ℕ => Nat.unpair n)
  let x (q : ℕ) := (p q).2
  let u (q : ℕ) := p ((x q)-1)
  let j (q : ℕ) := (p q).1
  let m (q : ℕ) := (u q).1
  let s (q : ℕ) := (u q).2
  have xx : Computable x := Computable.snd.comp Computable.unpair
  have jj : Computable j := Computable.fst.comp Computable.unpair
  have sub := (Primrec.to_comp Primrec.nat_sub).to₂
  have uu : Computable u := Computable.unpair.comp (sub.comp xx (Computable.const 1))
  have mm : Computable m := Computable.fst.comp uu
  have ss : Computable s := Computable.snd.comp uu
  have ea := (Primrec.to_comp Primrec.eq.decide).to₂ (α := ℕ)
  let compare := fun a b : Bool => a || b
  let both := fun a b : Bool => a && b
  have orc := (Primrec.to_comp (Primrec.dom_bool₂ compare)).to₂
  have andc := (Primrec.to_comp (Primrec.dom_bool₂ both)).to₂
  have val := (computableWord E).comp ss mm
  have was := (computableWord E).comp (sub.comp ss (Computable.const 1)) mm
  have next := (computableWord E).comp ((Primrec.to_comp Primrec.nat_add).to₂.comp ss jj) mm
  have check := orc.comp (ea.comp xx (Computable.const 0))
    (andc.comp (orc.comp (ea.comp ss (Computable.const 0))
      ((Primrec.dom_bool (!·)).to_comp.comp (ea.comp was val))) (ea.comp val next))
  refine ⟨_,check,?_⟩
  intro i n
  simp [hardFamily,Candidate,compare,both,x,j,s,m,u,p]

theorem core_infinite (E : Enumeration) : (range (fun m => markCode m (E.modulus m))).Infinite := by
  apply Set.infinite_range_of_injective
  intro n m eq
  have h := Nat.succ.inj eq
  exact (Nat.pair_eq_pair.mp h).1

theorem hard_abstract (E : Enumeration) : ∀ j, (hardFamily E j).Infinite := by
  intro j
  apply (core_infinite E).mono
  rintro _ ⟨m,rfl⟩
  exact (mark_final E _ m).mpr rfl j

theorem hard_success (E : Enumeration) : ∃ G, Successful (hardFamily E) G := by
  let core := range (fun m => markCode m (E.modulus m))
  refine ⟨fun _ => core,(semantic (hardFamily E) (fun _ => core)).mpr ⟨fun _ => core_infinite E,?_⟩⟩
  rintro x _ ⟨m,rfl⟩ i _
  exact (mark_final E _ m).mpr rfl i

end MemorylessOracle
