module

public import SolvedProblems.FiniteHaltingColors
public import SolvedProblems.MemorylessOracle

@[expose] public section
namespace HaltingColors
open MemorylessOracle Nat.Partrec.Code Classical
open scoped Computability

def Halts (seen : ℕ → ℕ → Bool) (x : ℕ) := ∃ t,seen t x = true

noncomputable def runtime (seen : ℕ → ℕ → Bool) (x : ℕ) (halts : Halts seen x) :=
  Nat.find halts

/-- Bounding each halting runtime at its size is equivalent to bounding all
the color records at size n when the bound is evaluated on every n ≥ size. -/
def BoundsRecord (seen : ℕ → ℕ → Bool) (size color : ℕ → ℕ) (i : ℕ) (u : ℕ → ℕ) :=
  ∀ x, ∀ run : Halts seen x, color x = i → ∀ n ≥ size x, runtime seen x run ≤ u n

theorem record_recovery {seen : ℕ → ℕ → Bool} (cs : Computable₂ seen)
    (later : ∀ {s t}, s ≤ t → ∀ x, seen s x = true → seen t x = true)
    {size color : ℕ → ℕ} (sz : Computable size) (cc : Computable color)
    {i} (hard : K ≤₀ fun x => Halts seen x ∧ color x = i) (u : ℕ → ℕ)
    (bound : BoundsRecord seen size color i u) : (halts : ℕ →. ℕ) ≤ᵀ (u : ℕ →. ℕ) := by
  obtain ⟨f,cf,reduces⟩ := hard
  let check (n : ℕ) :=
    bif (decide (color n.unpair.1=i) && seen n.unpair.2 n.unpair.1) then 1 else 0
  let fst := Computable.fst.comp Computable.unpair
  let snd := Computable.snd.comp Computable.unpair
  have pred := (Primrec.to_comp Primrec.eq.decide).to₂.comp (cc.comp fst) (Computable.const i)
  have computableCheck : Computable check := Computable.cond
    ((Primrec.to_comp (Primrec.dom_bool₂ (· && ·))).to₂.comp pred (cs.comp snd fst))
    (Computable.const 1) (Computable.const 0)
  have self : Rel (u : ℕ →. ℕ) u := Nat.RecursiveIn.oracle _ (Set.mem_singleton _)
  have out := rel_comp (rel_of_comp (O := (u : ℕ →. ℕ)) computableCheck)
    (rel_pair (rel_of_comp cf) (rel_comp self (rel_of_comp (sz.comp cf))))
  apply (rel_iff ..).mp
  apply out.of_eq
  intro x
  change Part.some (check (Nat.pair (f x) (u (size (f x))))) = Part.some (halts x)
  have test : (color (f x)=i ∧ seen (u (size (f x))) (f x)=true) ↔ K x := by
    rw [reduces x]
    constructor
    · rintro ⟨ci,hi⟩
      exact ⟨⟨_,hi⟩,ci⟩
    · rintro ⟨hx,ci⟩
      exact ⟨ci,later (bound _ hx ci _ le_rfl) _ (Nat.find_spec hx)⟩
  simp only [check,Nat.unpair_pair,halts]
  change Part.some (bif _ then 1 else 0) = Part.some (if K x then 1 else 0)
  by_cases ok : K x
  · obtain ⟨eq,h⟩ := test.mpr ok
    simp [ok,eq,h]
  · have no := mt test.mp ok
    by_cases eq : color (f x)=i
    · have falseBit : seen (u (size (f x))) (f x)=false :=
        Bool.eq_false_iff.mpr (fun e => no ⟨eq,e⟩)
      simp [ok,eq,falseBit]
    · simp [ok,eq]

/-- Nonsplittability of the runtime records of any effectively universal machine
system with computable bounded simulation and a computable size function. -/
theorem finite_color_obstruction {seen : ℕ → ℕ → Bool} (cs : Computable₂ seen)
    (later : ∀ {s t}, s ≤ t → ∀ x, seen s x = true → seen t x = true)
    (compile : K ≤₀ Halts seen) {size color : ℕ → ℕ} (sz : Computable size) (cc : Computable color)
    (r : ℕ) (colors : ∀ x,color x < r) : ∃ i < r,
      (K ≤₀ fun w => Halts seen w ∧ color w=i) ∧ ∀ u, BoundsRecord seen size color i u →
        (halts : ℕ →. ℕ) ≤ᵀ (u : ℕ →. ℕ) := by
  obtain ⟨i,hi,hard⟩ := nonsplittability compile r color cc colors
  exact ⟨i,hi,hard,record_recovery cs later sz cc hard⟩

def seenBy (s q : ℕ) :=
  (evaln s (Denumerable.ofNat Nat.Partrec.Code q.unpair.1) q.unpair.2).isSome

theorem universal_clock (q : ℕ) : Halts seenBy q ↔ K q := by
  constructor
  · rintro ⟨s,ok⟩
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp ok
    exact Part.dom_iff_mem.mpr ⟨v,evaln_sound hv⟩
  · intro h
    obtain ⟨v,hv⟩ := Part.dom_iff_mem.mp h
    obtain ⟨s,hs⟩ := evaln_complete.mp hv
    exact ⟨s,Option.isSome_iff_exists.mpr ⟨v,hs⟩⟩

/-- Concrete instance for Mathlib's universal partial-recursive interpreter. -/
theorem universal_records {size color : ℕ → ℕ} (sz : Computable size) (cc : Computable color)
    (r : ℕ) (colors : ∀ x,color x < r) :
    ∃ i < r, (K ≤₀ fun w => Halts seenBy w ∧ color w=i) ∧
      ∀ u, BoundsRecord seenBy size color i u → (halts : ℕ →. ℕ) ≤ᵀ (u : ℕ →. ℕ) := by
  let xy := Computable.unpair.comp (@Computable.snd ℕ ℕ _ _)
  have code := (Primrec.ofNat Nat.Partrec.Code).to_comp.comp (Computable.fst.comp xy)
  have v := primrec_evaln.to_comp.comp ((Computable.fst.pair code).pair (Computable.snd.comp xy))
  apply finite_color_obstruction (seen := seenBy) (Primrec.option_isSome.to_comp.comp v) _ ⟨id,Computable.id,fun x => (universal_clock x).symm⟩
    sz cc r colors
  intro s t st x hit
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hit
  exact Option.isSome_iff_exists.mpr ⟨v,evaln_mono st hv⟩

end HaltingColors
