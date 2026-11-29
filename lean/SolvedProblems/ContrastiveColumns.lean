module

public import SolvedProblems.TelltaleUpper

@[expose] public section
namespace RobustTelltales.Columns
open Finset MemorylessOracle

/-- Even indices are base supports, odd ones represent a candidate first
halting stage. Inactive candidates omit a fresh private marker. -/
def base (e : ℕ) := 2*e
def trial (e t : ℕ) := 2*(Nat.pair e t)+1
def source (i : ℕ) := (i/2).unpair.1
def stage (i : ℕ) := (i/2).unpair.2
def active (hit : ℕ → ℕ → Bool) (i : ℕ) : Bool := decide (i%2=1) && hit (source i) (stage i)
def owner (hit : ℕ → ℕ → Bool) (i : ℕ) := bif active hit i then base (source i) else i
def marker (c : ℕ) := Nat.pair c 0
def entry (c t a : ℕ) := Nat.pair c (Nat.pair t a + 1)
def block (q c t : ℕ) := (range q).image (entry c t)

def extra (hit : ℕ → ℕ → Bool) (q i : ℕ) :=
  if active hit i then block q (owner hit i) (stage i) else ∅

def language (hit : ℕ → ℕ → Bool) (q i : ℕ) :=
  {x : ℕ | x ≠ marker (owner hit i) ∧ x ∉ extra hit q i}

theorem entry_inj (c t : ℕ) : Function.Injective (entry c t) := by
  intro a b eq
  have e := congrArg (fun n : ℕ => (n.unpair.2-1).unpair.2) eq
  simpa [entry] using e

theorem block_card (q c t) : (block q c t).card = q := by
  rw [block,Finset.card_image_of_injective _ (entry_inj c t),Finset.card_range]

theorem same_column {hit q i x} (hx : x ∉ language hit q i) : x.unpair.1 = owner hit i := by
  by_contra ne
  apply hx
  refine ⟨fun eq => ne (by simp [eq,marker]),?_⟩
  intro he
  unfold extra at he
  split at he
  · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp he
    simp [entry] at ne
  · simp at he

theorem base_eq (hit : ℕ → ℕ → Bool) (q e) :
    language hit q (base e) = {x | x ≠ marker (base e)} := by
  ext x
  simp [language,extra,owner,active,base]

theorem trial_parts (hit : ℕ → ℕ → Bool) (e t) :
    source (trial e t) = e ∧ stage (trial e t) = t ∧ active hit (trial e t) = hit e t := by
  have h : (2 * Nat.pair e t+1)/2 = Nat.pair e t := by omega
  simp [source,stage,active,trial,h]

theorem active_id {hit i} (h : active hit i = true) : i = trial (source i) (stage i) := by
  have odd : i%2=1 := (show i%2=1 ∧ hit (source i) (stage i) = true by simpa [active] using h).1
  simp [trial,source,stage]
  omega

theorem unicity {hit : ℕ → ℕ → Bool}
    (unique : ∀ e t s, hit e t = true → hit e s = true → t=s)
    {i j} (hi : active hit i = true) (hj : active hit j = true)
    (co : owner hit i = owner hit j) : i = j := by
  have so : source i = source j := by simpa [owner,hi,hj,base] using co
  have ti := (show i%2=1 ∧ hit (source i) (stage i) = true by simpa [active] using hi).2
  have tj := (show j%2=1 ∧ hit (source j) (stage j) = true by simpa [active] using hj).2
  have same := unique _ _ _ ti (so ▸ tj)
  exact (active_id hi).trans ((congrArg₂ trial so same).trans (active_id hj).symm)

theorem covering {hit : ℕ → ℕ → Bool} (q)
    (unique : ∀ e t s, hit e t = true → hit e s = true → t=s) : Covering (language hit q) := by
  intro i j
  by_cases eq : owner hit i = owner hit j
  · cases hi : active hit i <;> cases hj : active hit j
    · exact Or.inl (fun x hx => ⟨eq ▸ hx.1,by simp [extra,hj]⟩)
    · exact Or.inr (Or.inl (fun x hx => ⟨eq.symm ▸ hx.1,by simp [extra,hi]⟩))
    · exact Or.inl (fun x hx => ⟨eq ▸ hx.1,by simp [extra,hj]⟩)
    · exact Or.inl ((unicity unique hi hj eq) ▸ Set.Subset.rfl)
  · right; right
    apply Set.eq_univ_of_forall
    intro x
    by_cases h : x ∈ language hit q i
    · exact Or.inl h
    · exact Or.inr (by by_contra b; exact eq ((same_column h).symm.trans (same_column b)))

theorem smaller {hit : ℕ → ℕ → Bool} (q : ℕ) {i j} (sub : language hit q j ⊂ language hit q i) :
    owner hit i = owner hit j ∧ active hit j = true := by
  have marker_no : marker (owner hit i) ∉ language hit q i := fun h => h.1 rfl
  have co : owner hit i = owner hit j := by
    simpa [marker] using same_column (fun h => marker_no (sub.1 h))
  refine ⟨co,?_⟩
  cases h : active hit j with
  | true => rfl
  | false => exact False.elim (sub.2 (fun x hx => ⟨co ▸ hx.1,by simp [extra,h]⟩))

theorem promised {hit : ℕ → ℕ → Bool} (q)
    (unique : ∀ e t s, hit e t = true → hit e s = true → t=s) :
    ∀ i, ∃ T, Tell q (language hit q) i T := by
  classical
  intro i
  by_cases sub : ∃ j,language hit q j ⊂ language hit q i
  · obtain ⟨j,hj⟩ := sub
    obtain ⟨eq,aj⟩ := smaller q hj
    have ai : active hit i = false := Bool.eq_false_iff.mpr (fun a =>
      hj.2 ((unicity unique a aj eq) ▸ Set.Subset.rfl))
    let T := block q (owner hit j) (stage j)
    refine ⟨T,fun x hx => ⟨?_,by simp [extra,ai]⟩,?_⟩
    · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
      intro he
      have z := congrArg (fun n : ℕ => n.unpair.2) he
      simp [entry,marker] at z
    · intro k hk
      obtain ⟨eq',ak⟩ := smaller q hk
      have ke : k=j := unicity unique ak aj (eq'.symm.trans eq)
      subst k
      have all : missed T (language hit q j)=T := by
        apply Finset.filter_true_of_mem
        exact fun x hx h => h.2 (by simpa [extra,aj,T] using hx)
      rw [all,block_card]
  · exact ⟨∅,by simp,fun j h => False.elim (sub ⟨j,h⟩)⟩

end RobustTelltales.Columns
