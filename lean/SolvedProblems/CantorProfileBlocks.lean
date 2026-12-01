module

public import SolvedProblems.CantorProfileGauge

@[expose] public section
noncomputable section
namespace CantorProfile
open Set Finset Filter Topology

abbrev Branch := ℕ→Bool
def word (s : Branch) (n : ℕ) := List.ofFn (fun i : Fin n=>s i)
def code (s : Branch) (n : ℕ) := Encodable.encode (word s n)

theorem code_inj (s : Branch) : Function.Injective (code s) := by
  intro i j eq
  have := congrArg List.length (Encodable.encode_injective eq)
  simpa [word] using this

theorem prefix_of_code_eq {s t : Branch} {i j : ℕ} (eq : code s i=code t j) :
    i=j ∧ ∀k < i,s k=t k := by
  have e : word s i=word t j := Encodable.encode_injective eq
  have len:=congrArg List.length e
  have h : i=j := by simpa [word] using len
  subst j
  refine ⟨rfl,?_⟩
  intro k hk
  have z:=List.ofFn_injective e
  exact congrFun z ⟨k,hk⟩

def boundary : ℕ→ℕ
  | 0=>0
  | j+1=>3*boundary j+j+2

theorem boundary_step (j : ℕ) : boundary j < boundary (j+1) := by rw [boundary];omega
theorem boundary_mono : StrictMono boundary := strictMono_nat_of_lt_succ boundary_step
theorem boundary_ge (j : ℕ) : j≤boundary j := boundary_mono.id_le j

def positions (s : Branch) : Set ℕ :=
  {i | ∃k, i∈Set.Ico (boundary (code s k)) (boundary (code s k+1))}

theorem block_active (s : Branch) (k : ℕ) :
    Finset.Ico (boundary (code s k)) (boundary (code s k+1))⊆active (positions s) (boundary (code s k+1)) := by
  classical
  intro i hi
  obtain ⟨a,b⟩:=Finset.mem_Ico.mp hi
  exact mem_filter.mpr ⟨mem_range.mpr b,k,a,b⟩

theorem block_weight (s : Branch) (k : ℕ) :
    2*boundary (code s k)+code s k+2≤count (positions s) (boundary (code s k+1)) := by
  have h:=Finset.card_le_card (block_active s k)
  rw [Nat.card_Ico] at h
  have len : boundary (code s k+1)-boundary (code s k)=2*boundary (code s k)+code s k+2 := by rw [boundary]; omega
  rw [len] at h
  exact h

theorem positions_infinite (s : Branch) : (positions s).Infinite := by
  have inc : Set.range (fun k=>boundary (code s k))⊆positions s := by
    rintro _ ⟨k,rfl⟩
    exact ⟨k,le_rfl,boundary_step _⟩
  exact (Set.infinite_range_of_injective (boundary_mono.injective.comp (code_inj s))).mono inc

theorem block_excluded {t s : Branch} {k i a : ℕ} (ha : a < k) (ne : s a≠t a)
    (lo : boundary (code s k)≤ i) (hi : i < boundary (code s k+1)) :
    i∉positions t := by
  rintro ⟨j,hj,hj'⟩
  have e : code s k=code t j := by
    rcases lt_trichotomy (code s k) (code t j) with h|e|h
    · exact False.elim ((hi.trans_le ((boundary_mono.monotone (Nat.succ_le_of_lt h)).trans hj)).false)
    · exact e
    · exact False.elim ((hj'.trans_le ((boundary_mono.monotone (Nat.succ_le_of_lt h)).trans lo)).false)
  exact ne ((prefix_of_code_eq e).2 a ha)

end CantorProfile
