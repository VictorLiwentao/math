module

public import SolvedProblems.ResistanceQueryStrategy
public import SolvedProblems.ResistanceBinaryRecovery

@[expose] public section
noncomputable section
namespace ResistanceQuery
open ResistanceRecovery ResistanceLifts Finset

def oracle {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (q : V×V) := resistance G q.1 q.2

def pairs (n : ℕ) := (univ : Finset (Fin n × Fin n)).filter (fun q=>q.1<q.2)

theorem pair_budget (n : ℕ) : (pairs n).card ≤ n^2 := by
  simpa [pairs,pow_two] using card_filter_le (univ : Finset (Fin n×Fin n)) (fun q=>q.1<q.2)

def readout {n : ℕ} (s t : Fin n) (log : List ((Fin n×Fin n)×ℝ)) : Bool := by
  classical
  exact decide (∃ H : SimpleGraph (Fin n),H.Connected ∧ H.Adj s t ∧ ∀qr∈log,oracle H qr.1=qr.2)

/-- One query per unordered distinct pair, followed by exact graph identification. -/
def reconstruct {n : ℕ} (s t : Fin n) := batch (pairs n).toList (readout s t)

theorem upper {n : ℕ} (s t : Fin n) (G : SimpleGraph (Fin n)) (conn : G.Connected) :
    eval (reconstruct s t) (oracle G)=true ↔ G.Adj s t := by
  classical
  unfold reconstruct;rw [eval_batch];simp only [readout,decide_eq_true_eq]
  constructor
  · rintro ⟨H,ch,adj,resp⟩
    obtain ⟨v⟩:=conn.nonempty
    have hn : 0<n := Fin.pos v
    let E : (pairs n)→Fin n×Fin n := fun i=>i.val
    have same:=binary_identifiability n 0 (by positivity) (Fin n) (pairs n) E (fun q=>oracle G (E q)) G H
      (Fintype.card_fin n) conn ch ?_ ?_ ?_
    · exact same ▸ adj
    · intro i j hk
      by_cases e:i=j
      · subst j;simp
      · rcases lt_or_gt_of_ne e with hij|hji
        · exact False.elim ((hk ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hij⟩⟩).1 rfl)
        · exact False.elim ((hk ⟨(j,i),mem_filter.mpr ⟨mem_univ _,hji⟩⟩).2 rfl)
    · intro q;simp [oracle]
    · intro q
      have h:=resp (E q,oracle G (E q)) (List.mem_map.mpr ⟨E q,Finset.mem_toList.mpr q.property,rfl⟩)
      change |oracle G (E q)-oracle H (E q)|≤0
      rw [h];simp
  · intro h
    refine ⟨G,conn,h,?_⟩
    intro qr hqr;obtain ⟨q,_,rfl⟩:=List.mem_map.mp hqr;rfl

theorem quadratic_upper {n : ℕ} (s t : Fin n) : ∃ q≤n^2,∃ A : Strategy (Fin n×Fin n) q,
    ∀ G : SimpleGraph (Fin n),G.Connected→(eval A (oracle G)=true ↔ G.Adj s t) := by
  refine ⟨(pairs n).toList.length,?_,reconstruct s t,fun G c=>upper s t G c⟩
  simpa using pair_budget n
end ResistanceQuery
