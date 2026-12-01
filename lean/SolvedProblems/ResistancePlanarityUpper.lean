module
public import SolvedProblems.ResistanceQueryUpper
public import SolvedProblems.ResistancePlanarMinor
@[expose] public section
noncomputable section
namespace ResistanceQuery
open ResistanceRecovery ResistanceLifts ResistancePlanarity Finset

def readProperty {n : ℕ} (P : SimpleGraph (Fin n)→Prop) (log : List ((Fin n×Fin n)×ℝ)) : Bool := by
  classical
  exact decide (∃H : SimpleGraph (Fin n),H.Connected ∧ P H ∧ ∀qr∈log,oracle H qr.1=qr.2)

theorem property_batch {n : ℕ} (P : SimpleGraph (Fin n)→Prop) (G : SimpleGraph (Fin n)) (conn : G.Connected) :
    eval (batch (pairs n).toList (readProperty P)) (oracle G)=true ↔ P G := by
  classical
  rw [eval_batch];simp only [readProperty,decide_eq_true_eq]
  constructor
  · rintro ⟨H,ch,prop,resp⟩
    have logs : ((pairs n).toList.map (fun q=>(q,oracle G q)))=(pairs n).toList.map (fun q=>(q,oracle H q)) := by
      apply List.map_congr_left
      intro q hq
      exact congrArg (Prod.mk q) (resp (q,oracle G q) (List.mem_map.mpr ⟨q,hq,rfl⟩)).symm
    have same : G=H := by
      ext s t;rw [←upper s t G conn,←upper s t H ch]
      simp only [reconstruct,eval_batch,logs]
    exact same ▸ prop
  · intro h
    refine ⟨G,conn,h,?_⟩
    intro qr hqr;obtain ⟨q,_,rfl⟩:=List.mem_map.mp hqr;rfl

theorem planarity_quadratic_upper (n : ℕ) : ∃q≤n^2,∃A : Strategy (Fin n×Fin n) q,
    ∀ G : SimpleGraph (Fin n),G.Connected→(eval A (oracle G)=true ↔ WagnerPlanar G) := by
  refine ⟨(pairs n).toList.length,?_,batch (pairs n).toList (readProperty WagnerPlanar),fun G c=>property_batch _ G c⟩
  simpa using pair_budget n
end ResistanceQuery
