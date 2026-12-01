module
public import SolvedProblems.ResistanceSwitchNetwork
@[expose] public section
noncomputable section
namespace ResistanceSwitch
open ResistanceLifts Finset Matrix
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

theorem lap_all (G : SimpleGraph V) [DecidableRel G.Adj] (u : V→ℝ) (x : V) :
    (G.lapMatrix ℝ *ᵥ u) x=∑ y,if G.Adj x y then u x-u y else 0 := by
  rw [SimpleGraph.lapMatrix_mulVec_apply',←sum_filter]
  congr 1;ext y;rw [SimpleGraph.mem_neighborFinset,mem_filter];simp

theorem potential_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {a b : V} {u : V→ℝ}
    (hu : UnitPotential G a b u) : UnitPotential H (e a) (e b) (u ∘ e.symm) := by
  classical
  unfold UnitPotential at hu ⊢
  ext y
  obtain ⟨x,rfl⟩:=e.surjective y
  have h:=congrFun hu x
  rw [lap_all] at h ⊢
  rw [←e.toEquiv.sum_comp (fun y=>if H.Adj (e x) y then (u ∘ e.symm) (e x)-(u ∘ e.symm) y else 0)]
  simpa [Function.comp_def,e.map_rel_iff] using h

theorem resistance_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (h : G.Connected) (a b : V) :
    resistance H (e a) (e b)=resistance G a b := by
  classical
  by_cases ex : ∃u,UnitPotential G a b u
  · obtain ⟨u,hu⟩:=ex
    rw [resistance_of_potential ((e.connected_iff.mp h) _ _) (potential_iso e hu),
      resistance_of_potential (h _ _) hu];simp
  · have eh : ¬∃v,UnitPotential H (e a) (e b) v := by
      rintro ⟨v,hv⟩
      apply ex
      exact ⟨_,by simpa using potential_iso e.symm hv⟩
    simp [resistance,ex,eh]

def relabel (G : SimpleGraph V) (e : V ≃ W) : SimpleGraph W := G.comap e.symm

def labelIso (G : SimpleGraph V) (e : V ≃ W) : G ≃g relabel G e where
  toEquiv := e
  map_rel_iff' := by simp [relabel]
end ResistanceSwitch
