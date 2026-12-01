module
public import SolvedProblems.ResistanceQueryIsometry
public import SolvedProblems.ResistanceQueryStrategy
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
@[expose] public section
noncomputable section
namespace ResistanceSwitch
open Finset SimpleGraph ResistanceLifts ResistanceQuery Matrix

variable {V : Type} [Fintype V] [DecidableEq V]
def leafGraph (G : SimpleGraph V) (s : V) : SimpleGraph (Option V) where
  Adj
    | none,none => False
    | some i,none => i=s
    | none,some i => i=s
    | some i,some j => G.Adj i j
  symm := ⟨by rintro (_|i) (_|j) h <;> first | exact h | exact h.symm⟩
  loopless := ⟨by rintro (_|i);exact id;exact G.loopless.irrefl i⟩

def oldEmbedding (G : SimpleGraph V) (s : V) : G ↪g leafGraph G s where
  toFun := some
  inj' := Option.some_injective _
  map_rel_iff' := Iff.rfl

theorem leaf_connected {G : SimpleGraph V} (h : G.Connected) (s : V) : (leafGraph G s).Connected := by
  have r (x : Option V) : (leafGraph G s).Reachable x (some s) := by
    cases x with
    | none=>exact (show (leafGraph G s).Adj none (some s) from rfl).reachable
    | some i=>exact (h i s).map (oldEmbedding G s).toHom
  exact ⟨fun i j=>(r i).trans (r j).symm⟩

def extend (u : V→ℝ) (s : V) (c : ℝ) : Option V→ℝ
  | none=>u s+c
  | some i=>u i

theorem extended_old (G : SimpleGraph V) [DecidableRel G.Adj] (s : V) (u : V→ℝ) (c : ℝ) (i : V) :
    letI : DecidableRel (leafGraph G s).Adj:=Classical.decRel _
    ((leafGraph G s).lapMatrix ℝ *ᵥ extend u s c) (some i)= (G.lapMatrix ℝ *ᵥ u) i - if i=s then c else 0 := by
  classical
  rw [lap_all,lap_all,Fintype.sum_option]
  by_cases e:i=s
  · subst i;simp [leafGraph,extend];ring_nf;congr 1
    apply sum_congr rfl;intro j _;by_cases a:G.Adj s j <;> simp [a]
  · simp [leafGraph,extend,e];apply sum_congr rfl;intro j _;by_cases a:G.Adj i j <;> simp [a]

theorem extended_leaf (G : SimpleGraph V) (s : V) (u : V→ℝ) (c : ℝ) :
    letI : DecidableRel (leafGraph G s).Adj:=Classical.decRel _
    ((leafGraph G s).lapMatrix ℝ *ᵥ extend u s c) none=c := by
  classical
  rw [lap_all,Fintype.sum_option]
  simp [leafGraph,extend]
  rw [sum_eq_single s]
  · simp
  · intro j _ ne;simp [ne]
  · simp

theorem potential_old {G : SimpleGraph V} {i j : V} {u : V→ℝ} (h : UnitPotential G i j u) (s : V) :
    UnitPotential (leafGraph G s) (some i) (some j) (extend u s 0) := by
  classical
  unfold UnitPotential at h ⊢
  ext x;cases x with
  | none=>rw [extended_leaf];simp
  | some x=>rw [extended_old];simpa using congrFun h x

theorem potential_leaf {G : SimpleGraph V} {s j : V} {u : V→ℝ} (h : UnitPotential G s j u) :
    UnitPotential (leafGraph G s) none (some j) (extend u s 1) := by
  classical
  unfold UnitPotential at h ⊢
  ext x;cases x with
  | none=>rw [extended_leaf];simp
  | some x=>rw [extended_old,congrFun h x];simp

theorem potential_swap {G : SimpleGraph V} {s j : V} {u : V→ℝ} (h : UnitPotential G s j u) : UnitPotential G j s (-u) := by
  classical
  unfold UnitPotential at h ⊢;rw [mulVec_neg,h];ext x;simp

theorem constant_potential (G : SimpleGraph V) (x : V) : UnitPotential G x x (fun _=>0) := by
  classical
  unfold UnitPotential;ext i;rw [lap_all];simp

theorem zero_read (G : SimpleGraph V) (i : V) : resistance G i i=0 := by
  simpa using resistance_of_potential (.refl i) (constant_potential G i)

def requestOld (s : V) : Option V × Option V→V×V
  | (some i,some j)=>(i,j)
  | (none,some i) | (some i,none)=>(s,i)
  | (none,none)=>(s,s)
def adaptedAnswer : Option V × Option V→ℝ→ℝ
  | (some _,some _),r=>r
  | (none,none),_=>0
  | _,r=>1+r

theorem pendant_reading {G : SimpleGraph V} (conn : G.Connected) (sol : ∀i j,∃u,UnitPotential G i j u)
    (s : V) (q : Option V×Option V) :
    resistance (leafGraph G s) q.1 q.2=adaptedAnswer q (resistance G (requestOld s q).1 (requestOld s q).2) := by
  have hc:=leaf_connected conn s
  rcases q with ⟨_|i,_|j⟩ <;> simp only [requestOld,adaptedAnswer]
  · exact zero_read _ _
  · obtain ⟨u,hu⟩:=sol s j
    rw [resistance_of_potential (hc _ _) (potential_leaf hu),resistance_of_potential (conn _ _) hu]
    simp [extend,adaptedAnswer,requestOld];ring
  · obtain ⟨u,hu⟩:=sol s i
    rw [resistance_of_potential (hc _ _) (potential_swap (potential_leaf hu)),resistance_of_potential (conn _ _) hu]
    simp [extend,adaptedAnswer,requestOld];ring
  · obtain ⟨u,hu⟩:=sol i j
    rw [resistance_of_potential (hc _ _) (potential_old hu s),resistance_of_potential (conn _ _) hu];rfl

/-- An adaptive algorithm on the odd-order graph makes at most one old query per round. -/
def removeLeaf (s : V) {q : ℕ} : Strategy (Option V×Option V) q→Strategy (V×V) q
  | .done b=>.done b
  | .ask x next=>.ask (requestOld s x) (fun z=>removeLeaf s (next (adaptedAnswer x z)))

theorem eval_removeLeaf (s : V) {q : ℕ} (A : Strategy (Option V×Option V) q) {G : SimpleGraph V} (conn : G.Connected)
    (sol : ∀i j,∃u,UnitPotential G i j u) :
    eval (removeLeaf s A) (fun ij=>resistance G ij.1 ij.2)=eval A (fun ij=>resistance (leafGraph G s) ij.1 ij.2) := by
  induction A with
  | done=>rfl
  | ask x next ih=>simp only [removeLeaf,eval];rw [pendant_reading conn sol s x];exact ih _
end ResistanceSwitch
