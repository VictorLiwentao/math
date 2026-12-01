module
public import SolvedProblems.ResistanceAdjacencyLower
@[expose] public section
noncomputable section
namespace ResistanceQuery
open MeasureTheory ResistanceSwitch ResistanceLifts
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

def observe (G : SimpleGraph V) (q : V×V) := resistance G q.1 q.2

def move (e : V≃W) {q : ℕ} : Strategy (W×W) q→Strategy (V×V) q
  | .done b=>.done b
  | .ask ij next=>.ask (e.symm ij.1,e.symm ij.2) (fun z=>move e (next z))

theorem move_eval (e : V≃W) (G : SimpleGraph V) (hc : G.Connected) {q : ℕ} (A : Strategy (W×W) q) :
    eval (move e A) (observe G)=eval A (observe (relabel G e)) := by
  have matchQ (ij : W×W) : observe G (e.symm ij.1,e.symm ij.2)=observe (relabel G e) ij := by
    have h:=resistance_iso (labelIso G e) hc (e.symm ij.1) (e.symm ij.2)
    change resistance (relabel G e) (e (e.symm ij.1)) (e (e.symm ij.2))=_ at h
    simpa [observe] using h.symm
  induction A with | done=>rfl | ask x next ih=>simp only [move,eval,matchQ];exact ih _

theorem move_reliable (e : V≃W) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) {q : ℕ} (A : Ω→Strategy (W×W) q)
    (a b : V) (E : ℕ) (ok : Reliable μ A (e a) (e b) E) : Reliable μ (fun w=>move e (A w)) a b E := by
  intro G h
  let iso:=labelIso G e
  have ph : Promised E (relabel G e) := ⟨iso.connected_iff.mp h.1,width_iso iso h.2.1,(Nat.card_congr iso.mapEdgeSet).symm.trans h.2.2⟩
  have eq : Success (fun w=>move e (A w)) G a b=Success A (relabel G e) (e a) (e b) := by
    ext w
    change (eval (move e (A w)) (observe G)=true ↔ G.Adj a b) ↔ (eval (A w) (observe (relabel G e))=true ↔ (relabel G e).Adj (e a) (e b))
    rw [move_eval e G h.1]
    exact iff_congr Iff.rfl iso.map_rel_iff.symm
  rw [eq];exact ok _ ph

theorem pair_equiv (hc : Fintype.card V=Fintype.card W) {a b : V} (ab : a≠b) {s t : W} (st : s≠t) :
    ∃ e : V≃W,e a=s ∧ e b=t := by
  let f:=Fintype.equivOfCardEq hc
  let g:=f.trans (Equiv.swap (f a) s)
  have ga : g a=s := by simp [g]
  have gb : g b≠s := by rw [←ga];exact fun e=>ab ((g.injective e).symm)
  refine ⟨g.trans (Equiv.swap (g b) t),?_,?_⟩
  · simp [ga,Equiv.swap_apply_of_ne_of_ne gb.symm st]
  · simp

/-- On every sufficiently large order, even if the exact linear edge count and a
treewidth-three promise are revealed, success probability two thirds on every input
forces a quadratic worst-case query budget. Arbitrary distinct terminal labels are allowed. -/
theorem quadratic_lower {n : ℕ} (hn : 202≤n) (s t : Fin n) (st : s≠t) :
    ∃ E≤3*n,∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
       (q : ℕ) (A : Ω→Strategy (Fin n×Fin n) q),Reliable μ A s t E→n^2<9000000*q := by
  let m:=(n-2)/2
  have hm : 100≤m := by dsimp [m];omega
  have n_le : n≤3*m := by dsimp [m];omega
  have finish {q : ℕ} (bd : m*m<1000000*q) : n^2<9000000*q := by
    have a:=Nat.pow_le_pow_left n_le 2
    nlinarith only [a,bd]
  have parity:n=2*m+2 ∨ n=2*m+3 := by dsimp [m];omega
  rcases parity with even|odd
  · have count : Fintype.card (Label m)=Fintype.card (Fin n) := by simp [Label,even];omega
    obtain ⟨e,es,et⟩:=pair_equiv count (a:=Sum.inl false) (b:=Sum.inl true) (by simp) st
    refine ⟨5*m,by omega,?_⟩
    intro Ω _ μ _ q A ok
    apply finish
    apply even_lower hm μ (fun w=>move e (A w))
    apply move_reliable;simpa [es,et] using ok
  · have count : Fintype.card (Option (Label m))=Fintype.card (Fin n) := by simp [Label,odd];omega
    obtain ⟨e,es,et⟩:=pair_equiv count (a:=some (Sum.inl false)) (b:=some (Sum.inl true)) (by simp) st
    refine ⟨5*m+1,by omega,?_⟩
    intro Ω _ μ _ q A ok
    apply finish
    apply odd_lower hm μ (fun w=>move e (A w))
    apply move_reliable;simpa [es,et] using ok

end ResistanceQuery
