module

public import SolvedProblems.ResistanceSwitchWidth
public import SolvedProblems.ResistancePendantPromises
public import SolvedProblems.ResistanceRandomizedBudget

@[expose] public section
noncomputable section
namespace ResistanceQuery
open ResistanceSwitch ResistanceLifts MeasureTheory Finset
open scoped BigOperators

/-- The edge count is fixed before the unknown graph is presented. -/
def Promised {V : Type} [DecidableEq V] (E : ℕ) (G : SimpleGraph V) := G.Connected ∧ WidthThree G ∧ Nat.card G.edgeSet=E

def Success {V Ω : Type} [Fintype V] [DecidableEq V] {q : ℕ} (A : Ω→Strategy (V×V) q) (G : SimpleGraph V) (s t : V) :=
  {w | eval (A w) (fun ij=>resistance G ij.1 ij.2)=true ↔ G.Adj s t}

/-- Bounded-error correctness and output measurability on the promised inputs. -/
def Reliable {V Ω : Type} [Fintype V] [DecidableEq V] [MeasurableSpace Ω] (μ : Measure Ω)
    {q : ℕ} (A : Ω→Strategy (V×V) q) (s t : V) (E : ℕ) :=
  ∀ G : SimpleGraph V,Promised E G→MeasurableSet (Success A G s t) ∧ ((2:ℕ):ℝ)/((3:ℕ):ℝ)≤μ.real (Success A G s t)

theorem witness_promise {m : ℕ} (σ : Equiv.Perm (Fin m)) (S : Finset (Fin m)) (hc : S.card=5) (h : Bool) :
    Promised (5*m) (witness σ S hc h) :=
  ⟨witness_connected ..,witness_width ..,witness_edge_count ..⟩

theorem hard_budget {m q : ℕ} (hm : 100≤m) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω→Strategy (Request m) q)
    (ok : ∀σ S (hc : S.card=5) (h : Bool),
      MeasurableSet {w|eval (A w) (readingOracle (witness σ S hc h))=h} ∧
      (2:ℝ)/3≤μ.real {w|eval (A w) (readingOracle (witness σ S hc h))=h}) :
    m*m<1000000*q := by
  classical
  let sw (σ : Equiv.Perm (Fin m)) (S : Finset (Fin m)) := if hc:S.card=5 then readingOracle (witness σ S hc true) else base σ
  have card {S : Finset (Fin m)} (h : S∈fiveMarks m) := (mem_powersetCard.mp h).2
  have someMark : (fiveMarks m).Nonempty := card_pos.mp (by simpa [fiveMarks] using Nat.choose_pos (show 5≤m by omega))
  obtain ⟨S0,hs⟩:=someMark
  have old (σ : Equiv.Perm (Fin m)) := ok σ S0 (card hs) false
  simp_rw [base_witness] at old
  apply randomized_switch_budget hm μ A sw
  · intro σ S hs;simpa [sw,card hs] using switch_witness σ S (card hs)
  · intro σ;exact (old σ).1
  · intro σ S hs;simpa [sw,card hs] using (ok σ S (card hs) true).1
  · intro σ;exact (old σ).2
  · intro σ S hs;simpa [sw,card hs] using (ok σ S (card hs) true).2

theorem success_witness {m q : ℕ} {Ω : Type} (A : Ω→Strategy (Request m) q) (σ : Equiv.Perm (Fin m))
    (S : Finset (Fin m)) (hc : S.card=5) (h : Bool) :
    Success A (witness σ S hc h) (.inl false) (.inl true)={w|eval (A w) (readingOracle (witness σ S hc h))=h} := by
  ext w;change (eval (A w) (readingOracle _) =true ↔ _) ↔ eval (A w) (readingOracle _) = h
  rw [witness_adj];cases h <;> simp

theorem even_lower {m q : ℕ} (hm : 100≤m) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω→Strategy (Request m) q) (h : Reliable μ A (.inl false) (.inl true) (5*m)) : m*m<1000000*q := by
  apply hard_budget hm μ A;intro σ S hc b
  rw [←success_witness]
  exact h _ (witness_promise σ S hc b)

theorem canonical_solvable (b : Bool) (k : ℕ) (x y : Vertex (Interior k)) :
    ∃u,UnitPotential (network b k).graph x y u := by
  classical
  let a:=fun v=>green (kernel b k) (1/(k+5:ℝ)) v x
  let c:=fun v=>green (kernel b k) (1/(k+5:ℝ)) v y
  refine ⟨a-c,?_⟩
  unfold UnitPotential
  rw [show (fun i j=>Classical.propDecidable ((network b k).graph.Adj i j))=(inferInstance : DecidableRel (network b k).graph.Adj) from Subsingleton.elim _ _,Matrix.mulVec_sub]
  ext z;simp only [Pi.sub_apply,lap_row]
  rw [show row (network b k) a z=_ from green_row (grounded b k) z x,show row (network b k) c z=_ from green_row (grounded b k) z y]
  unfold dirac;ring

theorem witness_solvable {m : ℕ} (σ : Equiv.Perm (Fin m)) (S : Finset (Fin m)) (hs : S.card=5) (b : Bool)
    (x y : Label m) : ∃u,UnitPotential (witness σ S hs b) x y u := by
  let e:=labelIso (network b (m-5)).graph (labels (markLabels S hs) σ)
  obtain ⟨x,rfl⟩:=e.surjective x
  obtain ⟨y,rfl⟩:=e.surjective y
  obtain ⟨u,hu⟩:=canonical_solvable b _ x y
  exact ⟨_,potential_iso e hu⟩

theorem odd_lower {m q : ℕ} (hm : 100≤m) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω→Strategy (Option (Label m) × Option (Label m)) q)
    (h : Reliable μ A (some (.inl false)) (some (.inl true)) (5*m+1)) : m*m<1000000*q := by
  let s : Label m:=.inl false
  let t : Label m:=.inl true
  let M:=fun w=>removeLeaf s (A w)
  apply hard_budget hm μ M;intro σ S hc b
  let G:=witness σ S hc b
  have p:=witness_promise σ S hc b
  have z:=h (leafGraph G s) ⟨leaf_connected p.1 _,leaf_width p.2.1 _,(leaf_card _ _).trans (congrArg (·+1) p.2.2)⟩
  have same : Success A (leafGraph G s) (some s) (some t)={w|eval (M w) (readingOracle G)=b} := by
    ext w;change (eval (A w) _=true ↔ G.Adj s t) ↔ eval (M w) (readingOracle G)=b
    have e:=eval_removeLeaf s (A w) p.1 (witness_solvable σ S hc b)
    change eval (M w) (readingOracle G)=_ at e
    rw [e,witness_adj];cases b <;> simp [G]
  rw [←same];exact z
end ResistanceQuery
