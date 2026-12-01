module
public import SolvedProblems.ResistanceAdjacencyTheorem
public import SolvedProblems.ResistancePlanarWitnesses
@[expose] public section
noncomputable section
namespace ResistancePlanarity
open SimpleGraph ResistanceSwitch ResistanceQuery MeasureTheory ResistanceLifts
variable {V W A : Type}

theorem minor_map {H : SimpleGraph A} {G : SimpleGraph V} {J : SimpleGraph W} (e : G ≃g J) (h : Minor H G) : Minor H J := by
  classical
  obtain ⟨B,c,dis,edge⟩:=h
  let C:=fun i=>e.symm ⁻¹' B i
  refine ⟨C,?_,?_,?_⟩
  · intro i
    let f : G.induce (B i) ≃g J.induce (C i) := {
      toFun:=fun x=>⟨e x,by change e.symm (e x.val)∈B i;rw [e.symm_apply_apply];exact x.property⟩
      invFun:=fun x=>⟨e.symm x,x.property⟩
      left_inv:=fun x=>Subtype.ext (e.left_inv x.val)
      right_inv:=fun x=>Subtype.ext (e.right_inv x.val)
      map_rel_iff':=e.map_rel_iff }
    exact f.connected_iff.mp (c i)
  · intro i j ne;exact (dis i j ne).preimage _
  · intro i j adj
    obtain ⟨x,hx,y,hy,edge⟩:=edge i j adj
    exact ⟨e x,by change e.symm (e x)∈B i;rw [e.symm_apply_apply];exact hx,
      e y,by change e.symm (e y)∈B j;rw [e.symm_apply_apply];exact hy,e.map_rel_iff.mpr edge⟩

theorem planar_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : WagnerPlanar G ↔ WagnerPlanar H :=
  ⟨fun h=>⟨fun a=>h.1 (minor_map e.symm a),fun b=>h.2 (minor_map e.symm b)⟩,
    fun h=>⟨fun a=>h.1 (minor_map e a),fun b=>h.2 (minor_map e b)⟩⟩

def flip {Q : Type} {q : ℕ} : Strategy Q q→Strategy Q q
  | .done b=>.done (!b)
  | .ask x next=>.ask x (fun r=>flip (next r))
theorem eval_flip {Q : Type} {q : ℕ} (A : Strategy Q q) (f : Q→ℝ) : eval (flip A) f= !eval A f := by
  induction A with | done=>rfl | ask x next ih=>exact ih _

def Good {V Ω : Type} [Fintype V] [DecidableEq V] {q : ℕ} (A : Ω→Strategy (V×V) q) (G : SimpleGraph V) :=
  {w|eval (A w) (observe G)=true ↔ WagnerPlanar G}
def Decides {V Ω : Type} [Fintype V] [DecidableEq V] [MeasurableSpace Ω] (μ : Measure Ω)
    {q : ℕ} (A : Ω→Strategy (V×V) q) (E : ℕ) := ∀G : SimpleGraph V,Promised E G→
      MeasurableSet (Good A G) ∧ ((2:ℕ):ℝ)/((3:ℕ):ℝ)≤μ.real (Good A G)

theorem planar_even {m q : ℕ} (hm : 100≤m) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω→Strategy (Request m) q) (ok : Decides μ A (5*m)) : m*m<1000000*q := by
  apply hard_budget hm μ (fun w=>flip (A w));intro σ S hc b
  let G:=witness σ S hc b
  have z:=ok G (witness_promise σ S hc b)
  have e : Good A G={w|eval (flip (A w)) (readingOracle G)=b} := by
    ext w;change (eval (A w) (readingOracle G)=true ↔ WagnerPlanar G) ↔ eval (flip (A w)) (readingOracle G)=b;rw [witness_planarity,eval_flip]
    change (eval (A w) (readingOracle G)=true ↔ b=false) ↔ _
    cases b <;> cases eval (A w) (readingOracle G) <;> decide
  rw [←e];exact z

theorem planar_odd {m q : ℕ} (hm : 100≤m) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω→Strategy (Option (Label m)×Option (Label m)) q) (ok : Decides μ A (5*m+1)) : m*m<1000000*q := by
  let s : Label m:=.inl false
  let M:=fun w=>flip (removeLeaf s (A w))
  apply hard_budget hm μ M;intro σ S hc b
  let G:=witness σ S hc b
  have p:=witness_promise σ S hc b
  have z:=ok (leafGraph G s) ⟨leaf_connected p.1 s,leaf_width p.2.1 s,(leaf_card G s).trans (congrArg (·+1) p.2.2)⟩
  have eq : Good A (leafGraph G s)={w|eval (M w) (readingOracle G)=b} := by
    ext w;change (eval (A w) (observe (leafGraph G s))=true ↔ WagnerPlanar _) ↔ eval (flip _) _=b
    rw [witness_leaf_planarity,eval_flip]
    have e:=eval_removeLeaf s (A w) p.1 (witness_solvable σ S hc b)
    change eval (removeLeaf s (A w)) (readingOracle G)=eval (A w) (observe (leafGraph G s)) at e
    rw [e];cases b <;> cases eval (A w) (observe (leafGraph G s)) <;> decide
  rw [←eq];exact z

theorem move_decides [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] (e : V≃W) {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) {q : ℕ} (A : Ω→Strategy (W×W) q) (E : ℕ) (ok : Decides μ A E) : Decides μ (fun w=>move e (A w)) E := by
  intro G h
  let iso:=labelIso G e
  have ph : Promised E (relabel G e) := ⟨iso.connected_iff.mp h.1,width_iso iso h.2.1,(Nat.card_congr iso.mapEdgeSet).symm.trans h.2.2⟩
  have eq : Good (fun w=>move e (A w)) G=Good A (relabel G e) := by
    ext w;change (eval (move e (A w)) (observe G)=true ↔ WagnerPlanar G) ↔ _
    rw [move_eval e G h.1,planar_iso iso];rfl
  rw [eq];exact ok _ ph

theorem planarity_quadratic_lower (n : ℕ) (hn : 202≤n) : ∃E≤3*n,∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (q : ℕ) (A : Ω→Strategy (Fin n×Fin n) q),Decides μ A E→n^2<9000000*q := by
  let m:=(n-2)/2
  have hm : 100≤m := by dsimp [m];omega
  have n_le : n≤3*m := by dsimp [m];omega
  have finish {q : ℕ} (bd : m*m<1000000*q) : n^2<9000000*q := by
    have a:=Nat.pow_le_pow_left n_le 2;nlinarith only [a,bd]
  have parity:n=2*m+2 ∨ n=2*m+3 := by dsimp [m];omega
  rcases parity with even|odd
  · let e:Label m≃Fin n:=Fintype.equivOfCardEq (by simp [Label,even];omega)
    refine ⟨5*m,by omega,?_⟩
    intro Ω _ μ _ q A h;exact finish (planar_even hm μ _ (move_decides e μ A _ h))
  · let e:Option (Label m)≃Fin n:=Fintype.equivOfCardEq (by simp [Label,odd];omega)
    refine ⟨5*m+1,by omega,?_⟩
    intro Ω _ μ _ q A h;exact finish (planar_odd hm μ _ (move_decides e μ A _ h))
end ResistancePlanarity
