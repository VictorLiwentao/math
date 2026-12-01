module

public import SolvedProblems.ProfiniteProjectiveHierarchy

@[expose] public section
noncomputable section
namespace ProfiniteGraph
open Set MeasureTheory Filter
open scoped Topology
abbrev Cantor := ℕ→Bool
abbrev Moves (k : ℕ) := Fin k→Baire

def play : (k : ℕ)→(Moves k→Prop)→Prop
  | 0,F=>F Fin.elim0
  | k+1,F=>∃y : Baire,¬play k (fun v=>F (Fin.cons y v))

theorem play_congr (k : ℕ) {A B : Moves k→Prop} (same : ∀v,A v↔B v) : play k A ↔ play k B := by
  have h:=funext (fun v=>propext (same v));rw [h]

/-- Every positive boldface projective level has an alternating Baire-space
normal form with a closed terminal condition. -/
theorem closed_normal_form {X : Type} [TopologicalSpace X] [PolishSpace X] [T2Space X]
    {k : ℕ} {A : X→Prop} (h : SigmaLevel (k+1) A) :
    ∃C : Set (X×Moves (k+1)),IsClosed C ∧ ∀x,A x ↔ play (k+1) (fun v=>(x,v)∉C) := by
  induction k generalizing X with
  | zero =>
    obtain ⟨B,b,mat⟩:=h
    have bs : MeasurableSet[borel (X×Baire)] {z|¬B z} := BP.neg b
    borelize X
    have bs' : MeasurableSet {z : X×Baire|¬B z} := by rwa [BorelSpace.measurable_eq (α:=X×Baire)]
    have an:=bs'.analyticSet.image_of_continuous continuous_fst
    rw [AnalyticSet] at an
    rcases an with empty|⟨f,cf,eq⟩
    · refine ⟨∅,isClosed_empty,fun x=>?_⟩
      have nx:¬A x := by
        intro ax;obtain ⟨u,bu⟩:=(mat x).mp ax
        exact Set.notMem_empty x (empty ▸ (show x∈Prod.fst '' {z : X×Baire|¬B z} from ⟨(x,u),bu,rfl⟩))
      simp [play,nx]
    · let C : Set (X×Moves 1):={z|f (z.2 0)=z.1}
      refine ⟨C,isClosed_eq (cf.comp ((continuous_apply _).comp continuous_snd)) continuous_fst,fun x=>?_⟩
      have img : x∈Prod.fst '' {z : X×Baire|¬B z} ↔ A x := by
        rw [mat];constructor
        · rintro ⟨⟨a,w⟩,bw,rfl⟩;exact ⟨w,bw⟩
        · rintro ⟨w,bw⟩;exact ⟨(x,w),bw,rfl⟩
      rw [←img,←eq]
      simp [play,C,Set.mem_range]
  | succ k ih =>
    obtain ⟨B,b,mat⟩:=h
    obtain ⟨D,closed,game⟩:=ih b
    let peel (z : X×Moves (k+2)) : (X×Baire)×Moves (k+1):=((z.1,z.2 0),fun i=>z.2 i.succ)
    have cp : Continuous peel := (continuous_fst.prodMk ((continuous_apply _).comp continuous_snd)).prodMk
      (continuous_pi (fun i=>(continuous_apply _).comp continuous_snd))
    refine ⟨peel ⁻¹' D,closed.preimage cp,fun x=>?_⟩
    rw [mat];change (∃y,¬B (x,y)) ↔ ∃y,¬play (k+1) _
    apply exists_congr;intro y
    apply not_congr;rw [game];apply play_congr
    intro v
    simp [peel]

/-- A closed subset of the joint product is exactly characterized by its finite
coordinate restrictions. This holds even though the Baire coordinates are not compact. -/
def permits {k : ℕ} (C : Set (Cantor×Moves k)) (n : ℕ) (bits : Fin n→Bool) (moves : Fin k→Fin n→ℕ) :=
  ∃z∈C,(∀i : Fin n,z.1 i=bits i) ∧ ∀j (i : Fin n),z.2 j i=moves j i

theorem closed_prefix_test {k : ℕ} {C : Set (Cantor×Moves k)} (closed : IsClosed C) (x : Cantor) (v : Moves k) :
    (x,v)∈C ↔ ∀n,permits C n (fun i=>x i) (fun j i=>v j i) := by
  constructor
  · intro h n;exact ⟨(x,v),h,fun _=>rfl,fun _ _=>rfl⟩
  · intro h
    choose z cz first rest using h
    have t1 : Tendsto (fun n=>(z n).1) atTop (𝓝 x) := tendsto_pi_nhds.mpr (fun i=>
      tendsto_const_nhds.congr' (by filter_upwards [eventually_gt_atTop i] with n hn;exact (first n ⟨i,hn⟩).symm))
    have t2 : Tendsto (fun n=>(z n).2) atTop (𝓝 v) := tendsto_pi_nhds.mpr (fun j=>tendsto_pi_nhds.mpr (fun i=>
      tendsto_const_nhds.congr' (by filter_upwards [eventually_gt_atTop i] with n hn;exact (rest n j ⟨i,hn⟩).symm)))
    exact closed.mem_of_tendsto (t1.prodMk_nhds t2) (Eventually.of_forall cz)

end ProfiniteGraph
