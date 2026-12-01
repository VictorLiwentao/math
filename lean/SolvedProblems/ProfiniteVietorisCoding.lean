module

public import SolvedProblems.ProfiniteUniversalProduct

@[expose] public section
noncomputable section
namespace ProfiniteGraph.Concrete
open Set TopologicalSpace Filter
open scoped Topology
variable {X : Type*} [TopologicalSpace X]

theorem read_continuous {A : X→Table} (ca : Continuous A) {z : X→Ambient} (cz : Continuous z) (n : ℕ) :
    Continuous (fun x=>readValue (z x) n (A x)) := by
  apply continuous_iff_continuousAt.mpr;intro x
  let i:=coordinates.symm (n,A x)
  have cp : Continuous (fun y=>Table.val (z y i)) := (continuous_of_discreteTopology : Continuous (@Table.val (universalTable i))).comp ((continuous_apply i).comp cz)
  apply cp.continuousAt.congr_of_eventuallyEq
  have ev:=ca.continuousAt (x:=x) |>.eventually ((isOpen_discrete ({A x} : Set Table)).mem_nhds (mem_singleton _))
  filter_upwards [ev] with y h
  rw [readValue,mem_singleton_iff.mp h]

theorem generate_cont (n : ℕ) : Continuous (fun x : Tower×Ambient=>generate x.1 x.2 n) := by
  induction n with
  | zero => exact read_continuous ((Tower.cont_table 0).comp continuous_fst) continuous_snd 0
  | succ n ih =>
    let step (z : Tower.Link×ℕ×ℕ):=chooseLift z.1 z.2.1 z.2.2
    exact (continuous_of_discreteTopology : Continuous step).comp (((Tower.cont_link n).comp continuous_fst).prodMk
      (ih.prodMk (read_continuous ((Tower.cont_table _).comp continuous_fst) continuous_snd _)))

def presentation (T : Tower) (z : Ambient) : Ambient := embed T (generatePath T z)

theorem presentation_continuous : Continuous (Function.uncurry presentation) := by
  classical
  apply continuous_pi;intro i
  let n:=(coordinates i).1
  let step (q : Table×ℕ) : (universalTable i).Carrier :=
    if q.1=universalTable i then (universalTable i).get (Table.val (q.1.get q.2)) else 1
  exact (continuous_of_discreteTopology : Continuous step).comp (((Tower.cont_table n).comp continuous_fst).prodMk (generate_cont n))

theorem range_presentation (T : Tower) : range (presentation T)=(embed T).range := by
  ext g;constructor
  · rintro ⟨z,rfl⟩;exact ⟨_,rfl⟩
  · rintro ⟨z,rfl⟩;exact ⟨embed T z,congrArg (embed T) (generate_all T z)⟩

def presented (T : Tower) : Code universalTable := by
  have cont : Continuous (presentation T) := presentation_continuous.comp (continuous_const.prodMk (continuous_id (X:=Ambient)))
  have closed := (isCompact_range cont).isClosed
  refine ⟨⟨(embed T).range,?_⟩⟩
  change IsClosed ((embed T).range : Set Ambient)
  rw [←range_presentation];exact closed

theorem continuous_presented : Continuous presented := by
  apply continuous_induced_rng.mpr
  let K : Compacts Ambient:=⟨univ,isCompact_univ⟩
  have cs : Continuous (fun _ : Tower=>K) := continuous_const
  convert cs.compacts_map' presentation_continuous using 1
  funext T;apply SetLike.ext';change ((embed T).range : Set Ambient)=presentation T '' univ
  rw [image_univ,range_presentation]

def presented_equiv (T : Tower) : T.limit ≃* (presented T).group :=
  MulEquiv.ofBijective (embed T).rangeRestrict ⟨fun _ _ h=>embed_inj T (congrArg Subtype.val h),MonoidHom.rangeRestrict_surjective _⟩

theorem presented_truth (T : Tower) (φ : GFormula 0) : (presented T).satisfies φ ↔ T.satisfies φ := by
  let e:=presented_equiv T
  have h : (Fin.elim0 : Fin 0→(presented T).group)=e ∘ (Fin.elim0 : Fin 0→T.limit) := funext fun i=>i.elim0
  change φ.eval Fin.elim0 ↔ _;rw [h];exact φ.eval_equiv e _

end ProfiniteGraph.Concrete
