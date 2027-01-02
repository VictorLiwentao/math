import DMM.ObstructionSlicesLineCurves
import DMM.ObstructionSlicesReverse

/-! From ordinary algebraic geometry of a closed correspondence of
dimension at most two to the incidence geometry. No assumptions on the
CM directions, density, or dominance of either projection are needed. -/
namespace DMM.CM
open Set Function
noncomputable section

variable [TopologicalSpace (EP ℂ)] {F : Set (Set Toroid)}
  {W : Set (Set (Toroid × Toroid))} {A : Toroid →+ Toroid}

/-- Algebraic closed subsets of the correspondence, with both projections
closed and continuous. The dimension bound is expressed by chains. -/
structure CorrespondenceGeometry (F : Set (Set Toroid)) (W : Set (Set (Toroid × Toroid)))
    (A : Toroid →+ Toroid) : Prop extends ClosedFamily W where
  closed : ∀ V ∈ W, IsClosed V
  push : ∀ V ∈ W, (torus A A) '' V ∈ W
  pull : ∀ U ∈ W, ∀ V ∈ W, U ∩ (torus A A) ⁻¹' V ∈ W
  shift : ∀ V ∈ W, ∀ p : Toroid × Toroid, V ∩ (fun z => z+p) ⁻¹' V ∈ W
  fst : ∀ V ∈ W, Prod.fst '' V ∈ F
  snd : ∀ V ∈ W, Prod.snd '' V ∈ F
  fstCut : ∀ V ∈ W, ∀ L ∈ F, V ∩ Prod.fst ⁻¹' L ∈ W
  sndCut : ∀ V ∈ W, ∀ L ∈ F, V ∩ Prod.snd ⁻¹' L ∈ W
  drop : ∀ V ∈ W, Indivisible W V → ∀ U ∈ W, Indivisible W U → U ⊂ V →
    ∀ S ∈ W, S ⊂ U → S.Finite

omit [TopologicalSpace (EP ℂ)] in
lemma dominates_iff {V : Set (Toroid × Toroid)} :
    Dominates V ↔ Prod.fst '' V = univ := by
  constructor
  · intro dom
    apply eq_univ_of_univ_subset
    intro x _
    obtain ⟨y,h⟩ := dom x
    exact ⟨(x,y),h,rfl⟩
  · intro h x
    obtain ⟨⟨u,v⟩,hm,e⟩ := show x ∈ Prod.fst '' V by rw [h]; exact mem_univ _
    change u = x at e
    exact ⟨v,e ▸ hm⟩

namespace CorrespondenceGeometry
variable (C : CorrespondenceGeometry F W A) (D : TorusGeometry F)
include C D

lemma dominant_piece {U : Set (Toroid × Toroid)} (hu : U ∈ W) (dom : Dominates U) :
    ∃ R ⊆ U, R ∈ W ∧ Indivisible W R ∧ Dominates R := by
  obtain ⟨L,fin,sub,irr,eu⟩ := finite_decomposition C.toClosedFamily hu
  let P (V : Set (Toroid × Toroid)) := Prod.fst '' V
  have pf : P '' L ⊆ F := by rintro _ ⟨V,hv,rfl⟩; exact C.fst _ (sub hv)
  have all : univ ⊆ ⋃₀ (P '' L) := by
    intro x _
    obtain ⟨y,h⟩ := dom x
    rw [← eu] at h
    obtain ⟨R,hr,hx⟩ := mem_sUnion.mp h
    exact mem_sUnion.mpr ⟨_,mem_image_of_mem P hr,⟨(x,y),hx,rfl⟩⟩
  obtain ⟨_,⟨R,hr,rfl⟩,cover⟩ :=
    into_component D.toClosedFamily (fin.image P) pf D.whole univ_nonempty all
  refine ⟨R,?_,sub hr,irr _ hr,dominates_iff.mpr (eq_univ_of_univ_subset cover)⟩
  rw [← eu]
  exact subset_sUnion_of_mem hr

lemma proper_nondominant {U V : Set (Toroid × Toroid)} (hu : U ∈ W) (hv : V ∈ W)
    (irr : Indivisible W V) (sub : U ⊂ V) : ¬ Dominates U := by
  intro dom
  obtain ⟨R,rU,hr,ir,dr⟩ := C.dominant_piece D hu dom
  have rV : R ⊂ V := ⟨rU.trans sub.1,fun h => sub.2 (h.trans rU)⟩
  have ne : ¬ R ⊆ R ∩ Prod.fst ⁻¹' cmDiagonal := by
    intro h
    apply cmDiagonal_proper
    apply eq_univ_of_univ_subset
    intro x _
    obtain ⟨y,hy⟩ := dr x
    exact (h hy).2
  have fin := C.drop _ hv irr R hr ir rV _ (C.fstCut R hr _ D.diagonal_closed)
    ⟨inter_subset_left,ne⟩
  apply diag_infinite 0
  rw [← cmDiagonal_eq]
  apply (fin.image Prod.fst).subset
  intro x hx
  obtain ⟨y,hy⟩ := dr x
  exact ⟨(x,y),⟨hy,hx⟩,rfl⟩

lemma line_capture {V : Set (Toroid × Toroid)} (hv : V ∈ W) {L : Set Toroid}
    (hl : L ∈ D.list.carrier) (inf : (pairedPart V L).Infinite) : PairedLine V L := by
  let R := Prod.fst '' (V ∩ Prod.snd ⁻¹' L)
  have incl : pairedPart V L ⊆ L ∩ R := by
    rintro x ⟨hx,y,hy,h⟩
    exact ⟨hx,⟨(x,y),⟨h,hy⟩,rfl⟩⟩
  have step := D.contained hl.1 hl.2.1 hl.2.2.1
    (C.fst _ (C.sndCut V hv L hl.1)) (inf.mono incl)
  intro x hx
  obtain ⟨⟨u,v⟩,⟨h,hm⟩,e⟩ := step hx
  change u = x at e
  subst u
  exact ⟨v,hm,h⟩

omit C in
theorem incidence [CompactSpace (EP ℂ)] [IsTopologicalAddGroup (EP ℂ)]
    {t : ℂ} (ht : BaseFree t) (E : EllipticInput) {n : ℕ} (hn : 0 < n)
    {g : P3 ℂ → P3 ℂ} {G : ProjectiveLift g} {l a b : ℕ}
    (hl : 0 < l) (hG : PresentedByForms G l)
    (C : CorrespondenceGeometry F W (iterHom dynamics n))
    (sub : ∀ V ∈ W, V ⊆ CM.incidence g a b) :
    IncidenceGeometry W (iterHom dynamics n) (cmLines n) := by
  obtain ⟨_,fib⟩ := incidence_fiber_bound hl hG b a
  refine { C.toClosedFamily with
    closed := C.closed
    push := C.push
    pull := C.pull
    shift := C.shift
    lines := fun i => diag_infinite ((n-1)+n*i)
    line_test := fun _ hv i => C.line_capture D hv (D.lines_curve ht E n i)
    few := fun _ hv bad => D.few_lines ht E hn (C.fst _ hv) (mt dominates_iff.mpr bad)
    thin := fun _ hv bad => D.thin (C.fst _ hv) (mt dominates_iff.mpr bad)
    dim := fun _ hu _ hv => C.proper_nondominant D hu hv
    swap := ?_ }
  intro V hv dom
  apply D.reverse_dominance dom (C.snd _ hv) (fun U hu => C.snd _ (C.fstCut _ hv _ hu))
  intro y
  apply (fib y).1.subset
  intro x hx
  change g^[b] (eta y) = g^[a] (eta x)
  exact Eq.symm (show g^[a] (eta x) = g^[b] (eta y) from @sub V hv (x,y) hx)
end CorrespondenceGeometry
end
end DMM.CM
