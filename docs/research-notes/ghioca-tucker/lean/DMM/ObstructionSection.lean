import DMM.ObstructionLine
import DMM.ObstructionHyperplane
import DMM.EllipticCounts

/-! Apply the generic pencil simultaneously to two horizontal lines
under projective maps of different degrees. -/
namespace DMM.CM
open Set MvPolynomial
noncomputable section

def axisVector (Q : EP ℂ) (x : ℂ) := pairSeg (x,1) (xPair Q)
def poleVector (Q : EP ℂ) := pairSeg (1,0) (xPair Q)

lemma axis_relation (Q : EP ℂ) (x : ℂ) :
    (fun i => x * poleVector Q i + axisVector Q 0 i) = axisVector Q x := by
  funext i
  fin_cases i <;> simp [poleVector,axisVector,pairSeg,vector,seg] <;> ring

variable {g : P3 ℂ → P3 ℂ} {G : ProjectiveLift g} {m : ℕ}

theorem horizontal_family (hg : PresentedByForms G m) (Q : EP ℂ) :
    Nonempty (LineFamily m (fun x => G.map (axisVector Q x)) (G.map (poleVector Q))) := by
  obtain ⟨w,hw,ev⟩ := hg
  let h (c : Fin 4 → ℂ) := ∑ i, C (c i) * w i
  have hom (c : Fin 4 → ℂ) : (h c).IsHomogeneous m :=
    IsHomogeneous.sum _ _ _ (fun i _ => (hw i).C_mul _)
  have val (c z : Fin 4 → ℂ) : aeval z (h c) = planeValue c (G.map z) := by
    simp only [h,map_sum,map_mul,aeval_C,ev,Algebra.algebraMap_self_apply,planeValue]
  refine ⟨fun c => linePoly (poleVector Q) (axisVector Q 0) (h c),?_,G.free _ (seg_ne 0 Q),
    ?_,fun c => (line_lead _ _ _ (hom c)).1,?_⟩
  · intro x
    apply G.free
    obtain ⟨P,hp⟩ := xPair_lifts x
    exact show pairSeg (x,1) (xPair Q) ≠ 0 by rw [← hp]; exact seg_ne P Q
  · intro c x
    rw [line_eval,axis_relation,val]
  · intro c
    exact (line_lead _ _ _ (hom c)).2.trans (val _ _)

def planeSection (G : ProjectiveLift g) (Q : EP ℂ) (c : Fin 4 → ℂ) : Set (EP ℂ) :=
  {P | planeValue c (G.map (pairSeg (xPair P) (xPair Q))) = 0}

lemma section_finite_chart (G : ProjectiveLift g) (Q : EP ℂ) (c : Fin 4 → ℂ)
    (live : planeValue c (G.map (poleVector Q)) ≠ 0) {S : Set ℂ}
    (criterion : ∀ x, x ∈ S ↔ planeValue c (G.map (axisVector Q x)) = 0) :
    planeSection G Q c = {P : EP ℂ | ∃ x ∈ S, xPair P = (x,1)} := by
  ext P
  constructor
  · intro h
    cases P with
    | zero => exact (live h).elim
    | some x y e => exact ⟨x,(criterion x).mpr h,rfl⟩
  · rintro ⟨x,hx,he⟩
    change planeValue c (G.map (pairSeg (xPair P) (xPair Q))) = 0
    rw [he]
    exact (criterion x).mp hx

theorem compare_sections {h : P3 ℂ → P3 ℂ} {H : ProjectiveLift h}
    {d : ℕ} (hg : PresentedByForms G m) (hh : PresentedByForms H d)
    (hd : 0 < d) (Q R : EP ℂ) :
    ∃ c, (planeSection G Q c).ncard ≤ 2*m ∧ (planeSection H R c).ncard = 2*d := by
  obtain ⟨A⟩ := horizontal_family hg Q
  obtain ⟨B⟩ := horizontal_family hh R
  obtain ⟨c,hc,hc',S,T,hs,ht,ls,lt,reg,es,et⟩ := cut_lines A B hd
  refine ⟨c,?_,?_⟩
  · rw [section_finite_chart _ _ _ hc es]
    exact (xPair_bound S hs).2.trans (Nat.mul_le_mul_left _ ls)
  · rw [section_finite_chart _ _ _ hc' et,xPair_count T ht reg,lt]

end
end DMM.CM
