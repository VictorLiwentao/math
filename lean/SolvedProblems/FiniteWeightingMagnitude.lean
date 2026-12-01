module

public import SolvedProblems.FiniteMagnitudeCollapse

@[expose] public section
noncomputable section
namespace CutMagnitude
open Finset MeasureTheory Real Set
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

def pairing {ι κ : Type*} [Fintype ι] [Fintype κ] {X : Type*} [PseudoMetricSpace X]
    (t : ℝ) (p : ι→X) (q : κ→X) (a : ι→ℝ) (b : κ→ℝ) :=
  ∑ i,a i*∑j, Real.exp (-(t*dist (p i) (q j)))*b j

theorem pairing_self {ι X : Type*} [Fintype ι] [PseudoMetricSpace X] (t : ℝ) (p : ι→X) (a : ι→ℝ) :
    pairing t p p a a=energy t p a := by
  unfold pairing energy kernelEnergy;apply sum_congr rfl;intro i _
  rw [mul_sum];apply sum_congr rfl;intros;ring

theorem pairing_symm {ι κ X : Type*} [Fintype ι] [Fintype κ] [PseudoMetricSpace X]
    (t : ℝ) (p : ι→X) (q : κ→X) (a : ι→ℝ) (b : κ→ℝ) :
    pairing t p q a b=pairing t q p b a := by
  unfold pairing;simp_rw [mul_sum];rw [sum_comm];apply sum_congr rfl;intro j _
  apply sum_congr rfl;intro i _;rw [dist_comm];ring

private theorem scaleSum {I : Type*} [Fintype I] (c : ℝ) (f g : I→ℝ) :
    (∑i,f i*(c*g i))=c*(∑i,f i*g i) := by rw [mul_sum];apply sum_congr rfl;intros;ring

private theorem scaleSumLeft {I : Type*} [Fintype I] (c : ℝ) (f g : I→ℝ) :
    (∑i,(c*f i)*g i)=c*(∑i,f i*g i) := by rw [mul_sum];apply sum_congr rfl;intros;ring

theorem combination {ι κ X : Type*} [Fintype ι] [Fintype κ] [PseudoMetricSpace X] (t : ℝ)
    (p : ι→X) (q : κ→X) (a : ι→ℝ) (b : κ→ℝ) (c : ℝ) :
    energy t (Sum.elim p q) (Sum.elim a (fun j=>c*b j)) =
      energy t p a + 2*c*pairing t p q a b + c^2*energy t q b := by
  simp only [←pairing_self,pairing,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  simp_rw [show ∀x y:ℝ,x*(c*y)=c*(x*y) from fun x y=>by ring,←mul_sum,mul_add,sum_add_distrib]
  simp only [scaleSumLeft c,scaleSum c]
  have h:=pairing_symm t p q a b
  unfold pairing at h
  rw [←h];ring

theorem magnitude_of_weighting {ι : Type} [Fintype ι] (p : ι→Lp ℝ 1 μ) (inBox : ∀i,p i∈box μ)
    {t : ℝ} (ht : 0<t) (w : ι→ℝ) (unit : ∀i,∑j,exp (-(t*dist (p i) (p j)))*w j=1)
    (pos : 0<∑i,w i) : magnitude t (range p)=∑i,w i := by
  classical
  let W:=∑i,w i
  have own : energy t p w=W := by rw [←pairing_self];simp [pairing,unit,W]
  have inc : range p⊆box μ:=by rintro x ⟨i,rfl⟩;exact inBox i
  apply le_antisymm
  · apply csSup_le (ratios_nonempty ..)
    rintro r (rfl|⟨κ,fin,q,a,hq,E,rfl⟩)
    · exact pos.le
    let M:=∑i,a i
    let c:= -(M/W)
    have row (i) : ∑j,exp (-(t*dist (q i) (p j)))*w j=1:=by obtain ⟨k,hk⟩:=hq i;rw [←hk];exact unit k
    have cross : pairing t q p a w=M:=by simp [pairing,row,M]
    have all (i : κ⊕ι) : Sum.elim q p i∈box μ:=by cases i with
      | inl k=>exact inc (hq k)
      | inr k=>exact inBox k
    have nn:= (box_energy μ (Sum.elim q p) all ht (Sum.elim a (fun i=>c*w i))).1
    have z : 0≤energy t (Sum.elim q p) (Sum.elim a (fun i=>c*w i)) := (mul_nonneg (exp_pos _).le (sq_nonneg _)).trans nn
    rw [combination,cross,own] at z
    have pW : 0<W:=pos
    have bound : 0≤(energy t q a+2*c*M+c^2*W)*W:=mul_nonneg z pW.le
    dsimp [c] at bound
    field_simp [pW.ne'] at bound
    apply (div_le_iff₀ E).mpr;change M^2≤W*energy t q a
    by_contra! no
    nlinarith [mul_pos (sub_pos.mpr no) pW]
  · apply ratio_le_magnitude inc ht
    refine Or.inr ⟨ι,inferInstance,p,w,fun i=>⟨i,rfl⟩,own.symm ▸ pos,?_⟩
    rw [own];change W=W^2/W;have nz : W≠0:=pos.ne';field_simp

end CutMagnitude
