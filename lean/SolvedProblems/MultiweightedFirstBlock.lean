module

public import SolvedProblems.MultiweightedFibers

@[expose] public section
namespace Multiweighted
open Finset
noncomputable section

theorem Part.first_zero {n k r} (p : Part (n+1) (k+1) r) : p.block 0=0 := by
  by_contra h
  obtain ⟨y,hy,_⟩ := p.ordered 0 0 (Fin.pos_iff_ne_zero.mpr h)
  exact (Fin.not_lt_zero y) hy

def prepend {n k r} (s : Finset (Fin (n+1))) (h0 : 0∈s) (w : Weights r (s.card-1))
    (p : Part sᶜ.card k r) : Part (n+1) (k+1) r where
  block := fill s p.block
  wt := Fin.cons w.1 p.wt
  onto b := by
    cases b using Fin.cases with
    | zero => exact ⟨0,(fill_zero s p.block _).mpr h0⟩
    | succ b =>
      obtain ⟨i,hi⟩ := p.onto b
      exact ⟨entry s i,by simp [hi]⟩
  ordered a x h := by
    have hx : x∉s := fun mem => (Fin.not_lt_zero a) (((fill_zero s p.block x).mpr mem) ▸ h)
    let i := number s x hx
    have xeq : entry s i=x := entry_number s x hx
    rw [←xeq,fill_entry] at h
    cases a using Fin.cases with
    | zero =>
      exact ⟨0,Fin.pos_iff_ne_zero.mpr (fun e => hx (e ▸ h0)),(fill_zero s p.block _).mpr h0⟩
    | succ a =>
      obtain ⟨j,hj,eq⟩ := p.ordered a i (by simpa using h)
      exact ⟨entry s j,xeq ▸ entry_mono s hj,by simp [eq]⟩
  total b := by
    cases b using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero,zero_fiber,w.2]
      have := card_pos.mpr ⟨0,h0⟩; omega
    | succ b => simp only [Fin.cons_succ,other_fiber,p.total]

def firstBlock {n k r} (p : Part (n+1) (k+1) r) := univ.filter (p.block ·=0)

def after {n k r} (p : Part (n+1) (k+1) r) (s : Finset (Fin (n+1))) (hs : firstBlock p=s)
    (i : Fin sᶜ.card) : Fin k :=
  (p.block (entry s i)).pred (by
    intro z
    have mem : entry s i∈firstBlock p := mem_filter.mpr ⟨mem_univ _,z⟩
    exact entry_not_mem s i (hs ▸ mem))

theorem fill_after {n k r} (p : Part (n+1) (k+1) r) (s : Finset (Fin (n+1))) (hs : firstBlock p=s) :
    fill s (after p s hs)=p.block := by
  funext x
  by_cases hx : x∈s
  · have h := (mem_filter.mp (hs.symm ▸ hx : x∈firstBlock p)).2
    exact ((fill_zero s _ x).mpr hx).trans h.symm
  · have h : p.block (entry s (number s x hx))≠0 := by
      intro e
      apply hx
      rw [←hs]; exact mem_filter.mpr ⟨mem_univ _,by simpa using e⟩
    simp [fill,hx,after,Fin.succ_pred]

def eraseFirst {n k r} (p : Part (n+1) (k+1) r) (s : Finset (Fin (n+1))) (hs : firstBlock p=s) :
    Part sᶜ.card k r where
  block := after p s hs
  wt b := p.wt b.succ
  onto b := by
    obtain ⟨x,hx⟩ := p.onto b.succ
    have hx0 : x∉s := by
      intro h
      have e := (mem_filter.mp (hs.symm ▸ h : x∈firstBlock p)).2
      exact b.succ_ne_zero (hx.symm.trans e)
    refine ⟨number s x hx0,Fin.succ_injective _ ?_⟩
    simpa [after] using hx
  ordered a x h := by
    have e := congrFun (fill_after p s hs) (entry s x)
    rw [fill_entry] at e
    obtain ⟨z,hz,hp⟩ := p.ordered a.succ (entry s x) (e ▸ (Fin.succ_lt_succ_iff.mpr h))
    have zz : z∉s := by
      intro h
      have eq := (mem_filter.mp (hs.symm ▸ h : z∈firstBlock p)).2
      exact a.succ_ne_zero (hp.symm.trans eq)
    refine ⟨number s z zz,(entry_mono s).lt_iff_lt.mp (by simpa using hz),?_⟩
    apply Fin.succ_injective _
    simpa [after] using hp
  total b := by rw [←other_fiber,fill_after]; exact p.total b.succ

def parts_over {n k r} (s : Finset (Fin (n+1))) (h0 : 0∈s) :
    {p : Part (n+1) (k+1) r // firstBlock p=s} ≃ Weights r (s.card-1) × Part sᶜ.card k r where
  toFun v := (⟨v.1.wt 0,by have e := v.1.total 0; change _+1=(firstBlock v.1).card at e; rw [v.2] at e; omega⟩,
    eraseFirst v.1 s v.2)
  invFun w := ⟨prepend s h0 w.1 w.2,zero_fiber _ _⟩
  left_inv v := by
    apply Subtype.ext
    apply Part.ext
    · exact fill_after v.1 s v.2
    · funext b; cases b using Fin.cases <;> rfl
  right_inv := by
    rintro ⟨w,p⟩
    apply Prod.ext
    · rfl
    · apply Part.ext
      · funext i
        apply Fin.succ_injective _
        have eq := congrFun (fill_after (prepend s h0 w p) s (zero_fiber _ _)) (entry s i)
        rw [fill_entry] at eq
        exact eq.trans (fill_entry s p.block i)
      · rfl

end
end Multiweighted
