module

public import SolvedProblems.MultiweightedOrder
public import Mathlib.Data.Finset.Max

@[expose] public section
namespace Multiweighted
open Finset
noncomputable section

theorem factor_ordered {n j k r} (p : Part n j r) (q : Part n k r) (g : Fin j→Fin k)
    (fac : g ∘ p.block=q.block) (a : Fin k) (b : Fin j) (lt : a<g b) :
    ∃ i<b, g i=a := by
  let s := univ.filter (p.block ·=b)
  obtain ⟨y,hy⟩ := p.onto b
  have ex : s.Nonempty := ⟨y,by simp [s,hy]⟩
  let x := s.min' ex
  have eq : p.block x=b := (mem_filter.mp (s.min'_mem ex)).2
  have gq (v) : g (p.block v)=q.block v := congrFun fac v
  obtain ⟨z,hz,az⟩ := q.ordered a x (by rw [←gq,eq]; exact lt)
  refine ⟨p.block z,?_,(gq _).trans az⟩
  by_contra! le
  have ne : p.block z≠b := fun h => lt.ne (az.symm.trans ((gq z).symm.trans (congrArg g h)))
  obtain ⟨v,hv,ev⟩ := p.ordered b z (lt_of_le_of_ne le ne.symm)
  exact ((hv.trans hz).not_ge (s.min'_le v (by simp [s,ev])))

theorem refinement_iff {n j k r} (p : Part n j r) (q : Part n k r) :
    p.asWeighted≤q.asWeighted ↔ ∃ g : Fin j→Fin k, g ∘ p.block=q.block ∧
      ∀ b t,fiberSum g b (fun i => p.wt i t)≤q.wt b t := by
  constructor
  · rintro ⟨s,eq⟩
    change Part j k r at s
    change p.compose s=q at eq
    exact ⟨s.block,congrArg Part.block eq,fun b t => by rw [←eq]; exact Nat.le_add_left _ _⟩
  · rintro ⟨g,fac,dom⟩
    let v := fun b t => q.wt b t-fiberSum g b (fun i => p.wt i t)
    have weight (b t) : v b t+fiberSum g b (fun i => p.wt i t)=q.wt b t := Nat.sub_add_cancel (dom b t)
    let s : Part j k r :=
      { block := g
        onto := fun b => by obtain ⟨i,hi⟩ := q.onto b; exact ⟨p.block i,(congrFun fac i).trans hi⟩
        ordered := factor_ordered p q g fac
        wt := v
        total := fun b => by
          have eq := fiber_comp p.block g b (fun _ => (1:ℕ))
          rw [fac,q.fiber_size] at eq
          simp only [p.fiber_size] at eq
          have a : (∑ t,v b t)+(∑ i with g i=b, ∑ t,p.wt i t)=∑ t,q.wt b t := by
            rw [sum_comm,←sum_add_distrib]; exact sum_congr rfl (fun t _ => weight b t)
          unfold fiberSum at eq
          rw [sum_add_distrib,show (∑ i with g i=b,(1:ℕ))=(univ.filter (g ·=b)).card by simp] at eq
          omega }
    exact ⟨s,Part.ext _ _ fac (by funext b t; exact weight b t)⟩

end
end Multiweighted
