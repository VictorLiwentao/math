module

public import SolvedProblems.TypeDRows
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Polynomial.Order
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
namespace TypeDEulerian
open Polynomial Finset
noncomputable section

/-- Roots in descending order, as a complete factorization over the reals. -/
structure SimpleRoots (p : Poly) (n : ℕ) where
  root : Fin n→ℝ
  decreasing : StrictAnti root
  negative : ∀ i,root i<0
  positive_lead : 0<p.leadingCoeff
  factors : C p.leadingCoeff * (∏ i : Fin n,(X-C (root i))) = p

theorem simple_of_roots {p : Poly} {n : ℕ} (d : p.natDegree=n) (lead : 0<p.leadingCoeff)
    (r : Fin n→ℝ) (hr : StrictAnti r) (neg : ∀ i,r i<0) (zeros : ∀ i,p.eval (r i)=0) :
    ∃ s : SimpleRoots p n, s.root=r := by
  classical
  let s := univ.map ⟨r,hr.injective⟩
  have size : s.card=n := by simp [s]
  have rts : p.roots=s.val := by
    apply roots_eq_of_natDegree_le_card_of_ne_zero
    · intro z hz
      obtain ⟨i,_,rfl⟩ := mem_map.mp hz
      exact zeros i
    · omega
    · intro e; simp [e] at lead
  have prod := p.C_leadingCoeff_mul_prod_multiset_X_sub_C (by rw [rts,← Finset.card_def,size,d])
  refine ⟨⟨r,hr,neg,lead,?_⟩,rfl⟩
  simpa [rts,s,Finset.prod,Multiset.map_map,Function.comp_def] using prod

theorem SimpleRoots.zero {p n} (r : SimpleRoots p n) (i : Fin n) : p.eval (r.root i)=0 := by
  have h := congrArg (fun g : Poly => g.eval (r.root i)) r.factors
  change _=p.eval (r.root i) at h
  rw [←h,eval_mul,eval_prod]
  simp [Finset.prod_eq_zero (Finset.mem_univ i)]

theorem SimpleRoots.deriv_sign {p n} (r : SimpleRoots p n) (i : Fin n) :
    0<(-1:ℝ)^i.val*p.derivative.eval (r.root i) := by
  classical
  let f := fun j : Fin n => r.root i-r.root j
  have w : p.derivative.eval (r.root i)=p.leadingCoeff*∏ j∈univ.erase i,f j := by
    have h := congrArg (fun g : Poly => g.derivative.eval (r.root i)) r.factors
    rw [← Finset.mul_prod_erase univ (fun j => X-C (r.root j)) (mem_univ i)] at h
    simpa [derivative_mul,eval_prod,f] using h.symm
  have e : univ.erase i=Iio i ∪ Ioi i := by
    ext j; simp only [mem_erase,mem_univ,and_true,mem_union,mem_Iio,mem_Ioi]
    exact ne_iff_lt_or_gt
  have dis : Disjoint (Iio i) (Ioi i) := by
    exact Finset.disjoint_left.mpr (fun _ lh rh => (mem_Iio.mp lh).asymm (mem_Ioi.mp rh))
  have flip : (-1:ℝ)^i.val * (∏ j∈Iio i,f j)=∏ j∈Iio i, -f j := by
    rw [Finset.prod_neg]; simp
  rw [w,e,Finset.prod_union dis]
  have alg : (-1:ℝ)^i.val*(p.leadingCoeff*((∏ j∈Iio i,f j)*(∏ j∈Ioi i,f j))) =
      p.leadingCoeff*(((-1:ℝ)^i.val*(∏ j∈Iio i,f j))*(∏ j∈Ioi i,f j)) := by ring
  rw [alg,flip]
  exact mul_pos r.positive_lead (mul_pos (Finset.prod_pos (fun j hj => neg_pos.mpr (sub_neg.mpr (r.decreasing (mem_Iio.mp hj)))))
    (Finset.prod_pos (fun j hj => sub_pos.mpr (r.decreasing (mem_Ioi.mp hj)))))

/-- One zero in each of a decreasing sequence of disjoint sign-changing intervals. -/
theorem interval_roots {p : Poly} {n} (u : Fin (n+1)→ℝ) (hu : StrictAnti u)
    (signs : ∀ i, 0<(-1:ℝ)^i.val*p.eval (u i)) :
    ∃ r : Fin n→ℝ, StrictAnti r ∧ (∀ i,u i.succ<r i ∧ r i<u i.castSucc) ∧ ∀ i,p.eval (r i)=0 := by
  have ex (i : Fin n) : ∃ z, (u i.succ<z ∧ z<u i.castSucc) ∧ p.eval z=0 := by
    have ab := hu i.castSucc_lt_succ
    have h := mul_pos (signs i.castSucc) (signs i.succ)
    have one : (-1:ℝ)^i.val * (-1:ℝ)^i.val = 1 := by rw [←mul_pow]; simp
    have neg : p.eval (u i.castSucc)*p.eval (u i.succ)<0 := by
      simp only [Fin.val_castSucc,Fin.val_succ,pow_succ] at h
      nlinarith only [show ((-1:ℝ)^i.val*p.eval (u i.castSucc))*((-1:ℝ)^i.val*(-1)*p.eval (u i.succ)) =
        -(p.eval (u i.castSucc)*p.eval (u i.succ)) by linear_combination -p.eval (u i.castSucc)*p.eval (u i.succ)*one,h]
    rcases mul_neg_iff.mp neg with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact intermediate_value_Ioo ab.le p.continuous.continuousOn ⟨hb,ha⟩
    · exact intermediate_value_Ioo' ab.le p.continuous.continuousOn ⟨ha,hb⟩
  choose r hr hz using ex
  refine ⟨r,?_,hr,hz⟩
  intro i j hij
  have h : i.succ≤j.castSucc := by simpa [Fin.le_def] using hij
  exact (hr j).2.trans_le ((hu.antitone h).trans (hr i).1.le)

end
end TypeDEulerian
