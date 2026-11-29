module

public import SolvedProblems.OppositeTwinIdentification

@[expose] public section
namespace TwinReLU
noncomputable section
open Filter Topology Finset

/-- Choose a different positive hidden scale on each negative unit. -/
def rescale {n m d b} (a : V n) (p : Params n m d b) : Params n m d b :=
  { p with negA := fun j k => a j*p.negA j k, negV := fun j o => p.negV j o/a j }

theorem continuous_rescale {n m d b} (a : V n) : Continuous (@rescale n m d b a) := by
  apply continuous_induced_rng.mpr
  unfold Params.data rescale; fun_prop

theorem rescale_eval {n m d b} (a : V n) (ha : ∀j, 0<a j) (p : Params n m d b) (x : V d) :
    realization (rescale a p) x=realization p x := by
  funext o
  unfold realization
  congr 2
  apply sum_congr rfl; intro j _
  have scaled : affine ((rescale a p).negA j) x=a j*affine (p.negA j) x := by
    simp [affine,rescale,mul_add,mul_sum,mul_assoc]
  rw [scaled]
  change p.posV j o * max (affine (p.posA j) x) 0 + (p.negV j o / a j) * max (a j * affine (p.negA j) x) 0 = _
  rw [← show a j*max (affine (p.negA j) x) 0=max (a j*affine (p.negA j) x) 0 by
    rw [mul_max_of_nonneg _ _ (ha j).le,mul_zero]]
  field_simp [(ha j).ne']
  <;> ring

theorem rescale_reflect {n m d b} (a : V n) (ha : ∀j,0<a j) (p q : Params n m d b) :
    equivalent (rescale a p) (rescale a q) → equivalent p q := by
  rintro ⟨bias,pos,neg,sing⟩
  refine ⟨bias,pos,?_,sing⟩; intro j
  obtain ⟨s,hs,hA,hV⟩ := neg j
  refine ⟨s,hs,?_,?_⟩
  · intro k
    apply (mul_right_inj' (ha j).ne').mp
    have e := hA k
    change a j*q.negA j k=s*(a j*p.negA j k) at e
    linear_combination e
  · intro o
    have e := hV o
    change p.negV j o/a j=s*(q.negV j o/a j) at e
    field_simp [(ha j).ne'] at e; exact e

theorem rescale_pull {n m d b} (a : V n) (ha : ∀j,0<a j) (p : Params n m d b)
    (h : LocallyIdentifiable (rescale a p)) : LocallyIdentifiable p := by
  obtain ⟨F,valid,near⟩ := h
  refine ⟨F,valid,?_⟩
  have ce := (continuous_rescale (m:=m) (d:=d) (b:=b) a).continuousAt (x:=p)
  filter_upwards [ce.tendsto.eventually near] with q hq
  intro eq
  apply rescale_reflect a ha p q
  apply hq; intro x hx; simpa only [rescale_eval a ha] using eq x hx

theorem rescale_iff {n m d b} (a : V n) (ha : ∀j,0<a j) (p : Params n m d b) :
    LocallyIdentifiable p ↔ LocallyIdentifiable (rescale a p) := by
  refine ⟨?_,rescale_pull a ha p⟩
  intro h; apply rescale_pull (fun j => (a j)⁻¹) (fun j => inv_pos.mpr (ha j))
  have e : rescale (fun j => (a j)⁻¹) (rescale a p)=p := by
    cases p; simp [rescale,inv_mul_cancel_left₀ (ha _).ne',div_div_eq_mul_div,mul_assoc,(ha _).ne']
  rwa [e]

/-- The general opposite forms may have any negative proportionality factor.
No assumption on a nearby network's hyperplanes is imposed. -/
theorem opposite_relu_pairs {n m d b} (p : Params n m d b)
    (opposite : ∀j,∃c : ℝ, 0<c ∧ ∀k, p.negA j k= -c*p.posA j k)
    (normal : ∀g,∃k, posRow p g (some k)≠0)
    (planes : Function.Injective (fun g => hyperplane (posRow p g)))
    (positiveOut : ∀j,∃i,p.posV j i≠0)
    (negativeOut : ∀j,∃i,p.negV j i≠0)
    (singleOut : ∀j,∃i,p.singV j i≠0) :
    LocallyIdentifiable p ↔
      LinearIndependent ℝ (fun j k => p.posA j (some k)) ∧
      ∀j, LinearIndependent ℝ ![p.posV j,p.negV j] := by
  choose c hc hscale using opposite
  let a : V n := fun j => (c j)⁻¹
  have pos : ∀j,0<a j := fun j => inv_pos.mpr (hc j)
  let q := rescale a p
  have neg (j) : q.negA j = -q.posA j := by
    ext k
    simp [q,rescale,a,hscale,mul_assoc,inv_mul_cancel_left₀ (hc j).ne']
  have nn (j) : ∃i,q.negV j i≠0 := by
    obtain ⟨i,hi⟩ := negativeOut j; exact ⟨i, div_ne_zero hi (pos j).ne'⟩
  rw [rescale_iff a pos p,opposite_pair_criterion q neg normal planes positiveOut nn singleOut]
  apply and_congr Iff.rfl
  apply forall_congr'; intro j
  rw [← outputs_iff (q.posV j) (q.negV j) (positiveOut j),← outputs_iff (p.posV j) (p.negV j) (positiveOut j)]
  change (∃i l, p.posV j i*(p.negV j l/a j)-p.posV j l*(p.negV j i/a j)≠0) ↔ _
  unfold Independent
  simp_rw [← mul_div_assoc,← sub_div]
  simp [(pos j).ne']

end
end TwinReLU
