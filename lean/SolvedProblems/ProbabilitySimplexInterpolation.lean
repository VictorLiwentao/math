module

public import SolvedProblems.ProbabilitySimplexNullWeights
public import SolvedProblems.BanachEllipsoidMagnitude

@[expose] public section
noncomputable section
namespace ProbabilitySimplexMagnitude
open Set Real Filter Finset ProbabilityWidthKernel
open scoped Topology Classical

def originalSites (n : ℕ) : Fin (n+1)→Space := Fin.cases (basis 0) (fun j=>vertex j)
abbrev deletedSites (n : ℕ) (i : Fin (n+1)) := record 0 (originalSites n i)

theorem originalSites_mem (n : ℕ) (i : Fin (n+1)) : originalSites n i∈K :=
  Fin.cases base_K (fun j=>vertex_K j) i

theorem translated_coord (n : ℕ) (i : Fin (n+1)) (k : ℕ) :
    deletedSites n i (k+1)=BanachMagnitude.sites n i k := by
  rw [record_ne (Nat.succ_ne_zero k)]
  cases i using Fin.cases with
  | zero => simp [originalSites,basis,BanachMagnitude.sites,lp.single_apply_ne _ _ _ (Nat.succ_ne_zero k)]
  | succ j =>
    change (1-weight j)*basis 0 (k+1)+weight j*basis (j.val+1) (k+1)=BanachMagnitude.leaf j k
    simp only [basis,lp.single_apply_ne _ _ _ (Nat.succ_ne_zero k),mul_zero,zero_add]
    by_cases h:k=j.val
    · subst k;simp [BanachMagnitude.leaf,weight,BanachMagnitude.step]
    · simp [BanachMagnitude.leaf,Pi.single,Function.update,h]

theorem deletedSite_distance (n : ℕ) (i j : Fin (n+1)) :
    dist (deletedSites n i) (deletedSites n j)=dist (BanachMagnitude.sites n i) (BanachMagnitude.sites n j) := by
  let f (k : ℕ):=|deletedSites n i k-deletedSites n j k|
  have main : HasSum f (dist (deletedSites n i) (deletedSites n j)) := by
    simpa only [f,dist_eq_norm,lp.coeFn_sub,Pi.sub_apply] using abs_sum (deletedSites n i-deletedSites n j)
  have tail : HasSum (fun k=>f (k+1)) (dist (BanachMagnitude.sites n i) (BanachMagnitude.sites n j)) := by
    simpa only [f,translated_coord,dist_eq_norm,lp.coeFn_sub,Pi.sub_apply] using abs_sum (BanachMagnitude.sites n i-BanachMagnitude.sites n j)
  apply main.unique
  simpa [f,deletedSites] using (hasSum_nat_add_iff (f:=f) 1).mp tail

theorem deleted_mass {t : ℝ} (ht : 0≤t) (n : ℕ) : BanachMagnitude.mass t n∈ratios (record 0 '' K) t := by
  let M:=BanachMagnitude.mass t n
  have pos : 0<M := BanachMagnitude.mass_pos ht n
  let a (i : Fin (n+1)):=BanachMagnitude.weights t n i/M
  have C : (∑i,a i)=1 := by unfold a;rw [←Finset.sum_div];exact div_self pos.ne'
  have E : energy (fun i j=>exp (-(t*dist (deletedSites n i) (deletedSites n j)))) a=1/M := by
    unfold energy
    have term (i j : Fin (n+1)) : a i*a j*exp (-(t*dist (deletedSites n i) (deletedSites n j)))=
        a i/M*(BanachMagnitude.weights t n j*exp (-(t*dist (BanachMagnitude.sites n i) (BanachMagnitude.sites n j)))) := by
      rw [deletedSite_distance];unfold a;ring
    simp_rw [term,←Finset.mul_sum,BanachMagnitude.rows,mul_one]
    rw [←Finset.sum_div,C]
  exact Or.inr ⟨n+1,deletedSites n,a,fun i=>⟨_,originalSites_mem n i,rfl⟩,C,E ▸ one_div_pos.mpr pos,by simp [E,M]⟩

/-- Deleting the additional coordinate recovers the unbounded signed
magnitude ratios of the original harmonic simplex at every positive scale. -/
theorem deleted_infinite {t : ℝ} (ht : 0<t) : ¬BddAbove (ratios (record 0 '' K) t) := by
  rintro ⟨B,hB⟩
  let c:=t/(2*(1+t))
  have hc : 0<c := by dsimp [c];positivity
  have divg : Tendsto (fun n : ℕ=>∑j∈Finset.range n,BanachMagnitude.step j) atTop atTop := by
    simpa [BanachMagnitude.step] using Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨n,h⟩:=(divg.eventually (eventually_gt_atTop ((B-1)/c))).exists
  have near:=BanachMagnitude.mass_lower ht n
  change 1+c*_≤_ at near
  linarith [hB (deleted_mass ht.le n),(div_lt_iff₀ hc).mp h]

theorem interpolation (ε : ℝ) (he : 0<ε) (h₁ : ε≤1) :
    (∀x∈K,∀y∈K,dist (record 0 x) (record 0 y)≤dist (record ε x) (record ε y) ∧
      dist (record ε x) (record ε y)≤(1+ε)*dist (record 0 x) (record 0 y)) ∧
    ∀t>0,BddAbove (ratios (record ε '' K) t) ∧ magnitude (record ε '' K) t≤exp (t*recordConstant ε) ∧
      ¬BddAbove (ratios (record 0 '' K) t) := by
  refine ⟨fun _ hx _ hy=>distance_comparison (K_laws hx) (K_laws hy) he.le,?_⟩
  intro t ht
  exact ⟨(recorded_magnitude K_laws he ht.le).1,(recorded_magnitude K_laws he ht.le).2,deleted_infinite ht⟩
end ProbabilitySimplexMagnitude
