module

public import SolvedProblems.ProbabilitySimplexWidthCounterexample

@[expose] public section
noncomputable section
namespace ProbabilitySimplexMagnitude
open ProbabilityWidthKernel Real Finset Set Filter Topology
open scoped Classical

/-- Fix the coordinate group structure used by the ℓ¹ operations. -/
theorem coordinateAddClass : AddSubmonoidClass (AddSubgroup (PreLp (fun _ : ℕ=>ℝ))) (PreLp (fun _ : ℕ=>ℝ)) :=
  inferInstance

attribute [local instance 2000] coordinateAddClass

/-- Retain the mass in coordinate zero with weight ε; weight zero removes
the unused mass from the distance. -/
def record (ε : ℝ) (x : Space) : Space := x+((ε-1)*x 0) • basis 0

@[simp] theorem record_zero (ε : ℝ) (x : Space) : record ε x 0=ε*x 0 := by
  change x 0+((ε-1)*x 0)*basis 0 0=_
  simp [basis];ring

@[simp] theorem record_ne {k : ℕ} (hk : k≠0) (ε : ℝ) (x : Space) : record ε x k=x k := by
  change x k+((ε-1)*x 0)*basis 0 k=_
  rw [basis,lp.single_apply_ne (E:=fun _ : ℕ=>ℝ) 1 0 1 hk];ring

theorem record_sum {x : Space} (hx : x∈laws) : HasSum (fun k=>record 0 x k) (1-x 0) := by
  apply ((law_sum hx).sub (hasSum_ite_eq (0 : ℕ) (x 0))).congr_fun
  intro k
  by_cases h:k=0 <;> simp [h,record_ne]

theorem distance_record {ε : ℝ} (he : 0≤ε) (x y : Space) :
    dist (record ε x) (record ε y)=dist (record 0 x) (record 0 y)+ε*|x 0-y 0| := by
  have coord (e : ℝ) : HasSum (fun k=>|record e x k-record e y k|) (dist (record e x) (record e y)) := by
    simpa [dist_eq_norm,lp.coeFn_sub] using abs_sum (record e x-record e y)
  apply (coord ε).unique
  apply ((coord 0).add (hasSum_ite_eq (0 : ℕ) (ε*|x 0-y 0|))).congr_fun
  intro k
  by_cases h:k=0
  · simp [h,←mul_sub,abs_mul,abs_of_nonneg he]
  · simp [h,record_ne]

theorem missing_mass_gap {x y : Space} (hx : x∈laws) (hy : y∈laws) :
    |x 0-y 0|≤dist (record 0 x) (record 0 y) := by
  have upper {x y : Space} (hx : x∈laws) (hy : y∈laws) : (1-x 0)-(1-y 0)≤dist (record 0 x) (record 0 y) :=
    hasSum_le (fun k=>le_abs_self (record 0 x k-record 0 y k)) ((record_sum hx).sub (record_sum hy))
      (by simpa [dist_eq_norm,lp.coeFn_sub] using abs_sum (record 0 x-record 0 y))
  have hi:=upper hy hx
  rw [dist_comm] at hi
  exact abs_le.mpr ⟨by linarith [upper hx hy],by linarith⟩

theorem distance_comparison {x y : Space} (hx : x∈laws) (hy : y∈laws) {ε : ℝ} (he : 0≤ε) :
    dist (record 0 x) (record 0 y)≤dist (record ε x) (record ε y) ∧
    dist (record ε x) (record ε y)≤(1+ε)*dist (record 0 x) (record 0 y) := by
  rw [distance_record he]
  constructor
  · linarith [mul_nonneg he (abs_nonneg (x 0-y 0))]
  · nlinarith only [mul_le_mul_of_nonneg_left (missing_mass_gap hx hy) he]

theorem removed_energy {n} (x : Fin n→Space) (a : Fin n→ℝ) (hx : ∀i,x i∈laws) :
    energy (fun i j=>dist (record 0 (x i)) (record 0 (x j))) a≤
      2*(∑i,a i)*((∑i,a i)-(∑i,a i*x i 0)) := by
  let p i:=record 0 (x i)
  have ranges (k i) : p i k∈Set.Icc 0 1 := by
    by_cases h:k=0
    · simp [h,p]
    · simpa [p,h] using law_coord (hx i) k
  have pair (i j : Fin n) : HasSum (fun k=>|p i k-p j k|) (dist (p i) (p j)) := by
    simpa [dist_eq_norm,lp.coeFn_sub] using abs_sum (p i-p j)
  have left:=hasSum_sum (s:=univ) (fun i _=>hasSum_sum (s:=univ) (fun j _=>(pair i j).mul_left (a i*a j)))
  have right:=(hasSum_sum (s:=univ) (fun i _=>(record_sum (hx i)).mul_left (a i))).mul_left (2*∑i,a i)
  simpa only [energy,mul_sub,mul_one,Finset.sum_sub_distrib,mul_assoc] using
    hasSum_le (fun k=>coordinate_energy a (fun i=>p i k) (ranges k)) left right

def recordConstant (ε : ℝ) := (Nat.cast (R:=ℝ) 2)+(1-ε)^(Nat.succ 1)/(Nat.cast (R:=ℝ) 2*ε)

theorem record_energy {S : Set Space} (hS : S⊆laws) {ε : ℝ} (he : 0<ε) :
    energyBound (record ε '' S) (recordConstant ε) := by
  rintro n p a hp
  choose x hx eq using hp
  have q : p=fun i=>record ε (x i) := funext (fun i=>(eq i).symm)
  rw [q]
  let A:=∑i,a i
  let M:=∑i,a i*x i 0
  let R:=energy (fun i j=>dist (record 0 (x i)) (record 0 (x j))) a
  let E:=energy (fun i j=>|x i 0-x j 0|) a
  have rest : R≤2*A*(A-M) := removed_energy x a (fun i=>hS (hx i))
  have defic:=first_moment_deficit (by norm_num : (0:ℝ)<1) a (fun i=>x i 0) (fun i=>law_coord (hS (hx i)) 0)
  change 2*(M-A*((0+1)/2))^2≤(1-0)*((1-0)/2*A^2-E) at defic
  have total : energy (fun i j=>dist (record ε (x i)) (record ε (x j))) a=R+ε*E := by
    simp only [distance_record he.le,R,E,energy,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1;apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intros;ring
  change energy _ a≤recordConstant ε*A^2
  rw [total,recordConstant]
  have aux : (1-ε)^2/(2*ε)*(2*ε)=(1-ε)^2 := div_mul_cancel₀ _ (by positivity)
  apply (mul_le_mul_iff_left₀ (show 0<2*ε by positivity)).mp
  nlinarith only [mul_le_mul_of_nonneg_right rest (by positivity : 0≤2*ε),
    mul_le_mul_of_nonneg_right defic (by positivity : 0≤2*ε^2),
    sq_nonneg (2*ε*M+(1-ε)*A),congrArg (fun z : ℝ=>z*A^2) aux]

theorem recorded_magnitude {S : Set Space} (hS : S⊆laws) {ε t : ℝ} (he : 0<ε) (ht : 0≤t) :
    BddAbove (ratios (record ε '' S) t) ∧ magnitude (record ε '' S) t≤exp (t*recordConstant ε) := by
  have e:=record_energy hS he
  refine ⟨⟨exp (t*recordConstant ε),?_⟩,magnitude_upper e ht⟩
  rintro r (rfl|⟨n,p,a,hp,ha,en,rfl⟩)
  · exact (exp_pos _).le
  · have h:=exponential_bound e ht p a hp
    rw [ha,one_pow] at h
    rwa [inv_eq_one_div,div_le_iff₀ en]
end ProbabilitySimplexMagnitude
