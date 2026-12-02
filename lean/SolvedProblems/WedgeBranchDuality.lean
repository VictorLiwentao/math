module
public import SolvedProblems.WedgeQuadraticExchange
public import Mathlib.Algebra.BigOperators.Option
@[expose] public section
noncomputable section
namespace WedgeQuadratic
open Finset Set
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]

def branchK (Z : (i : ι) → Option (X i) → Option (X i) → ℝ) (i : ι) (x : X i) := Z i none (some x)
def schur (Z : (i : ι) → Option (X i) → Option (X i) → ℝ) (i : ι) (x y : X i) :=
  Z i (some x) (some y)-branchK Z i x*branchK Z i y

private theorem rank_one {Y : Type*} [Fintype Y] (k u : Y→ℝ) :
    quadratic (fun x y=>k x*k y) u = (branchCharge k u)^2 := by
  unfold quadratic branchCharge
  rw [pow_two,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _
  ring

theorem schur_identity (Z : (i : ι) → Option (X i) → Option (X i) → ℝ) (i : ι) (u : X i→ℝ) :
    quadratic (schur Z i) u = quadratic (fun x y=>Z i (some x) (some y)) u-(branchCharge (branchK Z i) u)^2 := by
  rw [←rank_one]
  simp only [quadratic,schur,sub_mul,Finset.sum_sub_distrib]

theorem schur_psd (Z : (i : ι) → Option (X i) → Option (X i) → ℝ)
    (diag : ∀ i,Z i none none=1) (symm : ∀ i x,Z i (some x) none=Z i none (some x))
    (psd : ∀ i w,0≤quadratic (Z i) w) (i : ι) (u : X i→ℝ) : 0≤quadratic (schur Z i) u := by
  let k := branchK Z i
  let c := branchCharge k u
  let w : Option (X i)→ℝ := Option.elim' (-c) u
  have eq : quadratic (Z i) w = quadratic (schur Z i) u := by
    rw [schur_identity]
    unfold quadratic
    simp only [Fintype.sum_option, w,Option.elim']
    simp_rw [diag,symm,one_mul]
    simp_rw [show ∀ x, Z i none (some x)=branchK Z i x from fun _ => rfl]
    have ca : (∑ x,branchK Z i x*(-c)*u x)=(-c)*c := by
      change (∑ x,k x*(-c)*u x)=(-c)*∑ x,k x*u x
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _=>by ring)
    have cb : (∑ x,branchK Z i x*u x*(-c))=c*(-c) := by
      change (∑ x,k x*u x*(-c))=(∑ x,k x*u x)*(-c)
      rw [Finset.sum_mul]
    rw [Finset.sum_add_distrib,ca,cb]
    change _ = _-c^2
    ring
  rw [←eq]
  exact psd i w

def totalMass (S : Finset ι) (b : ℝ) (u : Weights X) := b+∑ i∈S,branchMass (u i)
def totalEnergy (k : Weights X) (H : (i : ι) → X i → X i → ℝ) (S : Finset ι)
    (b : ℝ) (u : Weights X) := (b+∑ i∈S,branchCharge (k i) (u i))^2+∑ i∈S,quadratic (H i) (u i)

theorem score_eq (k : Weights X) (H : (i : ι) → X i → X i → ℝ) (S : Finset ι) (b : ℝ) (u : Weights X) :
    score k H S b u=2*totalMass S b u-totalEnergy k H S b u := by
  simp only [score,totalMass,totalEnergy,reward,Finset.sum_sub_distrib,←Finset.mul_sum]
  ring

/-- Physical energy in the wedge. The off-branch part is the sum of the
products of the two basepoint similarities for each ordered pair of branches. -/
theorem wedge_block_energy (Z : (i : ι) → Option (X i) → Option (X i) → ℝ) (S : Finset ι)
    (b : ℝ) (u : Weights X) :
    totalEnergy (branchK Z) (schur Z) S b u =
    b^2+2*b*(∑ i∈S,branchCharge (branchK Z i) (u i))+
      (∑ i∈S,quadratic (fun x y=> Z i (some x) (some y)) (u i))+
      ∑ i∈S,∑ j∈S.erase i,branchCharge (branchK Z i) (u i)*branchCharge (branchK Z j) (u j) := by
  let c := fun i => branchCharge (branchK Z i) (u i)
  have pair : (∑ i∈S,c i)^2 = (∑ i∈S,(c i)^2) + ∑ i∈S,∑ j∈S.erase i,c i*c j := by
    simp only [pow_two,Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i hi
    simpa only [mul_comm] using (Finset.add_sum_erase S (fun j => c i*c j) hi).symm
  unfold totalEnergy
  simp_rw [schur_identity,Finset.sum_sub_distrib]
  change (b+∑ i∈S,c i)^2+(_-∑ i∈S,(c i)^2)= b^2+2*b*(∑ i∈S,c i)+_+_
  nlinarith [pair]

def weighted (a : ℝ) (u : Weights X) : Weights X := fun i x => a*u i x
theorem mass_scale (S : Finset ι) (a b : ℝ) (u : Weights X) :
    totalMass S (a*b) (weighted a u) = a*totalMass S b u := by
  simp only [totalMass,branchMass,weighted,mul_add,Finset.mul_sum]
theorem energy_scale (k : Weights X) (H : (i : ι) → X i → X i → ℝ) (S : Finset ι)
    (a b : ℝ) (u : Weights X) : totalEnergy k H S (a*b) (weighted a u) = a^2*totalEnergy k H S b u := by
  have c i : branchCharge (k i) (weighted a u i)=a*branchCharge (k i) (u i) := by
    simp only [branchCharge,weighted,Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _=>by ring)
  have q i : quadratic (H i) (weighted a u i)=a^2*quadratic (H i) (u i) := by
    simp only [quadratic,weighted,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    exact Finset.sum_congr rfl (fun _ _=>by ring)
  simp only [totalEnergy,c,q,←Finset.mul_sum,←mul_add,mul_pow]

def probabilities (k : Weights X) (H : (i : ι) → X i → X i → ℝ) (S : Finset ι) : Set ℝ :=
  {v | ∃ b : ℝ, ∃ u : Weights X, 0≤b ∧ (∀ i x,0≤u i x) ∧ totalMass S b u=1 ∧ v=(totalEnergy k H S b u)⁻¹}

theorem charge_floor (k : Weights X) (kp : ∀ i x,0<k i x) : ∃ ε,0<ε ∧ ε≤1 ∧ ∀ i x,ε≤k i x := by
  classical
  let f : (Σ i,X i)→ℝ := fun p=>k p.1 p.2
  let F := insert 1 (Finset.univ.image f)
  have hn : F.Nonempty := ⟨1,Finset.mem_insert_self ..⟩
  refine ⟨F.min' hn,?_,F.min'_le _ (Finset.mem_insert_self ..),?_⟩
  · have h := F.min'_mem hn
    rcases Finset.mem_insert.mp h with u|u
    · rw [u]; norm_num
    · obtain ⟨p,_,hp⟩ := Finset.mem_image.mp u
      rw [←hp]; exact kp _ _
  · intro i x
    exact F.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨i,x⟩,Finset.mem_univ _,rfl⟩))

theorem energy_floor (k : Weights X) (H : (i : ι) → X i → X i → ℝ)
    (psd : ∀ i w,0≤quadratic (H i) w) {ε : ℝ} (ep : 0<ε) (e1 : ε≤1) (ek : ∀ i x,ε≤k i x)
    (S : Finset ι) {b : ℝ} (bn : 0≤b) {u : Weights X} (un : ∀ i x,0≤u i x) :
    (ε*totalMass S b u)^2≤totalEnergy k H S b u := by
  have m : 0≤totalMass S b u := add_nonneg bn (Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun x _=>un i x)))
  have c : ε*totalMass S b u ≤ b+∑ i∈S,branchCharge (k i) (u i) := by
    simp only [totalMass,branchMass,branchCharge,mul_add,Finset.mul_sum]
    apply add_le_add (by simpa using mul_le_mul_of_nonneg_right e1 bn)
    exact Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun x _=>mul_le_mul_of_nonneg_right (ek i x) (un i x)))
  exact (pow_le_pow_left₀ (mul_nonneg ep.le m) c 2).trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun i _=>psd i _)))

end WedgeQuadratic
