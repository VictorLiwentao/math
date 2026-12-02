module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section

namespace MetricProductDiversity

abbrev Label := Fin 5
abbrev Copy := Fin 9
abbrev Site := Label × Copy

def adjacent (i j : Label) : Prop := i+1=j ∨ j+1=i
instance (i j : Label) : Decidable (adjacent i j) := inferInstanceAs (Decidable (_ ∨ _))

theorem pentagon_form {a b c d e : ℝ} (a0:0≤a) (b0:0≤b) (c0:0≤c) (d0:0≤d) (e0:0≤e) :
    (a+b+c+d+e)^2 ≤ 2*(a^2+b^2+c^2+d^2+e^2+2*(a*b+b*c+c*d+d*e+e*a)) := by
  rcases le_total e c with ec|ce
  · nlinarith only [sq_nonneg ((e+(a+b))-(c+d)),mul_nonneg b0 (sub_nonneg.mpr ec),mul_nonneg d0 e0]
  · nlinarith only [sq_nonneg (((a+b)+c)-(d+e)),mul_nonneg a0 (sub_nonneg.mpr ce),mul_nonneg c0 d0]

theorem pentagon_lower (p : Label → ℝ) (nn : ∀i,0≤p i) :
    (∑ i,p i)^2 ≤ 2*((∑ i,(p i)^2)+∑ i,∑ j,if adjacent i j then p i*p j else 0) := by
  have h := pentagon_form (nn 0) (nn 1) (nn 2) (nn 3) (nn 4)
  simp only [Fin.sum_univ_five,
    if_neg (show ¬adjacent 0 0 by decide),
    if_pos (show  adjacent 0 1 by decide),
    if_neg (show ¬adjacent 0 2 by decide),
    if_neg (show ¬adjacent 0 3 by decide),
    if_pos (show  adjacent 0 4 by decide),
    if_pos (show  adjacent 1 0 by decide),
    if_neg (show ¬adjacent 1 1 by decide),
    if_pos (show  adjacent 1 2 by decide),
    if_neg (show ¬adjacent 1 3 by decide),
    if_neg (show ¬adjacent 1 4 by decide),
    if_neg (show ¬adjacent 2 0 by decide),
    if_pos (show  adjacent 2 1 by decide),
    if_neg (show ¬adjacent 2 2 by decide),
    if_pos (show  adjacent 2 3 by decide),
    if_neg (show ¬adjacent 2 4 by decide),
    if_neg (show ¬adjacent 3 0 by decide),
    if_neg (show ¬adjacent 3 1 by decide),
    if_pos (show  adjacent 3 2 by decide),
    if_neg (show ¬adjacent 3 3 by decide),
    if_pos (show  adjacent 3 4 by decide),
    if_pos (show  adjacent 4 0 by decide),
    if_neg (show ¬adjacent 4 1 by decide),
    if_neg (show ¬adjacent 4 2 by decide),
    if_pos (show  adjacent 4 3 by decide),
    if_neg (show ¬adjacent 4 4 by decide), add_zero,zero_add]
  linarith only [h]

/-- The five cycle label computations for the square code. -/
theorem code_adjacency (i j : Label) (ne : i≠j) :
    adjacent (2*i) (2*j) ↔ ¬adjacent i j := by
  exact (show ∀ i j : Label, i≠j → (adjacent (2*i) (2*j) ↔ ¬adjacent i j) by decide) i j ne

theorem code_injective : Function.Injective (fun i : Label => 2*i) := by decide

end MetricProductDiversity

namespace MetricProductDiversity
open Finset

def expect {α : Type*} [Fintype α] (p f : α→ℝ) : ℝ := ∑ x,p x*f x

def energy {α : Type*} [Fintype α] (K : α→α→ℝ) (p q : α→ℝ) : ℝ :=
  expect p (fun x => expect q (K x))

theorem expect_add {α : Type*} [Fintype α] (p f g : α→ℝ) :
    expect p (fun x=>f x+g x)=expect p f+expect p g := by
  simp [expect,mul_add,Finset.sum_add_distrib]

theorem expect_mul {α : Type*} [Fintype α] (p f : α→ℝ) (c:ℝ) :
    expect p (fun x=>c*f x)=c*expect p f := by
  simp [expect,Finset.mul_sum,mul_left_comm]

theorem expect_const {α:Type*} [Fintype α] (p:α→ℝ) (c:ℝ) :
    expect p (fun _=>c)=c*∑x,p x := by simp [expect,Finset.mul_sum,mul_comm]

theorem expect_tensor {α β:Type*} [Fintype α] [Fintype β] (p f:α→ℝ) (q g:β→ℝ) :
    expect (fun z:α×β=>p z.1*q z.2) (fun z=>f z.1*g z.2)=expect p f*expect q g := by
  simp only [expect,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm (s:=(Finset.univ : Finset α)) (t:=(Finset.univ : Finset β))]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  ring

theorem energy_tensor {α β:Type*} [Fintype α] [Fintype β]
    (K:α→α→ℝ) (L:β→β→ℝ) (p p':α→ℝ) (q q':β→ℝ) :
    energy (fun z w:α×β=>K z.1 w.1*L z.2 w.2) (fun z=>p z.1*q z.2) (fun w=>p' w.1*q' w.2)
      = energy K p p' * energy L q q' := by
  simp only [energy,expect_tensor]
  exact expect_tensor p (fun x=>expect p' (K x)) q (fun y=>expect q' (L y))

def groupMass (p:Site→ℝ) (i:Label) := ∑ a:Copy,p (i,a)

theorem expect_label (p : Site→ℝ) (f : Label→ℝ) :
    expect p (fun x=>f x.1)=expect (groupMass p) f := by
  simp [expect,groupMass,Fintype.sum_prod_type,Finset.sum_mul]

def edge (i j:Label) : ℝ := if adjacent i j then 1 else 0
def delta {α:Type*} [DecidableEq α] (x y : α) : ℝ := if x=y then 1 else 0

/-- The exponential similarity of the 45-site two-distance realization. -/
def baseKernel (x y:Site) : ℝ := 1/64+(7/64)*edge x.1 y.1+(63/64)*delta x y

theorem energy_decompose (p q:Site→ℝ) :
    energy baseKernel p q =
      (1/64)*(∑ x,p x)*(∑ y,q y)+(7/64)*energy edge (groupMass p) (groupMass q)+
      (63/64)*∑ x,p x*q x := by
  have inn (x:Site) : expect q (baseKernel x)=(1/64)*(∑y,q y)+(7/64)*expect (groupMass q) (edge x.1)+(63/64)*q x := by
    unfold baseKernel
    rw [expect_add,expect_add,expect_const,expect_mul,expect_mul,expect_label]
    simp [expect,delta,mul_ite]
  unfold energy
  simp only [inn]
  rw [expect_add,expect_add,expect_const,expect_mul,expect_mul,expect_label p (fun i=>expect (groupMass q) (edge i))]
  unfold expect
  ring

theorem base_lower (p : Site→ℝ) (nn : ∀x,0≤p x) (total : ∑x,p x=1) :
    9/128 ≤ energy baseKernel p p := by
  let m := groupMass p
  have mn (i:Label) : 0≤m i := Finset.sum_nonneg (fun a _=>nn (i,a))
  have mt : ∑i,m i=1 := by simpa [m,groupMass,Fintype.sum_prod_type] using total
  have cs (i:Label) : (m i)^2≤9*∑ a:Copy,(p (i,a))^2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Copy) (fun _ => (1:ℝ)) (fun a=>p (i,a))
    simpa [m,groupMass] using h
  have sums : (∑ i,(m i)^2) ≤ 9*∑x:Site,(p x)^2 := by
    simpa only [←Finset.mul_sum,Fintype.sum_prod_type] using Finset.sum_le_sum (s:=Finset.univ) (fun i _=>cs i)
  have e : energy edge m m=∑ i,∑ j,if adjacent i j then m i*m j else 0 := by
    unfold energy expect edge
    simp only [Finset.mul_sum,mul_ite,mul_one,mul_zero]
  have h := pentagon_lower m mn
  rw [mt,one_pow,←e] at h
  rw [energy_decompose,total]
  simp only [←sq]
  linarith only [sums,h]

end MetricProductDiversity

namespace MetricProductDiversity
open Finset
abbrev Pair := Site×Site

def group (i:Label) (x:Site) : ℝ := if x.1=i then 1/9 else 0

theorem group_nonneg (i:Label) (x:Site) : 0≤group i x := by
  unfold group;split <;> norm_num

theorem group_mass (i j:Label) : groupMass (group i) j=delta i j := by
  by_cases same : i=j
  · subst j;norm_num [groupMass,group,delta]
  · simp [groupMass,group,delta,same,Ne.symm same]

theorem group_sum (i:Label) : ∑x,group i x=1 := by
  change (∑x:Site,group i x)=_
  rw [Fintype.sum_prod_type]
  change (∑j,groupMass (group i) j)=_
  simp [group_mass,delta]

theorem group_overlap (i j:Label) : (∑x,group i x*group j x)=delta i j/9 := by
  by_cases eq : i=j
  · subst j
    simp [Fintype.sum_prod_type,group,delta,ite_mul,mul_ite]
  · have zero (x:Site) : group i x*group j x=0 := by
      by_cases ix : x.1=i <;> simp [group,ix,eq]
    simp [zero,delta,eq]

def effective (i j : Label) : ℝ := if i=j ∨ adjacent i j then 1/8 else 1/64

theorem group_energy (i j:Label) : energy baseKernel (group i) (group j)=effective i j := by
  rw [energy_decompose,group_overlap,group_sum,group_sum]
  have val : energy edge (groupMass (group i)) (groupMass (group j))=edge i j := by
    simp [energy,expect,group_mass,delta,ite_mul]
  rw [val]
  have ir (x:Label) : ¬adjacent x x := (show ∀ x : Label, ¬adjacent x x by decide) x
  by_cases e : i=j
  · subst j;norm_num [effective,delta,edge,ir]
  · by_cases a : adjacent i j <;> norm_num [effective,delta,edge,e,a]

def pairKernel (z w:Pair) := baseKernel z.1 w.1*baseKernel z.2 w.2
def codeBlock (i : Label) (z:Pair) := group i z.1*group (2*i) z.2
def trial (z:Pair) := (1/5:ℝ)*∑i,codeBlock i z

theorem trial_nonneg (z:Pair) : 0≤trial z := mul_nonneg (by norm_num) (Finset.sum_nonneg
  (fun i _ => mul_nonneg (group_nonneg _ _) (group_nonneg _ _)))

theorem trial_sum : ∑z,trial z=1 := by
  have block (i:Label) : ∑z,codeBlock i z=1 := by
    rw [Fintype.sum_prod_type]
    simp only [codeBlock,←Finset.mul_sum,group_sum,mul_one]
  unfold trial
  rw [←Finset.mul_sum,Finset.sum_comm]
  simp [block]

private theorem expect_weight_mul {α:Type*} [Fintype α] (c:ℝ) (p f:α→ℝ) :
    expect (fun x=>c*p x) f=c*expect p f := by simp [expect,Finset.mul_sum,mul_assoc]

private theorem expect_weight_sum {α ι:Type*} [Fintype α] [Fintype ι] (p:ι→α→ℝ) (f:α→ℝ) :
    expect (fun x=>∑i,p i x) f=∑i,expect (p i) f := by
  simp only [expect,Finset.sum_mul]
  rw [Finset.sum_comm]

private theorem expect_fun_sum {α ι:Type*} [Fintype α] [Fintype ι] (p:α→ℝ) (f:ι→α→ℝ) :
    expect p (fun x=>∑i,f i x)=∑i,expect p (f i) := by
  simp only [expect,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem trial_energy : energy pairKernel trial trial=3/640 := by
  have entry (i j:Label) : energy pairKernel (codeBlock i) (codeBlock j) =
      (1/512:ℝ)+(if i=j then 7/512 else 0) := by
    change energy (fun z w:Pair=>baseKernel z.1 w.1*baseKernel z.2 w.2)
      (fun z=>group i z.1*group (2*i) z.2) (fun z=>group j z.1*group (2*j) z.2)=_
    rw [energy_tensor,group_energy,group_energy]
    by_cases e : i=j
    · subst j;norm_num [effective]
    · have em : (2:Label)*i≠2*j := (fun h=>e (code_injective h))
      rw [effective,effective]
      simp only [e,em,false_or,if_false,code_adjacency i j e]
      by_cases a : adjacent i j <;> norm_num [a]
  have expanded : energy pairKernel trial trial=(1/5)*∑i,(1/5)*∑j,energy pairKernel (codeBlock i) (codeBlock j) := by
    unfold energy trial
    simp only [expect_weight_mul,expect_weight_sum,expect_mul,expect_fun_sum,←Finset.mul_sum]
    congr 2
    exact Finset.sum_comm
  rw [expanded]
  simp only [entry,Finset.sum_add_distrib]
  norm_num

end MetricProductDiversity

namespace MetricProductDiversity

structure Weights (α:Type*) [Fintype α] where
  mass : α→ℝ
  nonneg_mass : ∀x,0≤mass x
  total_mass : ∑x,mass x=1

instance {α:Type*} [Fintype α] [Nonempty α] : Nonempty (Weights α) := by
  classical
  obtain ⟨a⟩ := ‹Nonempty α›
  exact ⟨⟨(fun x=>if x=a then 1 else 0),(fun x=>by split <;> norm_num),by simp⟩⟩

def minEnergy {α:Type*} [Fintype α] (K:α→α→ℝ) :=
  ⨅ p:Weights α, energy K p.mass p.mass
def diversity {α:Type*} [Fintype α] (K:α→α→ℝ) := (minEnergy K)⁻¹

theorem energy_lower_of_kernel {α:Type*} [Fintype α] {K:α→α→ℝ} {b:ℝ} (h:∀ x y,b≤K x y) (p:Weights α) :
    b ≤ energy K p.mass p.mass := by
  have inner (x:α) : b≤expect p.mass (K x) := by
    calc
      _ = expect p.mass (fun _=>b) := by rw [expect_const,p.total_mass,mul_one]
      _ ≤ _ := Finset.sum_le_sum (fun y _=>mul_le_mul_of_nonneg_left (h x y) (p.nonneg_mass y))
  calc
    _ = expect p.mass (fun _=>b) := by rw [expect_const,p.total_mass,mul_one]
    _ ≤ _ := Finset.sum_le_sum (fun x _=>mul_le_mul_of_nonneg_left (inner x) (p.nonneg_mass x))

theorem minEnergy_le {α:Type*} [Fintype α] {K:α→α→ℝ} {b:ℝ} (h:∀ x y,b≤K x y) (p:Weights α) :
    minEnergy K ≤ energy K p.mass p.mass := by
  unfold minEnergy
  apply ciInf_le _ p
  exact ⟨b,by rintro _ ⟨q,rfl⟩;exact energy_lower_of_kernel h q⟩

theorem minEnergy_pos {α:Type*} [Fintype α] [Nonempty α] {K:α→α→ℝ} {b:ℝ} (b0:0<b) (h:∀ x y,b≤K x y) :
    0<minEnergy K := b0.trans_le (le_ciInf (energy_lower_of_kernel h))

theorem base_positive (x y:Site) : 1/64≤baseKernel x y := by
  unfold baseKernel edge delta
  split <;> split <;> norm_num

theorem base_diversity_bounds : 0 < diversity baseKernel ∧ diversity baseKernel ≤ 128/9 := by
  have lo : 9/128≤minEnergy baseKernel := le_ciInf (fun (p : Weights Site)=>base_lower p.mass p.nonneg_mass p.total_mass)
  have hi : 0<minEnergy baseKernel := (by norm_num : (0:ℝ)<9/128).trans_le lo
  refine ⟨inv_pos.mpr hi,?_⟩
  calc
    diversity baseKernel ≤ (9/128:ℝ)⁻¹ := inv_anti₀ (by norm_num) lo
    _ = _ := by norm_num

def blockKernel (k:ℕ) (x y:Fin k→Pair) := ∏i,pairKernel (x i) (y i)
def blockTrial (k:ℕ) (x:Fin k→Pair) := ∏i,trial (x i)

private theorem sum_prod_functions {α:Type*} [Fintype α] (k:ℕ) (f:Fin k→α→ℝ) :
    (∑ x:Fin k→α,∏i,f i (x i)) = ∏i, ∑a,f i a := by
  classical
  simpa using Finset.prod_univ_sum (fun _ : Fin k => (Finset.univ : Finset α)) f |>.symm

def block_trial_weights (k:ℕ) : Weights (Fin k→Pair) where
  mass := blockTrial k
  nonneg_mass x := Finset.prod_nonneg (fun i _ => trial_nonneg _)
  total_mass := by simp [blockTrial,sum_prod_functions,trial_sum]

theorem block_energy (k:ℕ) : energy (blockKernel k) (blockTrial k) (blockTrial k)=(3/640:ℝ)^k := by
  have inner (x : Fin k→Pair) : expect (blockTrial k) (blockKernel k x)=∏i,expect trial (pairKernel (x i)) := by
    unfold expect blockTrial blockKernel
    simp only [← Finset.prod_mul_distrib]
    exact sum_prod_functions k (fun i z=>trial z*pairKernel (x i) z)
  unfold energy
  simp only [inner]
  unfold expect blockTrial
  simp only [← Finset.prod_mul_distrib]
  rw [sum_prod_functions k (fun _ z=>trial z*∑y,trial y*pairKernel z y)]
  change (∏ _ : Fin k, energy pairKernel trial trial) = _
  simp [trial_energy,div_pow]

theorem pair_positive (x y:Pair) : (1/64:ℝ)^2≤pairKernel x y := by
  rw [sq];exact mul_le_mul (base_positive _ _) (base_positive _ _) (by norm_num)
    ((by norm_num : (0:ℝ)≤1/64).trans (base_positive _ _))

theorem block_positive (k:ℕ) (x y:Fin k→Pair) : ((1/64:ℝ)^2)^k ≤blockKernel k x y := by
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,blockKernel] using
    Finset.prod_le_prod₀ (s:=Finset.univ) (f:=fun _ : Fin k => (1/64:ℝ)^2) (g:=fun i=>pairKernel (x i) (y i))
      (fun _ _=>by norm_num) (fun i _=>pair_positive _ _)

theorem pair_diversity_bound : (640/3:ℝ) ≤ diversity pairKernel := by
  let p : Weights Pair := ⟨trial,trial_nonneg,trial_sum⟩
  have hi := (minEnergy_le pair_positive p).trans_eq trial_energy
  have low := minEnergy_pos (by norm_num : (0:ℝ)<(1/64)^2) pair_positive
  simpa only [diversity,show (640/3:ℝ)=(3/640:ℝ)⁻¹ by norm_num] using inv_anti₀ low hi

theorem block_diversity_bound (k:ℕ) : (640/3:ℝ)^k ≤ diversity (blockKernel k) := by
  have hi := (minEnergy_le (block_positive k) (block_trial_weights k)).trans_eq (block_energy k)
  have low := minEnergy_pos (pow_pos (by norm_num : (0:ℝ)<(1/64)^2) k) (block_positive k)
  simpa only [diversity,←inv_pow,show (3/640:ℝ)⁻¹=640/3 by norm_num] using inv_anti₀ low hi

theorem improvement : diversity baseKernel^2 < diversity pairKernel ∧
    ∀ k:ℕ,(135/128:ℝ)^k ≤ diversity (blockKernel k)/diversity baseKernel^(2*k) := by
  obtain ⟨hp,hb⟩ := base_diversity_bounds
  constructor
  · calc
      _ ≤ (128/9:ℝ)^2 := pow_le_pow_left₀ hp.le hb _
      _ < (640/3:ℝ) := by norm_num
      _ ≤ _ := pair_diversity_bound
  · intro k
    apply (le_div_iff₀ (pow_pos hp (2*k))).mpr
    rw [pow_mul,←mul_pow]
    calc
      _ ≤ ((135/128:ℝ)*(128/9)^2)^k := pow_le_pow_left₀ (mul_nonneg (by norm_num) (sq_nonneg _))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hb _) (by norm_num)) _
      _ = (640/3:ℝ)^k := by norm_num
      _ ≤ _ := block_diversity_bound k

end MetricProductDiversity

namespace MetricProductDiversity
open Real

def siteDist (x y:Site) : ℝ := if x=y then 0 else if adjacent x.1 y.1 then log 8 else 2*log 8
def pairDist (x y:Pair) : ℝ := siteDist x.1 y.1+siteDist x.2 y.2
def blockDist (k:ℕ) (x y:Fin k→Pair) : ℝ := ∑i,pairDist (x i) (y i)

theorem radius_pos : 0<log 8 := log_pos (by norm_num)

theorem two_distances (x y:Site) (ne:x≠y) : siteDist x y=log 8 ∨ siteDist x y=2*log 8 := by
  rw [siteDist,if_neg ne]
  split <;> simp

def siteMetric : MetricSpace Site where
  dist := siteDist
  dist_self x := by simp [siteDist]
  dist_comm x y := by
    have ad : adjacent x.1 y.1 ↔ adjacent y.1 x.1 := or_comm
    by_cases e:x=y
    · subst y;rfl
    · simp [siteDist,e,Ne.symm e,ad]
  dist_triangle x y z := by
    by_cases xy:x=y
    · subst y;simp [siteDist]
    by_cases yz:y=z
    · subst z;simp [siteDist]
    by_cases xz:x=z
    · subst z;rw [siteDist,if_pos rfl]
      rcases two_distances x y xy with h|h <;> rcases two_distances y x (Ne.symm xy) with j|j <;> rw [h,j] <;> linarith [radius_pos]
    rcases two_distances x y xy with h|h <;> rcases two_distances y z yz with j|j <;>
      rcases two_distances x z xz with k|k <;> rw [h,j,k] <;> linarith [radius_pos]
  eq_of_dist_eq_zero := by
    intro x y zero
    by_contra ne
    rcases two_distances x y ne with h|h <;> rw [h] at zero <;> linarith [radius_pos]

def pairMetric : MetricSpace Pair := by
  letI := siteMetric
  exact {
    dist := pairDist
    dist_self := fun x => by change dist x.1 x.1+dist x.2 x.2=0;simp
    dist_comm := fun x y => by change dist x.1 y.1+dist x.2 y.2=dist y.1 x.1+dist y.2 x.2;rw [dist_comm x.1,dist_comm x.2]
    dist_triangle := fun x y z => by
      change dist x.1 z.1+dist x.2 z.2≤(dist x.1 y.1+dist x.2 y.2)+(dist y.1 z.1+dist y.2 z.2)
      linarith [dist_triangle x.1 y.1 z.1,dist_triangle x.2 y.2 z.2]
    eq_of_dist_eq_zero := by
      intro x y e;change dist x.1 y.1+dist x.2 y.2=0 at e
      exact Prod.ext (dist_eq_zero.mp (by linarith [dist_nonneg (x:=x.1) (y:=y.1),dist_nonneg (x:=x.2) (y:=y.2)]))
        (dist_eq_zero.mp (by linarith [dist_nonneg (x:=x.1) (y:=y.1),dist_nonneg (x:=x.2) (y:=y.2)])) }

def blockMetric (k:ℕ) : MetricSpace (Fin k→Pair) := by
  letI := pairMetric
  exact {
    dist := blockDist k
    dist_self := fun x => by change (∑i,dist (x i) (x i))=0;simp
    dist_comm := fun x y => Finset.sum_congr rfl (fun i _=>dist_comm (x i) (y i))
    dist_triangle := fun x y z => by
      change (∑i,dist (x i) (z i)) ≤ (∑i,dist (x i) (y i))+(∑i,dist (y i) (z i))
      rw [←Finset.sum_add_distrib];exact Finset.sum_le_sum (fun i _=>dist_triangle _ _ _)
    eq_of_dist_eq_zero := by
      intro x y e;funext i;apply dist_eq_zero.mp
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _=>dist_nonneg (x:=x j) (y:=y j))).mp e i (Finset.mem_univ _) }

theorem kernel_is_exponential (x y:Site) : exp (-siteDist x y)=baseKernel x y := by
  have ir (i:Label) : ¬adjacent i i := (show ∀i:Label,¬adjacent i i by decide) i
  by_cases eq:x=y
  · subst y;norm_num [siteDist,baseKernel,edge,delta,ir]
  · by_cases a:adjacent x.1 y.1
    · norm_num [siteDist,baseKernel,edge,delta,eq,a,exp_neg,exp_log (by norm_num : 0<(8:ℝ))]
    · rw [siteDist,if_neg eq,if_neg a,← show log (8:ℝ)+log 8=2*log 8 by ring,neg_add,exp_add,exp_neg,exp_log (by norm_num : 0<(8:ℝ))]
      norm_num [baseKernel,edge,delta,eq,a]

def metricDiversity {α:Type*} [Fintype α] (M:MetricSpace α) :=
  diversity (fun x y => exp (-M.dist x y))

theorem site_diversity : metricDiversity siteMetric = diversity baseKernel := by
  unfold metricDiversity
  change diversity (fun x y => exp (-siteDist x y))=_
  simp only [kernel_is_exponential]

theorem pair_diversity : metricDiversity pairMetric = diversity pairKernel := by
  unfold metricDiversity
  change diversity (fun x y : Pair => exp (-(siteDist x.1 y.1+siteDist x.2 y.2)))=_
  simp only [neg_add,exp_add,kernel_is_exponential]
  rfl

theorem power_diversity (k:ℕ) : metricDiversity (blockMetric k) = diversity (blockKernel k) := by
  unfold metricDiversity
  change diversity (fun x y : Fin k→Pair => exp (-(∑i,pairDist (x i) (y i))))=_
  simp only [← Finset.sum_neg_distrib,Real.exp_sum,pairDist,neg_add,exp_add,kernel_is_exponential]
  rfl

theorem site_diversity_exact : metricDiversity siteMetric=128/9 := by
  let w (x:Site) := (1/2:ℝ)*(group 0 x+group 2 x)
  let P : Weights Site := ⟨w,(fun x=>mul_nonneg (by norm_num) (add_nonneg (group_nonneg 0 x) (group_nonneg 2 x))),
    by simp only [w,←Finset.mul_sum,Finset.sum_add_distrib,group_sum];norm_num⟩
  have ew (f:Site→ℝ) : expect w f=(1/2)*(expect (group 0) f+expect (group 2) f) := by
    simp only [expect,w,mul_assoc,←Finset.mul_sum,add_mul,Finset.sum_add_distrib]
  have eq : energy baseKernel w w=(1/4)*(energy baseKernel (group 0) (group 0)+
      energy baseKernel (group 0) (group 2)+energy baseKernel (group 2) (group 0)+energy baseKernel (group 2) (group 2)) := by
    simp only [energy,ew,expect_mul,expect_add]
    ring
  have trialE : energy baseKernel P.mass P.mass=9/128 := by
    change energy baseKernel w w=_
    rw [eq]
    have n02 : ¬adjacent 0 2 := by decide
    have n20 : ¬adjacent 2 0 := by decide
    norm_num [group_energy,effective,n02,n20]
  have lo : 9/128≤minEnergy baseKernel := le_ciInf (fun p : Weights Site=>base_lower p.mass p.nonneg_mass p.total_mass)
  have exactE := le_antisymm ((minEnergy_le base_positive P).trans_eq trialE) lo
  rw [site_diversity,diversity,exactE]
  norm_num

theorem product_counterexample :
    Fintype.card Site=45 ∧
    (∀ x y:Site,x≠y → siteMetric.dist x y=log 8 ∨ siteMetric.dist x y=2*log 8) ∧
    (∃x y:Site,siteMetric.dist x y=log 8) ∧ (∃x y:Site,siteMetric.dist x y=2*log 8) ∧
    metricDiversity siteMetric^2 < metricDiversity pairMetric ∧
    ∀k:ℕ,(135/128:ℝ)^k ≤ metricDiversity (blockMetric k)/(metricDiversity siteMetric)^(2*k) := by
  refine ⟨by decide,two_distances,⟨(0,0),(1,0),?_⟩,⟨(0,0),(0,1),?_⟩,?_,?_⟩
  · change siteDist (0,0) (1,0)=_;norm_num [siteDist,adjacent]
  · change siteDist (0,0) (0,1)=_;norm_num [siteDist,adjacent]
  · simpa only [site_diversity,pair_diversity] using improvement.1
  · simpa only [site_diversity,power_diversity] using improvement.2

end MetricProductDiversity
