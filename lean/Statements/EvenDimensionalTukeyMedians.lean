module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Tactic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section
noncomputable section

section
namespace EvenSimplexMedian
open Finset
abbrev Part (n : ℕ) := Fin n → ℝ
abbrev Dim (n : ℕ) := Fin n ⊕ Fin n
abbrev Point (n : ℕ) := Dim n → ℝ
abbrev Vertex (n : ℕ) := Fin (n+1)
abbrev Label (n : ℕ) := Vertex n ⊕ (Vertex n ⊕ Vertex n × Vertex n)
abbrev Config (n : ℕ) := Label n → Point n
def A {n} (i : Vertex n) : Label n := .inl i
def B {n} (i : Vertex n) : Label n := .inr (.inl i)
def G {n} (ij : Vertex n × Vertex n) : Label n := .inr (.inr ij)
def frac (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹
theorem frac_pos (n : ℕ) : 0<frac n := by unfold frac; positivity
theorem frac_mul (n : ℕ) : ((n:ℝ)+1)*frac n=1 := by unfold frac; field_simp

def corner {n} (i : Vertex n) : Part n := fun k => if i=k.succ then 1 else 0
def vertex {n} (i : Vertex n) : Part n := fun k => corner i k-frac n
def glue {n} (a b : Part n) : Point n := Sum.elim a b
def refCloud (n : ℕ) : Config n := Sum.elim (fun i => glue (vertex i) 0)
  (Sum.elim (fun j => glue 0 (vertex j)) (fun ij => glue (vertex ij.1) (vertex ij.2)))
def pairing {n} (u v : Point n) : ℝ := dotProduct u v
def ev {n} (w : Part n) (i : Vertex n) := ∑ k,w k*vertex i k

@[simp] theorem zero_ne_succ {n} (k : Fin n) : (0 : Fin (n+1))≠k.succ := (Fin.succ_ne_zero k).symm

theorem corner_sum {n} (k : Fin n) : ∑ i : Vertex n,corner i k=1 := by simp [corner]
theorem vertex_sum {n} (k : Fin n) : ∑ i : Vertex n,vertex i k=0 := by
  simp only [vertex,Finset.sum_sub_distrib,corner_sum,Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,frac_mul,sub_self]
theorem ev_sum {n} (w : Part n) : ∑ i : Vertex n,ev w i=0 := by
  unfold ev; rw [Finset.sum_comm]; simp [←Finset.mul_sum,vertex_sum]
theorem ev_zero {n} (i : Vertex n) : ev 0 i=0 := by simp [ev]

theorem ev_base {n} (w : Part n) (i : Vertex n) :
    ev w i=(∑ k,w k*corner i k)-(∑ k,w k)*frac n := by simp [ev,vertex,mul_sub,Finset.sum_sub_distrib,Finset.sum_mul]
theorem ev_diff {n} (w : Part n) (k : Fin n) : ev w k.succ-ev w 0=w k := by
  simp [ev_base,corner,Fin.succ_inj,mul_ite]
theorem ev_ne {n} {w : Part n} (nz : w≠0) : ev w ≠ 0 := by
  intro h; apply nz; funext k; have e := ev_diff w k; rw [h] at e; simpa using e.symm

theorem pairing_glue {n} (u : Point n) (a b : Part n) :
    pairing u (glue a b)=(∑ k,u (.inl k)*a k)+∑ k,u (.inr k)*b k := by
  simp [pairing,dotProduct,Fintype.sum_sum_type,glue]
theorem eval_A {n} (u : Point n) (i : Vertex n) : pairing u (refCloud n (A i))=ev (fun k => u (.inl k)) i := by
  simp [refCloud,A,pairing_glue,ev]
theorem eval_B {n} (u : Point n) (i : Vertex n) : pairing u (refCloud n (B i))=ev (fun k => u (.inr k)) i := by
  simp [refCloud,B,pairing_glue,ev]
theorem eval_G {n} (u : Point n) (ij : Vertex n × Vertex n) :
    pairing u (refCloud n (G ij))=ev (fun k => u (.inl k)) ij.1+ev (fun k => u (.inr k)) ij.2 := by
  simp [refCloud,G,pairing_glue,ev]

def dual {n} (i : Vertex n) : Part n := Fin.cases (fun _ => -1) (fun j => Pi.single j 1) i
theorem dual_eval {n} (i j : Vertex n) : ev (dual i) j=(if i=j then 1 else 0)-frac n := by
  cases i using Fin.cases with
  | zero =>
    have b : (n:ℝ)*frac n=1-frac n := by linarith [frac_mul n]
    cases j using Fin.cases with
    | zero => simp [dual,ev_base,corner,b]
    | succ l => simp [dual,ev_base,corner,b,mul_ite,Fin.succ_inj]; ring
  | succ k =>
    rw [ev_base]
    have e : (∑ l : Fin n,(Pi.single k (1:ℝ) : Part n) l*corner j l)=corner j k := by
      rw [sum_eq_single k]
      · simp
      · intro l _ ne; simp [Pi.single_eq_of_ne ne]
      · simp
    change (∑ l : Fin n,(Pi.single k (1:ℝ) : Part n) l*corner j l)-(∑ l : Fin n,(Pi.single k (1:ℝ) : Part n) l)*frac n=_
    rw [e]; simp [corner,Pi.single_apply,eq_comm]

theorem dual_witness {n} {v : Part n} (nv : v≠0) : ∃ j : Vertex n,0<∑ k,dual j k*v k := by
  by_cases h : ∃ k,0<v k
  · obtain ⟨k,h⟩ := h; refine ⟨k.succ,?_⟩; simpa [dual,Pi.single_apply,ite_mul] using h
  · push_neg at h
    have s : ∑ k,v k<0 := lt_of_le_of_ne (Finset.sum_nonpos fun i _ => h i) (fun z => nv (funext fun i =>
      (sum_eq_zero_iff_of_nonpos (fun j _ => h j)).mp z i (mem_univ i)))
    refine ⟨0,?_⟩; simpa [dual,Finset.sum_neg_distrib] using s

theorem vertex_nonzero {n : ℕ} (hn : 0<n) (i : Vertex n) : vertex i≠0 := by
  have ht : frac n < 1 := by unfold frac; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1<n+1))
  intro e
  have k : Fin n := ⟨0,hn⟩
  have v := congrFun e k
  by_cases h : i=k.succ
  · simp [vertex,corner,h] at v; linarith
  · simp [vertex,corner,h,(frac_pos n).ne'] at v

end EvenSimplexMedian
end

section
namespace EvenSimplexMedian
open Finset
def positives {q : ℕ} (t : Fin q → ℝ) := univ.filter (fun i => 0<t i)
def zeros {q : ℕ} (t : Fin q → ℝ) := univ.filter (fun i => t i=0)
def negatives {q : ℕ} (t : Fin q → ℝ) := univ.filter (fun i => t i<0)
def gridPos {q : ℕ} (t s : Fin q → ℝ) := univ.filter (fun ij : Fin q × Fin q => 0<t ij.1+s ij.2)

theorem nonzero_centered {q : ℕ} {t : Fin q → ℝ} (cent : ∑ i,t i=0) (nz : t≠0) :
    (positives t).Nonempty ∧ (negatives t).Nonempty := by
  constructor
  · by_contra! h
    have all (i) : t i≤0 := by
      by_contra! g
      have m : i∈positives t := by simp [positives,g]
      exact notMem_empty i (h ▸ m)
    exact nz (funext fun i => (sum_eq_zero_iff_of_nonpos (fun j _ => all j)).mp cent i (mem_univ i))
  · by_contra! h
    have all (i) : 0≤t i := by
      by_contra! g
      have m : i∈negatives t := by simp [negatives,g]
      exact notMem_empty i (h ▸ m)
    exact nz (funext fun i => (sum_eq_zero_iff_of_nonneg (fun j _ => all j)).mp cent i (mem_univ i))

theorem counts_total {q : ℕ} (t : Fin q → ℝ) : (positives t).card+(zeros t).card+(negatives t).card=q := by
  have dp : Disjoint (positives t) (zeros t) := disjoint_left.mpr fun i h e => by simp [positives] at h; simp [zeros] at e; linarith
  have dn : Disjoint (positives t ∪ zeros t) (negatives t) := by
    apply disjoint_left.mpr
    intro i h e; simp [positives,zeros] at h; simp [negatives] at e; rcases h with h|h <;> linarith
  rw [←card_union_of_disjoint dp,←card_union_of_disjoint dn]
  have e : positives t ∪ zeros t ∪ negatives t=univ := by
    ext i; simp [positives,zeros,negatives]; rcases lt_trichotomy (t i) 0 with h|h|h <;> tauto
  simp [e]

theorem grid_subsets {q : ℕ} (t s : Fin q → ℝ) :
    (positives t).card*(positives s).card+(positives t).card*(zeros s).card+(zeros t).card*(positives s).card
      ≤(gridPos t s).card := by
  let A := positives t ×ˢ positives s
  let B := positives t ×ˢ zeros s
  let C := zeros t ×ˢ positives s
  have d1 : Disjoint A B := by
    apply disjoint_left.mpr
    rintro ⟨i,j⟩ h e; simp [A,positives] at h; simp [B,positives,zeros] at e; linarith [h.2,e.2]
  have d2 : Disjoint (A ∪ B) C := by
    apply disjoint_left.mpr
    rintro ⟨i,j⟩ h e; simp [A,B,positives,zeros] at h; simp [C,positives,zeros] at e
    rcases h with h|h <;> linarith [h.1,e.1]
  have sub : A ∪ B ∪ C⊆gridPos t s := by
    rintro ⟨i,j⟩ h; simp [gridPos]
    rcases mem_union.mp h with v|v
    · rcases mem_union.mp v with w|w
      · simp [A,positives] at w; linarith [w.1,w.2]
      · simp [B,positives,zeros] at w; linarith [w.1,w.2]
    · simp [C,positives,zeros] at v; linarith [v.1,v.2]
  have h := card_le_card sub
  rwa [card_union_of_disjoint d2,card_union_of_disjoint d1,card_product,card_product,card_product] at h

theorem discrepancy {q : ℕ} [NeZero q] (t s : Fin q → ℝ) (hq : 3≤q) (ct : ∑ i,t i=0) (cs : ∑ i,s i=0)
    (nt : t≠0) (ns : s≠0) : q+2≤(positives t).card+(positives s).card+(gridPos t s).card := by
  obtain ⟨pt,mt⟩ := nonzero_centered ct nt
  obtain ⟨ps,_⟩ := nonzero_centered cs ns
  have ep := pt.card_pos
  have en := mt.card_pos
  have es := ps.card_pos
  by_cases h : ∃ c : Fin q, ∀ i,t i+s (i+c)=0
  · obtain ⟨c,h⟩ := h
    have pc : (negatives t).card=(positives s).card := by
      apply card_bijective (fun i : Fin q => i+c) (Equiv.addRight c).bijective
      intro i; simp [negatives,positives]; specialize h i; constructor <;> intro z <;> linarith
    have zc : (zeros t).card=(zeros s).card := by
      apply card_bijective (fun i : Fin q => i+c) (Equiv.addRight c).bijective
      intro i; simp [zeros]; specialize h i; constructor <;> intro z <;> linarith
    have g := grid_subsets t s
    rw [←pc,←zc] at g
    rw [←pc]
    have total := counts_total t
    have pn := Nat.mul_le_mul ep en
    have pz := Nat.mul_le_mul_right (zeros t).card ep
    have nz := Nat.mul_le_mul_left (zeros t).card en
    by_cases z : (zeros t).card=0
    · rw [z] at g total
      simp only [Nat.zero_mul,Nat.mul_zero,Nat.add_zero,Nat.zero_add] at g total
      by_cases p : (positives t).card=1
      · rw [p,Nat.one_mul] at g; omega
      · have hpp : 2≤(positives t).card := by omega
        have prod2 : 2≤(positives t).card*(negatives t).card := by simpa only [Nat.mul_one] using Nat.mul_le_mul hpp en
        omega
    · omega
  · push_neg at h
    have each (c : Fin q) : ∃ i,0<t i+s (i+c) := by
      obtain ⟨l,hn⟩ := h c
      have z : ∑ i,(t i+s (i+c))=0 := by
        rw [Finset.sum_add_distrib,ct,zero_add]
        exact (Equiv.sum_comp (Equiv.addRight c) s).trans cs
      have n : (fun i => t i+s (i+c))≠0 := fun e => hn (congrFun e l)
      obtain ⟨i,hi⟩ := (nonzero_centered z n).1
      exact ⟨i,by simpa [positives] using hi⟩
    choose i hi using each
    have g := card_le_card_of_injOn (s:=Finset.univ) (t:=gridPos t s) (fun c => (i c,i c+c))
      (fun c _ => by simp [gridPos,hi]) (by intro c _ e _ eq; have a := congrArg Prod.fst eq; have b := congrArg Prod.snd eq; simp only at a b; rwa [a,add_right_inj] at b)
    simp only [card_univ,Fintype.card_fin] at g
    omega

end EvenSimplexMedian
end

section
namespace EvenSimplexMedian
open Set Filter Metric Finset
open scoped Topology

def num {ι : Type*} [Fintype ι] (p : ι → Prop) : ℕ := by classical exact (univ.filter p).card
theorem num_mono {ι : Type*} [Fintype ι] {p q : ι→Prop} (h : ∀ i,p i→q i) : num p≤num q := by
  classical
  apply Finset.card_le_card; intro i hi
  exact mem_filter.mpr ⟨mem_univ _,h i (mem_filter.mp hi).2⟩
theorem num_split {n} (p : Label n→Prop) : num p=num (fun i => p (A i))+num (fun j => p (B j))+num (fun ij => p (G ij)) := by
  classical
  have counts {ι : Type} [Fintype ι] (P : ι→Prop) : num P=∑ i,if P i then 1 else 0 := by
    exact Finset.card_filter P univ
  rw [counts p,counts (fun i => p (A i)),counts (fun j => p (B j)),counts (fun ij => p (G ij))]
  simp only [Fintype.sum_sum_type,A,B,G,Nat.add_assoc]
  congr 1
theorem one_le_num {ι : Type*} [Fintype ι] {p : ι→Prop} (h : ∃ i,p i) : 1≤num p := by
  obtain ⟨i,h⟩ := h
  classical
  exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩

def cap {n} (s : Config n) (x u : Point n) := num (fun i => pairing u x≤pairing u (s i))
def depth {n} (s : Config n) (x : Point n) := sInf {k : ℕ | ∃ u : Point n,u≠0 ∧ k=cap s x u}
def strict {n ι} [Fintype ι] (s : Config n) (u : Point n) (tag : ι → Label n) := num (fun i => 0<pairing u (s (tag i)))
def weak {n ι} [Fintype ι] (s : Config n) (u : Point n) (tag : ι → Label n) := num (fun i => 0≤pairing u (s (tag i)))
theorem strict_le {n ι} [Fintype ι] (s : Config n) (u : Point n) (tag : ι → Label n) : strict s u tag≤weak s u tag := num_mono (fun _ h => h.le)
theorem cap_zero {n} (s : Config n) (u : Point n) : cap s 0 u=weak s u A+weak s u B+weak s u G := by
  unfold cap; simp only [pairing,dotProduct_zero]; exact num_split _

def good {n} (s : Config n) (u : Point n) := n+3≤strict s u A+strict s u B+strict s u G ∨
  n+2≤strict s u B+strict s u G ∨ n+2≤strict s u A+strict s u G

theorem ref_good {n} (hn : 2≤n) (u : Point n) (nz : u≠0) : good (refCloud n) u := by
  let t := ev (fun k => u (.inl k))
  let s := ev (fun k => u (.inr k))
  have ct := ev_sum (fun k => u (.inl k))
  have cs := ev_sum (fun k => u (.inr k))
  have counts : strict (refCloud n) u A=(positives t).card ∧ strict (refCloud n) u B=(positives s).card ∧
      strict (refCloud n) u G=(gridPos t s).card := by
    simp only [strict,num,eval_A,eval_B,eval_G,positives,gridPos,t,s,and_self]
  rcases counts with ⟨aa,bb,gg⟩
  unfold good; rw [aa,bb,gg]
  by_cases ht : t=0
  · have ns : s≠0 := by
      intro hs
      apply nz; funext i
      cases i with
      | inl k =>
        have ze : (fun j => u (.inl j))=0 := by by_contra v; exact ev_ne v ht
        exact congrFun ze k
      | inr k =>
        have ze : (fun j => u (.inr j))=0 := by by_contra v; exact ev_ne v hs
        exact congrFun ze k
    obtain ⟨j,hj⟩ := (nonzero_centered cs ns).1
    have hpos : 0<s j := by simpa [positives] using hj
    have hcard := (Finset.card_le_card_of_injOn (s:=univ) (t:=gridPos t s) (fun i => (i,j))
      (fun i _ => by simp [gridPos,ht,hpos]) (fun _ _ _ _ e => congrArg Prod.fst e))
    simp at hcard
    have hh := Finset.card_pos.mpr (show (positives s).Nonempty from ⟨_,hj⟩)
    exact Or.inr (Or.inl (by omega))
  · by_cases hs : s=0
    · obtain ⟨i,hi⟩ := (nonzero_centered ct ht).1
      have hpos : 0<t i := by simpa [positives] using hi
      have hcard := (Finset.card_le_card_of_injOn (s:=univ) (t:=gridPos t s) (fun j => (i,j))
        (fun j _ => by simp [gridPos,hs,hpos]) (fun _ _ _ _ e => congrArg Prod.snd e))
      simp at hcard
      have hh := Finset.card_pos.mpr (show (positives t).Nonempty from ⟨_,hi⟩)
      exact Or.inr (Or.inr (by omega))
    · exact Or.inl (discrepancy t s (by omega) ct cs ht hs)

theorem strict_persists {n ι} [Fintype ι] (tag : ι → Label n) (s : Config n) (u : Point n) :
    ∀ᶠ p : Config n × Point n in 𝓝 (s,u),strict s u tag≤strict p.1 p.2 tag := by
  have all (i : ι) : ∀ᶠ p : Config n × Point n in 𝓝 (s,u),0<pairing u (s (tag i)) → 0<pairing p.2 (p.1 (tag i)) := by
    by_cases h : 0<pairing u (s (tag i))
    · have c : Continuous (fun p : Config n × Point n => pairing p.2 (p.1 (tag i))) := by unfold pairing dotProduct; fun_prop
      filter_upwards [c.continuousAt.eventually (lt_mem_nhds h)] with p hp using fun _ => hp
    · exact .of_forall fun _ hp => False.elim (h hp)
  filter_upwards [Filter.eventually_all.mpr all] with p hp
  exact num_mono hp

theorem uniform_good {n} (hn : 2≤n) : ∀ᶠ s in 𝓝 (refCloud n),∀ u ∈ sphere (0 : Point n) 1,good s u := by
  apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
  intro u hu
  have nz : u≠0 := by rintro rfl; simp at hu
  filter_upwards [strict_persists A (refCloud n) u,strict_persists B (refCloud n) u,strict_persists G (refCloud n) u] with p aa bb gg
  have h := ref_good hn u nz; unfold good at *; omega

theorem pair_smul {n} (a : ℝ) (u x : Point n) : pairing (a • u) x=a*pairing u x := by simp only [pairing,smul_dotProduct,smul_eq_mul]
theorem symmetry_count {n} {u : Point n} (nz : u≠0) (s : Config n) (x : Point n) :
    cap s x (‖u‖⁻¹ • u)=cap s x u := by unfold cap; simp only [pair_smul,mul_le_mul_iff_right₀ (inv_pos.mpr (norm_pos_iff.mpr nz))]
theorem normalized_sphere {n} {u : Point n} (nz : u≠0) : (‖u‖⁻¹ • u)∈sphere (0 : Point n) 1 := by
  have h := norm_pos_iff.mpr nz; simp [mem_sphere,dist_zero_right,norm_smul,abs_of_pos h,h.ne']

theorem lower_from_good {n} (s : Config n) (h : ∀ u ∈ sphere (0 : Point n) 1,good s u)
    (hitA : ∀ u : Point n,∃ i,0≤pairing u (s (A i))) (hitB : ∀ u : Point n,∃ i,0≤pairing u (s (B i))) :
    ∀ u : Point n,u≠0 → n+3≤cap s 0 u := by
  intro u nz
  let v := ‖u‖⁻¹ • u
  have g := h v (normalized_sphere nz)
  have a := strict_le s v A; have b := strict_le s v B; have c := strict_le s v G
  have wa : 1≤weak s v A := one_le_num (hitA _)
  have wb : 1≤weak s v B := one_le_num (hitB _)
  rw [←symmetry_count nz,cap_zero]
  change n+3≤weak s v A+weak s v B+weak s v G
  unfold good at g; omega

end EvenSimplexMedian
end

section
namespace EvenSimplexMedian
open Set Matrix Filter
open scoped Topology Matrix

abbrev Mat (n : ℕ) := Matrix (Dim n) (Dim n) ℝ
def matrix {n} (s : Config n) : Mat n := Matrix.of fun i j => Sum.elim
  (fun k => s (A k.succ) i-s (A 0) i) (fun k => s (B k.succ) i-s (B 0) i) j
def coord {n} (s : Config n) (x : Point n) := (matrix s)⁻¹ *ᵥ (x-s (A 0))
def offset {n} (s : Config n) := coord s (s (B 0))
def proj {n} (z : Point n) := glue (fun k => z (.inl k)) 0
def affine {n} (s : Config n) (x : Point n) := coord s x-proj (offset s)
def transform {n} (s : Config n) : Config n := fun i => affine s (s i)
def cross {n} (s : Config n) := matrix s *ᵥ proj (offset s) + s (A 0)

theorem matrix_ref (n : ℕ) : matrix (refCloud n)=1 := by
  ext i j; cases i <;> cases j <;> simp [matrix,refCloud,A,B,glue,vertex,corner,Matrix.one_apply,eq_comm]
theorem offset_ref (n : ℕ) : offset (refCloud n)=glue (fun _ => frac n) (fun _ => -frac n) := by
  rw [offset,coord,matrix_ref,inv_one,one_mulVec]
  funext j; cases j <;> simp [refCloud,A,B,glue,vertex,corner]
theorem affine_ref {n} (x : Point n) : affine (refCloud n) x=x := by
  rw [affine,coord,matrix_ref,inv_one,one_mulVec,offset_ref]
  funext j; cases j <;> simp [proj,refCloud,A,glue,vertex,corner]
theorem matrix_cont {n : ℕ} : Continuous (matrix (n:=n)) := by
  apply continuous_matrix; intro i j
  cases j <;> unfold matrix <;> simp <;> fun_prop
theorem coord_cont {n} {f : Config n → Point n} (hf : ContinuousAt f (refCloud n)) :
    ContinuousAt (fun s => coord s (f s)) (refCloud n) := by
  have hi : ContinuousAt (fun s : Config n => (matrix s)⁻¹) (refCloud n) := by
    apply (continuousAt_matrix_inv _ ?_).comp matrix_cont.continuousAt
    rw [matrix_ref,det_one,Ring.inverse_eq_inv']; exact continuousAt_inv₀ one_ne_zero
  have hm : Continuous (fun p : Mat n × Point n => p.1 *ᵥ p.2) := continuous_fst.matrix_mulVec continuous_snd
  exact hm.continuousAt.comp (hi.prodMk (hf.sub (continuous_apply (A 0)).continuousAt))
theorem offset_cont (n : ℕ) : ContinuousAt (offset (n:=n)) (refCloud n) := coord_cont (continuous_apply _).continuousAt
theorem transform_cont (n : ℕ) : Tendsto transform (𝓝 (refCloud n)) (𝓝 (refCloud n)) := by
  have c : ContinuousAt (transform (n:=n)) (refCloud n) := by
    apply continuousAt_pi.mpr; intro i
    apply (coord_cont (continuous_apply i).continuousAt).sub
    apply continuousAt_pi.mpr; intro j
    cases j with
    | inl k =>
      change ContinuousAt (fun s : Config n => offset s (.inl k)) _
      exact (continuous_apply _).continuousAt.comp (offset_cont n)
    | inr k => exact continuousAt_const
  have eq : transform (refCloud n)=refCloud n := funext fun i => affine_ref _
  simpa only [eq] using c.tendsto

theorem affine_zero {n} {s : Config n} (hs : IsUnit (matrix s).det) (x : Point n) : affine s x=0 ↔ x=cross s := by
  constructor
  · intro h
    have eq := sub_eq_zero.mp h
    have r := congrArg (fun z => matrix s *ᵥ z) eq
    change matrix s *ᵥ ((matrix s)⁻¹ *ᵥ (x-s (A 0)))=_ at r
    rw [mulVec_mulVec,mul_nonsing_inv _ hs,one_mulVec] at r
    exact sub_eq_iff_eq_add.mp r
  · rintro rfl; simp [cross,affine,coord,mulVec_mulVec,nonsing_inv_mul _ hs]

theorem affine_cap {n} (s : Config n) (x u : Point n) :
    cap (transform s) (affine s x) u=cap s x (u ᵥ* (matrix s)⁻¹) := by
  unfold cap
  apply congrArg num; funext i; apply propext
  simp [pairing,transform,affine,coord,dotProduct_sub,dotProduct_mulVec]
theorem affine_depth {n} (s : Config n) (hs : IsUnit (matrix s).det) (x : Point n) :
    depth (transform s) (affine s x)=depth s x := by
  unfold depth; congr 1; ext k; constructor
  · rintro ⟨v,nz,h⟩
    refine ⟨v ᵥ* (matrix s)⁻¹,?_,h.trans (affine_cap s _ _)⟩
    intro eq; apply nz
    have r := congrArg (fun w => w ᵥ* matrix s) eq
    simpa only [vecMul_vecMul,nonsing_inv_mul _ hs,vecMul_one,zero_vecMul] using r
  · rintro ⟨v,nz,h⟩
    have inv : (v ᵥ* matrix s) ᵥ* (matrix s)⁻¹=v := by rw [vecMul_vecMul,mul_nonsing_inv _ hs,vecMul_one]
    refine ⟨v ᵥ* matrix s,fun eq => nz (by rw [←inv,eq,zero_vecMul]),?_⟩
    rwa [affine_cap,inv]

theorem matrix_columnA {n} (s : Config n) (k : Fin n) : matrix s *ᵥ Pi.single (.inl k) 1 = s (A k.succ)-s (A 0) := by
  rw [mulVec_single_one]; rfl
theorem matrix_columnB {n} (s : Config n) (k : Fin n) : matrix s *ᵥ Pi.single (.inr k) 1 = s (B k.succ)-s (B 0) := by
  rw [mulVec_single_one]; rfl

def midpointA {n} (s : Config n) : Part n := fun k => offset s (.inl k)
def midpointB {n} (s : Config n) : Part n := fun k => -offset s (.inr k)

theorem transform_A {n} (s : Config n) (hs : IsUnit (matrix s).det) (i : Vertex n) :
    transform s (A i)=glue (corner i-midpointA s) 0 := by
  cases i using Fin.cases with
  | zero => funext j; cases j <;> simp [transform,affine,coord,proj,glue,corner,midpointA]
  | succ k =>
    change (matrix s)⁻¹ *ᵥ (s (A k.succ)-s (A 0))-proj (offset s)=_
    rw [←matrix_columnA,mulVec_mulVec,nonsing_inv_mul _ hs,one_mulVec]
    funext j; cases j <;> simp [proj,glue,corner,midpointA,Pi.single_apply,eq_comm]
theorem transform_B {n} (s : Config n) (hs : IsUnit (matrix s).det) (i : Vertex n) :
    transform s (B i)=glue 0 (corner i-midpointB s) := by
  cases i using Fin.cases with
  | zero => change offset s-proj (offset s)=_; funext j; cases j <;> simp [proj,glue,corner,midpointB]
  | succ k =>
    change (matrix s)⁻¹ *ᵥ (s (B k.succ)-s (A 0))-proj (offset s)=_
    rw [show s (B k.succ)-s (A 0)=(s (B k.succ)-s (B 0))+(s (B 0)-s (A 0)) by abel,
      ←matrix_columnB,mulVec_add,mulVec_mulVec,nonsing_inv_mul _ hs,one_mulVec]
    change Pi.single (.inr k) 1+offset s-proj (offset s)=_
    funext j; cases j <;> simp [proj,glue,corner,midpointB,Pi.single_apply,eq_comm]

end EvenSimplexMedian
end

section
namespace EvenSimplexMedian
open Set Filter Finset
open scoped Topology

def leftDir {n} (i : Vertex n) := glue (dual i) 0
def rightDir {n} (i : Vertex n) := glue 0 (dual i)
def tilt {n} : Point n := glue ((frac n/2) • dual 0) (dual 0)

theorem ev_smul {n : ℕ} (a : ℝ) (w : Part n) (i : Vertex n) : ev (a • w) i=a*ev w i := by
  simp [ev,Finset.mul_sum,mul_assoc]
theorem dual_at {n : ℕ} (j : Vertex n) (i : Vertex n) : ev (dual j) i≤1 := by
  rw [dual_eval]; split_ifs <;> linarith [frac_pos n]
theorem axis_neg {n : ℕ} (j i : Vertex n) (h : i≠j) : ev (dual j) i<0 := by simp [dual_eval,Ne.symm h,frac_pos]
theorem frac_lt_one {n : ℕ} (hn : 0<n) : frac n<1 := by unfold frac; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1<n+1))
theorem dual_notzero {n : ℕ} (hn : 0<n) (j : Vertex n) : dual j≠0 := by
  intro h; have e := dual_eval j j; rw [h,ev_zero,if_pos rfl] at e; linarith [frac_lt_one hn]
theorem left_nz {n : ℕ} (hn : 0<n) (j : Vertex n) : leftDir j≠0 := by
  intro h; apply dual_notzero hn j; funext k; exact congrFun h (.inl k)
theorem right_nz {n : ℕ} (hn : 0<n) (j : Vertex n) : rightDir j≠0 := by
  intro h; apply dual_notzero hn j; funext k; exact congrFun h (.inr k)
theorem tilt_nz {n : ℕ} (hn : 0<n) : tilt (n:=n)≠0 := by
  intro h; apply dual_notzero hn 0; funext k; exact congrFun h (.inr k)

def testNeg {n} (s : Config n) :=
    (∀ k i : Vertex n,i≠k → pairing (leftDir k) (s (A i))<0 ∧ pairing (rightDir k) (s (B i))<0) ∧
    (∀ k (ij : Vertex n × Vertex n),(ij.1≠k → pairing (leftDir k) (s (G ij))<0) ∧ (ij.2≠k → pairing (rightDir k) (s (G ij))<0)) ∧
    (∀ i : Vertex n,i≠0 → pairing tilt (s (A i))<0 ∧ pairing tilt (s (B i))<0) ∧
    ∀ ij : Vertex n × Vertex n, ij.2≠0 → pairing tilt (s (G ij))<0

theorem negatives_near (n : ℕ) : ∀ᶠ s in 𝓝 (refCloud n),testNeg s := by
  have neg (u : Point n) (i : Label n) {p : Prop} (h : p → pairing u (refCloud n i)<0) :
      ∀ᶠ s in 𝓝 (refCloud n),p → pairing u (s i)<0 := by
    by_cases v : p
    · have c : Continuous (fun s : Config n => pairing u (s i)) := by unfold pairing dotProduct; fun_prop
      filter_upwards [c.continuousAt.eventually (gt_mem_nhds (h v))] with s hs using fun _ => hs
    · exact .of_forall fun _ h => False.elim (v h)
  have aa (k i : Vertex n) := neg (leftDir k) (A i) (p:=i≠k) fun h => by simpa [eval_A,leftDir,glue] using axis_neg k i h
  have bb (k i : Vertex n) := neg (rightDir k) (B i) (p:=i≠k) fun h => by simpa [eval_B,rightDir,glue] using axis_neg k i h
  have ga (k : Vertex n) (ij : Vertex n × Vertex n) := neg (leftDir k) (G ij) (p:=ij.1≠k) fun h => by
    rw [eval_G]; change ev (dual k) ij.1+ev 0 ij.2<0
    simpa [ev_zero] using axis_neg k ij.1 h
  have gb (k : Vertex n) (ij : Vertex n × Vertex n) := neg (rightDir k) (G ij) (p:=ij.2≠k) fun h => by
    rw [eval_G]; change ev 0 ij.1+ev (dual k) ij.2<0
    simpa [ev_zero] using axis_neg k ij.2 h
  have ta (i : Vertex n) := neg tilt (A i) (p:=i≠0) fun h => by
    rw [eval_A]; change ev ((frac n/2) • dual 0) i<0
    simpa [ev_smul] using mul_neg_of_pos_of_neg (half_pos (frac_pos n)) (axis_neg 0 i h)
  have tb (i : Vertex n) := neg tilt (B i) (p:=i≠0) fun h => by simpa [eval_B,tilt,glue] using axis_neg 0 i h
  have tg (ij : Vertex n × Vertex n) := neg tilt (G ij) (p:=ij.2≠0) fun h => by
    rw [eval_G]
    change ev ((frac n/2) •dual 0) ij.1+ev (dual 0) ij.2<0
    rw [ev_smul,dual_eval (0 : Vertex n) ij.2,if_neg (Ne.symm h)]
    nlinarith [mul_le_mul_of_nonneg_left (dual_at (0 : Vertex n) ij.1) (half_pos (frac_pos n)).le,frac_pos n]
  filter_upwards [eventually_all.mpr (fun k => eventually_all.mpr (aa k)),eventually_all.mpr (fun k => eventually_all.mpr (bb k)),
    eventually_all.mpr (fun k => eventually_all.mpr (ga k)),eventually_all.mpr (fun k => eventually_all.mpr (gb k)),
    eventually_all.mpr ta,eventually_all.mpr tb,eventually_all.mpr tg] with s ha hb hga hgb hta htb htg
  exact ⟨fun k i h => ⟨ha k i h,hb k i h⟩,fun k ij => ⟨hga k ij,hgb k ij⟩,fun i h => ⟨hta i h,htb i h⟩,htg⟩

theorem num_single {n} (k : Vertex n) : num (fun i => i=k)=1 := by
  classical
  unfold num
  calc
    _ = ({k} : Finset (Vertex n)).card := by congr 1; ext i; simp
    _ = 1 := Finset.card_singleton _
theorem num_column {n} (k : Vertex n) : num (fun ij : Vertex n × Vertex n => ij.2=k)=n+1 := by
  classical
  unfold num
  calc
    _ = (Finset.univ.product ({k} : Finset (Vertex n)) : Finset (Vertex n × Vertex n)).card := by
      congr 1; ext ⟨i,j⟩; simp only [Finset.mem_filter,Finset.mem_univ,Finset.product_eq_sprod,Finset.mem_product,Finset.mem_singleton,true_and]
    _ = _ := by simp [Vertex]
theorem num_row {n} (k : Vertex n) : num (fun ij : Vertex n × Vertex n => ij.1=k)=n+1 := by
  classical
  unfold num
  calc
    _ = (({k} : Finset (Vertex n)).product Finset.univ : Finset (Vertex n × Vertex n)).card := by
      congr 1; ext ⟨i,j⟩; simp only [Finset.mem_filter,Finset.mem_univ,Finset.product_eq_sprod,Finset.mem_product,Finset.mem_singleton,true_and,and_true]
    _ = _ := by simp [Vertex]

theorem pin {n} (s : Config n) (h : testNeg s) (planes : (∀ i k,pairing (leftDir k) (s (B i))=0) ∧
    (∀ i k,pairing (rightDir k) (s (A i))=0)) (hn : 0<n) :
    (∀ x : Point n,x≠0 → ∃ u : Point n,u≠0 ∧ cap s x u≤n+2) ∧ cap s 0 tilt≤n+3 := by
  classical
  obtain ⟨hnab,hng,ht,htg⟩ := h
  constructor
  · intro x nz
    by_cases ha : (fun k => x (.inl k))=0
    · have hb : (fun k => x (.inr k))≠0 := by intro q; apply nz; funext k; cases k with | inl l => exact congrFun ha l | inr l => exact congrFun q l
      obtain ⟨j,hj⟩ := dual_witness hb
      have pos : 0<pairing (rightDir j) x := by simpa [pairing,rightDir,glue,dotProduct,Fintype.sum_sum_type] using hj
      refine ⟨rightDir j,right_nz hn j,?_⟩
      unfold cap; rw [num_split]
      have a : num (fun i => pairing (rightDir j) x≤pairing (rightDir j) (s (A i)))=0 := by simp [num,planes.2,not_le_of_gt pos]
      have b := num_mono (p:=fun i => pairing (rightDir j) x≤pairing (rightDir j) (s (B i))) (q:=fun i => i=j)
        (fun i hi => by by_contra hn; linarith [(hnab j i hn).2])
      have g := num_mono (p:=fun ij => pairing (rightDir j) x≤pairing (rightDir j) (s (G ij))) (q:=fun ij => ij.2=j)
        (fun ij hi => by by_contra hn; linarith [(hng j ij).2 hn])
      rw [num_single] at b; rw [num_column] at g; omega
    · obtain ⟨j,hj⟩ := dual_witness ha
      have pos : 0<pairing (leftDir j) x := by simpa [pairing,leftDir,glue,dotProduct,Fintype.sum_sum_type] using hj
      refine ⟨leftDir j,left_nz hn j,?_⟩
      unfold cap; rw [num_split]
      have b : num (fun i => pairing (leftDir j) x≤pairing (leftDir j) (s (B i)))=0 := by simp [num,planes.1,not_le_of_gt pos]
      have a := num_mono (p:=fun i => pairing (leftDir j) x≤pairing (leftDir j) (s (A i))) (q:=fun i => i=j)
        (fun i hi => by by_contra hn; linarith [(hnab j i hn).1])
      have g := num_mono (p:=fun ij => pairing (leftDir j) x≤pairing (leftDir j) (s (G ij))) (q:=fun ij => ij.1=j)
        (fun ij hi => by by_contra hn; linarith [(hng j ij).1 hn])
      rw [num_single] at a; rw [num_row] at g; omega
  · rw [cap_zero]; unfold weak
    have a := num_mono (p:=fun i => 0≤pairing tilt (s (A i))) (q:=fun i => i=0) (fun i hi => by by_contra hn; linarith [(ht i hn).1])
    have b := num_mono (p:=fun i => 0≤pairing tilt (s (B i))) (q:=fun i => i=0) (fun i hi => by by_contra hn; linarith [(ht i hn).2])
    have g := num_mono (p:=fun ij => 0≤pairing tilt (s (G ij))) (q:=fun ij => ij.2=0) (fun ij hi => by by_contra hn; linarith [htg ij hn])
    rw [num_single] at a b; rw [num_column] at g; omega

end EvenSimplexMedian
end

section
namespace EvenSimplexMedian
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ContDiff

/-- Every selection of an anchor and 2n other distinct observations gives an
invertible matrix of edge vectors, equivalently an affinely independent simplex. -/
def minor {n} (e : Option (Dim n) ↪ Label n) (s : Config n) : ℝ :=
  (Matrix.of fun j k => s (e (some k)) j-s (e none) j).det
def general {n} (s : Config n) := ∀ e : Option (Dim n) ↪ Label n,minor e s≠0

theorem minor_analytic {n} (e : Option (Dim n) ↪ Label n) (s : Config n) : AnalyticAt ℝ (minor e) s := by
  unfold minor
  simp only [Matrix.det_apply',Matrix.of_apply]
  apply Finset.analyticAt_fun_sum
  intro σ _
  apply analyticAt_const.mul
  apply Finset.analyticAt_fun_prod
  intro k _
  have coord (i : Label n) (j : Dim n) : AnalyticAt ℝ (fun s : Config n => s i j) s :=
    (((ContinuousLinearMap.proj j : Point n →L[ℝ] ℝ)).comp (ContinuousLinearMap.proj i : Config n →L[ℝ] Point n)).analyticAt s
  exact (coord _ _).sub (coord _ _)

theorem minor_witness {n} (e : Option (Dim n) ↪ Label n) : ∃ s,minor e s=1 := by
  let model : Option (Dim n) → Point n := Option.elim' 0 (fun k => Pi.single k 1)
  let s : Config n := Function.extend (e : Option (Dim n) → Label n) model (fun _ => 0)
  have h (i) : s (e i)=model i := e.injective.extend_apply _ _ _
  refine ⟨s,?_⟩
  have m : (Matrix.of fun j k => s (e (some k)) j-s (e none) j)=(1 : Matrix (Dim n) (Dim n) ℝ) := by
    ext j k; simp [h,model,Pi.single_apply,Matrix.one_apply,eq_comm]
  rw [minor,m,Matrix.det_one]

theorem minor_open {n} (e : Option (Dim n) ↪ Label n) : IsOpen {s | minor e s≠0} :=
  isOpen_ne_fun (continuous_iff_continuousAt.mpr fun s => (minor_analytic e s).continuousAt) continuous_const
theorem minor_dense {n} (e : Option (Dim n) ↪ Label n) : Dense {s | minor e s≠0} := by
  apply dense_iff_inter_open.mpr
  intro U op ne
  obtain ⟨x,hx⟩ := ne
  by_contra no
  have zero : minor e =ᶠ[𝓝 x] 0 := by
    filter_upwards [op.mem_nhds hx] with y hy
    by_contra nz
    exact no ⟨y,hy,nz⟩
  have an : AnalyticOnNhd ℝ (minor e) univ := fun s _ => minor_analytic e s
  obtain ⟨w,hw⟩ := minor_witness e
  have van := an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ x) zero (mem_univ w)
  change minor e w=0 at van; linarith

theorem general_dense_open (n : ℕ) : Dense {s : Config n | general s} ∧ IsOpen {s : Config n | general s} := by
  classical
  rw [show {s : Config n | general s}=⋂ e : Option (Dim n) ↪ Label n,{s | minor e s≠0} by ext s; simp [general]]
  exact ⟨dense_iInter_of_isOpen minor_open minor_dense,isOpen_iInter_of_finite minor_open⟩

def gaussian (n : ℕ) : Measure (Config n) := Measure.pi (fun _ : Label n => Measure.pi (fun _ : Dim n => gaussianReal 0 1))
theorem gaussian_open {n} {U : Set (Config n)} (op : IsOpen U) (ne : U.Nonempty) : 0<gaussian n U := by
  haveI : (gaussianReal 0 1).IsOpenPosMeasure := by
    constructor; intro V hv hn h
    exact hv.measure_ne_zero volume hn ((gaussianReal_absolutelyContinuous' 0 one_ne_zero) h)
  haveI : (Measure.pi fun _ : Dim n => gaussianReal 0 1).IsOpenPosMeasure := Measure.pi.isOpenPosMeasure _
  haveI : (gaussian n).IsOpenPosMeasure := Measure.pi.isOpenPosMeasure _
  exact op.measure_pos _ ne

end EvenSimplexMedian
end

section
namespace EvenSimplexMedian
open Set Filter Matrix MeasureTheory
open scoped Topology Matrix

def interior {n} (p : Part n) := (∀ k,0≤p k) ∧ (∑ k,p k)<1

theorem simplex_hit {n} (p : Part n) (hp : interior p) (w : Part n) :
    ∃ i : Vertex n,0≤∑ k,w k*(corner i k-p k) := by
  by_contra! fail
  let t := ∑ k,w k*p k
  have h0 := fail 0
  have ht : 0<t := by simpa [t,corner,Finset.sum_neg_distrib] using h0
  have less (k : Fin n) : w k<t := by
    have hb := fail k.succ
    simpa [t,mul_sub,Finset.sum_sub_distrib,corner,mul_ite,Fin.succ_inj,sub_neg] using hb
  have bound : t≤t*(∑ k,p k) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (less k).le (hp.1 k)
  linarith [mul_lt_mul_of_pos_left hp.2 ht]

theorem interior_eventually (n : ℕ) : ∀ᶠ s in 𝓝 (refCloud n),interior (midpointA s) ∧ interior (midpointB s) := by
  have one {p : Config n → Part n} (pc : ContinuousAt p (refCloud n)) (val : ∀ k,p (refCloud n) k=frac n) :
      ∀ᶠ s in 𝓝 (refCloud n),interior (p s) := by
    have c (k : Fin n) := (continuous_apply k).continuousAt.comp pc
    have pos (k : Fin n) : 0<p (refCloud n) k := val k ▸ frac_pos n
    have b : (∑ k,p (refCloud n) k)<1 := by
      simp only [val,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      linarith [frac_mul n,frac_pos n]
    have sc : ContinuousAt (fun s => ∑ k,p s k) (refCloud n) := (continuous_finsetSum _ (fun k _ => continuous_apply k)).continuousAt.comp pc
    filter_upwards [eventually_all.mpr (fun k => (c k).eventually (lt_mem_nhds (pos k))),sc.eventually (gt_mem_nhds b)] with s h q
    exact ⟨fun k => (h k).le,q⟩
  have a : ContinuousAt (midpointA (n:=n)) (refCloud n) := continuousAt_pi.mpr fun k => (continuous_apply _).continuousAt.comp (offset_cont n)
  have b : ContinuousAt (midpointB (n:=n)) (refCloud n) := continuousAt_pi.mpr fun k => ((continuous_apply _).continuousAt.comp (offset_cont n)).neg
  exact (one a (fun k => by simp [midpointA,offset_ref,glue])).and (one b (fun k => by simp [midpointB,offset_ref,glue]))

theorem affine_hits {n} (s : Config n) (hs : IsUnit (matrix s).det) (ha : interior (midpointA s)) (hb : interior (midpointB s)) :
    (∀ u : Point n,∃ i,0≤pairing u (transform s (A i))) ∧ (∀ u : Point n,∃ i,0≤pairing u (transform s (B i))) := by
  constructor
  · intro u; obtain ⟨i,h⟩ := simplex_hit _ ha (fun k => u (.inl k))
    exact ⟨i,by simpa [transform_A s hs,pairing_glue] using h⟩
  · intro u; obtain ⟨i,h⟩ := simplex_hit _ hb (fun k => u (.inr k))
    exact ⟨i,by simpa [transform_B s hs,pairing_glue] using h⟩

theorem affine_planes {n} (s : Config n) (hs : IsUnit (matrix s).det) :
    (∀ i k,pairing (leftDir k) (transform s (B i))=0) ∧ (∀ i k,pairing (rightDir k) (transform s (A i))=0) := by
  constructor
  · intro i k; rw [transform_B s hs,pairing_glue]; simp [leftDir,glue]
  · intro i k; rw [transform_A s hs,pairing_glue]; simp [rightDir,glue]

theorem ref_away {n} (hn : 0<n) (i : Label n) : refCloud n i≠0 := by
  rcases i with a|b|g
  · intro eq; apply vertex_nonzero hn a; funext k; exact congrFun eq (.inl k)
  · intro eq; apply vertex_nonzero hn b; funext k; exact congrFun eq (.inr k)
  · intro eq; apply vertex_nonzero hn g.1; funext k; exact congrFun eq (.inl k)

def uniqueMedian {n} (s : Config n) := ∃ x : Point n,depth s x=n+3 ∧ (∀ i,s i≠x) ∧ ∀ y,y≠x → depth s y<depth s x

theorem median_near (n : ℕ) (hn : 2≤n) : ∀ᶠ s in 𝓝 (refCloud n),uniqueMedian s := by
  have rp : 0<n := by omega
  have near := transform_cont n
  have inv : ∀ᶠ s in 𝓝 (refCloud n),IsUnit (matrix s).det := by
    have b : (matrix (refCloud n)).det≠(0:ℝ) := by simp [matrix_ref]
    filter_upwards [matrix_cont.matrix_det.continuousAt.eventually_ne b] with s h using isUnit_iff_ne_zero.mpr h
  have away (i : Label n) : ∀ᶠ s in 𝓝 (refCloud n),transform s i≠0 := near.eventually ((continuous_apply i).continuousAt.eventually_ne (ref_away rp i))
  filter_upwards [near.eventually (uniform_good hn),near.eventually (negatives_near n),inv,interior_eventually n,eventually_all.mpr away]
    with s lo hi hs interior far
  obtain ⟨hA,hB⟩ := affine_hits s hs interior.1 interior.2
  have low := lower_from_good _ lo hA hB
  obtain ⟨off,up⟩ := pin _ hi (affine_planes s hs) rp
  have exactdepth : depth (transform s) 0=n+3 := by
    apply le_antisymm
    · exact (Nat.sInf_le (s:={k : ℕ | ∃ u : Point n,u≠0 ∧ k=cap (transform s) 0 u}) ⟨tilt,tilt_nz rp,rfl⟩).trans up
    · apply le_csInf (s:={k : ℕ | ∃ u : Point n,u≠0 ∧ k=cap (transform s) 0 u}) ⟨_,tilt,tilt_nz rp,rfl⟩
      rintro k ⟨u,nz,rfl⟩; exact low u nz
  have zero := (affine_zero hs (cross s)).mpr rfl
  have atCross : depth s (cross s)=n+3 := by rw [←affine_depth s hs,zero,exactdepth]
  refine ⟨cross s,atCross,fun i e => far i ((affine_zero hs _).mpr e),?_⟩
  intro y hy
  obtain ⟨u,nz,cut⟩ := off (affine s y) (fun e => hy ((affine_zero hs y).mp e))
  rw [atCross,←affine_depth s hs]
  exact Nat.lt_succ_of_le ((Nat.sInf_le (s:={k : ℕ | ∃ u : Point n,u≠0 ∧ k=cap (transform s) (affine s y) u}) ⟨u,nz,rfl⟩).trans cut)

/-- Dimension is 2n. With q = n+1 vertex labels in each simplex, exactly q(q+2)
observations form the sample. Its unique median has depth count q+2. The open set consists entirely of
samples in affine general position and has positive independent Gaussian mass. -/
theorem even_dimensional_unique_median (n : ℕ) (hn : 2≤n) :
    Fintype.card (Dim n)=2*n ∧ Fintype.card (Label n)=(n+1)*(n+3) ∧
    ∃ U : Set (Config n),IsOpen U ∧ U.Nonempty ∧ 0<gaussian n U ∧ ∀ s ∈ U,general s ∧ uniqueMedian s := by
  obtain ⟨V,sub,op,mem⟩ := mem_nhds_iff.mp (median_near n hn)
  obtain ⟨de,go⟩ := general_dense_open n
  have no := de.inter_open_nonempty V op ⟨_,mem⟩
  refine ⟨by simp; omega,by simp [Label,Vertex]; ring, V ∩ {s | general s},op.inter go,no,gaussian_open (op.inter go) no,fun s h => ⟨h.2,sub h.1⟩⟩

def fractionDepth {n} (s : Config n) (x : Point n) := (depth s x : ℝ)/(Fintype.card (Label n))

/-- The four-dimensional instance has fifteen observations and exact normalized
depth 5/15, on a positive-probability open set entirely in affine general position. -/
theorem fifteen_point_gaussian_medians :
    Fintype.card (Dim 2)=4 ∧ Fintype.card (Label 2)=15 ∧ ∃ U : Set (Config 2), IsOpen U ∧ U.Nonempty ∧
    0<gaussian 2 U ∧ ∀ s ∈ U,general s ∧ ∃ x : Point 2,fractionDepth s x=5/15 ∧
      (∀ i,s i≠x) ∧ ∀ y,y≠x → fractionDepth s y<fractionDepth s x := by
  obtain ⟨dimension,size,U,op,ne,pos,good⟩ := even_dimensional_unique_median 2 (by norm_num)
  change Fintype.card (Dim 2) = 4 at dimension
  change Fintype.card (Label 2) = 15 at size
  refine ⟨dimension,size,U,op,ne,pos,fun s m => ?_⟩
  obtain ⟨gp,x,depth,away,smaller⟩ := good s m
  refine ⟨gp,x,by norm_num [fractionDepth,depth,size],away,fun y hy => ?_⟩
  unfold fractionDepth; rw [size]
  exact div_lt_div_of_pos_right (by exact_mod_cast smaller y hy) (by norm_num)

end EvenSimplexMedian
end
