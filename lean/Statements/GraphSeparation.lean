module

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Sort

@[expose] public section
namespace WideGraph
noncomputable section
open Finset Set MvPolynomial MeasureTheory
open scoped ENNReal

def hinge (u t : ℝ) := max (u-t) 0
def moment {m} (x : Fin m→ℝ) (t : ℝ) := ∑k,hinge (x k) t
def gap (v t s : ℝ) := hinge v t-hinge v s

theorem gap_bounds {t s v : ℝ} (le : t≤s) : 0≤gap v t s ∧ gap v t s≤s-t := by
  unfold gap hinge; rcases le_total v t with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_right (sub_nonpos.mpr (h.trans le))]; constructor <;> linarith
  · rw [max_eq_left (sub_nonneg.mpr h)]
    rcases le_total v s with q|q
    · rw [max_eq_right (sub_nonpos.mpr q)]; constructor <;> linarith
    · rw [max_eq_left (sub_nonneg.mpr q)]; constructor <;> linarith

theorem quantile_le {m} (x y : Fin m→ℝ) (hx : Monotone x) (hy : Monotone y) (i : Fin m)
    (ord : x i≤y i) :
    y i-x i≤(moment y (x i)-moment x (x i))-(moment y (y i)-moment x (y i)) := by
  let t := x i
  let s := y i
  have xupper (k : Fin m) : gap (x k) t s ≤ if i<k then s-t else 0 := by
    by_cases h : i<k
    · simpa [h] using (gap_bounds (v:=x k) ord).2
    · have kt : x k≤t := hx (le_of_not_gt h)
      simp [h,gap,hinge,max_eq_right (sub_nonpos.mpr kt),max_eq_right (sub_nonpos.mpr (kt.trans ord))]
  have ylower (k : Fin m) : (if i≤k then s-t else 0) ≤ gap (y k) t s := by
    by_cases h : i≤k
    · have sk : s≤y k := hy h
      have tk : t≤y k := le_trans (show t≤s from ord) sk
      rw [if_pos h]; unfold gap hinge; rw [max_eq_left (sub_nonneg.mpr tk),max_eq_left (sub_nonneg.mpr sk)]; linarith
    · simpa [h] using (gap_bounds (v:=y k) ord).1
  have pt (k : Fin m) :
      (if k=i then s-t else 0) ≤ gap (y k) t s-gap (x k) t s := by
    have xk := xupper k; have yk := ylower k
    rcases lt_trichotomy k i with lt|eq|gt
    · simp [lt.ne,not_le.mpr lt,not_lt.mpr lt.le] at *; linarith
    · subst k; simp at *; linarith
    · simp [gt.ne',gt.le,gt] at *; linarith
  have all := sum_le_sum (fun k (_ : k∈Finset.univ) => pt k)
  simp only [sum_ite_eq',Finset.mem_univ,ite_true,sum_sub_distrib,gap] at all
  unfold moment; dsimp [s,t] at all; linarith

theorem quantile_control {m} (x y : Fin m→ℝ) (hx : Monotone x) (hy : Monotone y)
    {B : ℝ} (xb : ∀i,|moment y (x i)-moment x (x i)|≤B)
    (yb : ∀i,|moment y (y i)-moment x (y i)|≤B) (i : Fin m) : |x i-y i|≤2*B := by
  obtain ⟨x₁,x₂⟩ := abs_le.mp (xb i); obtain ⟨y₁,y₂⟩ := abs_le.mp (yb i)
  rcases le_total (x i) (y i) with le|le
  · rw [abs_of_nonpos (sub_nonpos.mpr le)]; linarith [quantile_le x y hx hy i le]
  · rw [abs_of_nonneg (sub_nonneg.mpr le)]; linarith [quantile_le y x hy hx i le]

theorem moment_perm {m} (x : Fin m→ℝ) (π : Equiv.Perm (Fin m)) (t : ℝ) : moment (x ∘ π) t=moment x t :=
  Equiv.sum_comp π (fun k => hinge (x k) t)

/-- Matching sorted occurrences gives a bijection in the original indexing.
The bound uses only hinge evaluations at the locations themselves. -/
theorem hinge_assignment {m} (x y : Fin m→ℝ) {B : ℝ}
    (xb : ∀i,|moment y (x i)-moment x (x i)|≤B)
    (yb : ∀i,|moment y (y i)-moment x (y i)|≤B) :
    ∃π : Equiv.Perm (Fin m), ∀i,|x i-y (π i)|≤2*B := by
  let σ := Tuple.sort x; let τ := Tuple.sort y
  refine ⟨σ.symm.trans τ,?_⟩; intro i
  have est := quantile_control (x ∘ σ) (y ∘ τ) (Tuple.monotone_sort x) (Tuple.monotone_sort y)
    (B:=B) (fun j => by simpa [moment_perm] using xb (σ j))
    (fun j => by simpa [moment_perm] using yb (τ j)) (σ.symm i)
  simpa using est

structure Bag (n : ℕ) (V : Type*) where
  len : ℕ
  bound : len≤n
  get : Fin len→V

def empty {n} {V : Type*} : Bag n V := ⟨0,Nat.zero_le _,Fin.elim0⟩
def padded {n} {V : Type*} (X : Bag n V) (i : ℕ) : Option V :=
  if h:i<X.len then some (X.get ⟨i,h⟩) else none

def matchAt {n} {V : Type*} (cost : Option V→Option V→ℝ) (X Y : Bag n V) (k : ℕ) : ℝ :=
  (univ : Finset (Equiv.Perm (Fin k))).inf' univ_nonempty fun π =>
    ∑i : Fin k,cost (padded X i.val) (padded Y (π i).val)

def matching {n} {V : Type*} (cost : Option V→Option V→ℝ) (X Y : Bag n V) : ℝ := matchAt cost X Y (max X.len Y.len)

theorem matching_le {n} {V : Type*} {cost : Option V→Option V→ℝ} {X Y : Bag n V}
    (π : Equiv.Perm (Fin (max X.len Y.len))) :
    matching cost X Y ≤ ∑i : Fin (max X.len Y.len),cost (padded X i.val) (padded Y (π i).val) :=
  inf'_le _ (mem_univ π)

theorem matching_bounded {n} {V : Type*} {cost : Option V→Option V→ℝ} {C : ℝ} (c0 : 0≤C)
    (h : ∀i j,cost i j≤C) (X Y : Bag n V) : matching cost X Y ≤ n*C := by
  let k := max X.len Y.len
  calc
    _ ≤ _ := matching_le (cost:=cost) (X:=X) (Y:=Y) (Equiv.refl _)
    _ ≤ ∑_i : Fin k,C := sum_le_sum fun _ _ => h _ _
    _ = k*C := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast max_le X.bound Y.bound) c0

theorem matching_nonneg {n} {V : Type*} {cost : Option V→Option V→ℝ} (nn : ∀i j,0≤cost i j)
    (X Y : Bag n V) : 0≤matching cost X Y := by
  unfold matching matchAt; apply le_inf'; intro _ _; exact sum_nonneg fun _ _ => nn _ _

theorem matching_same {n k} {V : Type*} {cost : Option V→Option V→ℝ} (b : k≤n) (x y : Fin k→V)
    (π : Equiv.Perm (Fin k)) : matching cost ⟨k,b,x⟩ ⟨k,b,y⟩ ≤ ∑i,cost (some (x i)) (some (y (π i))) := by
  change matchAt cost _ _ (max k k)≤_; rw [max_self]; unfold matchAt
  apply le_trans (inf'_le _ (mem_univ π)); apply le_of_eq
  apply sum_congr rfl; intro i _; simp [padded]

abbrev Vec (d : ℕ) := Fin d→ℝ
def dot {d} (a x : Vec d) := ∑j,a j*x j
def len {d} (x : Vec d) := Real.sqrt (∑j,(x j)^2)
def direction {d} (x : Vec d) : Vec d := fun j => x j/len x

theorem len_sq {d} (x : Vec d) : (len x)^2=∑j,(x j)^2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
theorem coord_len {d} (x : Vec d) (j : Fin d) : |x j|≤len x := by
  have h : (x j)^2≤∑i,(x i)^2 := single_le_sum (fun (i : Fin d) _ => sq_nonneg (x i)) (mem_univ j)
  exact (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp (by change |x j|^2≤(len x)^2; rwa [sq_abs,len_sq])
theorem len_eq_zero {d} {x : Vec d} : len x=0 ↔ x=0 := by
  refine ⟨fun h => ?_,fun h => by simp [h,len]⟩; funext j
  have b := coord_len x j; rw [h] at b; exact abs_nonpos_iff.mp b
theorem direction_unit {d} {x : Vec d} (nz : x≠0) : len (direction x)=1 := by
  have pos := (len_eq_zero.not.mpr nz)
  have eq : (∑i,(direction x i)^2)=1 := by
    simp only [direction,div_pow,← sum_div]; rw [← len_sq,div_self (pow_ne_zero _ pos)]
  simp [len,eq]
theorem dot_sub {d} (a x y : Vec d) : dot a (x-y)=dot a x-dot a y := by simp [dot,mul_sub,sum_sub_distrib]
theorem dot_normalize {d} (a x : Vec d) : dot (direction a) x=dot a x/len a := by
  unfold direction dot; simp only [div_mul_eq_mul_div,← sum_div]
theorem dot_normalize_right {d} (a x : Vec d) : dot a (direction x)=dot a x/len x := by
  unfold direction dot; simp only [← mul_div_assoc,← sum_div]
theorem len_cont {d} : Continuous (len (d:=d)) := by unfold len; fun_prop

theorem avoid {I : Type} [Fintype I] [Nonempty I] {d} (u : I→Vec d) (hu : ∀i,len (u i)=1) :
    ∃a : Vec d,len a=1 ∧ ∀i,0 < |dot a (u i)| := by
  classical
  let f (i : I) : MvPolynomial (Fin d) ℝ := ∑j,C (u i j)*X j
  have ev (i) (x : Vec d) : eval x (f i)=dot x (u i) := by simp [f,dot,mul_comm]
  have nz (i) : f i≠0 := by
    intro z; have e := ev i (u i); rw [z,map_zero] at e
    have q := len_sq (u i); rw [hu] at q; simp [dot,← pow_two] at e; linarith
  have prodne : (∏i,f i)≠0 := prod_ne_zero_iff.mpr fun i _ => nz i
  obtain ⟨x,hx⟩ : ∃x : Vec d,eval x (∏i,f i)≠0 := by
    by_contra! h; exact prodne (MvPolynomial.funext (by simpa using h))
  have each (i) : dot x (u i)≠0 := by
    intro zero; apply hx; rw [map_prod]
    exact prod_eq_zero (mem_univ i) ((ev i x).trans zero)
  have xne : x≠0 := by intro z; exact each (Classical.arbitrary I) (by simp [z,dot])
  exact ⟨direction x,direction_unit xne,fun i => abs_pos.mpr (by rw [dot_normalize]; exact div_ne_zero (each i) (len_eq_zero.not.mpr xne))⟩

/-- A uniform margin follows by compactness of the family of normalized test
vectors. This avoids any dimension-dependent probability estimate on strips. -/
theorem uniform_avoid (I : Type) [Fintype I] [Nonempty I] (d : ℕ) :
    ∃c : ℝ,0<c ∧ ∀u : I→Vec d,(∀i,len (u i)=1) →
      ∃a : Vec d,len a=1 ∧ ∀i,c≤|dot a (u i)| := by
  classical
  let S := {u : I→Vec d | ∀i,len (u i)=1}
  have cs : IsClosed S := by
    rw [show S=⋂i,{u : I→Vec d | len (u i)=1} by ext; simp [S]]
    exact isClosed_iInter fun i => isClosed_eq (len_cont.comp (continuous_apply i)) continuous_const
  have bounded : S⊆Metric.closedBall (0 : I→Vec d) 1 := by
    intro u h; rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro j
    simpa [Real.norm_eq_abs,h i] using coord_len (u i) j
  have compact : IsCompact S := (isCompact_closedBall (0 : I→Vec d) 1).of_isClosed_subset cs bounded
  let U (r : Set.Ioi (0:ℝ)) := ⋃a : {x : Vec d // len x=1}, ⋂i : I, {u : I→Vec d | r.val < |dot a.val (u i)|}
  have op (r) : IsOpen (U r) := isOpen_iUnion fun a => isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (by unfold dot; fun_prop)
  have cover : S ⊆ ⋃r,U r := by
    intro u h; obtain ⟨a,ha,pos⟩ := avoid u h
    let c := univ.inf' univ_nonempty (fun i => |dot a (u i)|)
    have c0 : 0<c := (lt_inf'_iff _).mpr fun i _ => pos i
    refine mem_iUnion.mpr ⟨⟨c/2,half_pos c0⟩,mem_iUnion.mpr ⟨⟨a,ha⟩,mem_iInter.mpr ?_⟩⟩
    intro i; exact (half_lt_self c0).trans_le (inf'_le _ (mem_univ i))
  have directed : Directed (· ⊆ ·) U := by
    intro r t; refine ⟨⟨min r.val t.val,lt_min r.property t.property⟩,?_,?_⟩
    · intro u hu; obtain ⟨a,ha⟩ := mem_iUnion.mp hu; apply mem_iUnion.mpr; refine ⟨a,mem_iInter.mpr ?_⟩; intro i
      exact lt_of_le_of_lt (min_le_left r.val t.val) (show r.val < |dot a.val (u i)| from mem_iInter.mp ha i)
    · intro u hu; obtain ⟨a,ha⟩ := mem_iUnion.mp hu; apply mem_iUnion.mpr; refine ⟨a,mem_iInter.mpr ?_⟩; intro i
      exact lt_of_le_of_lt (min_le_right r.val t.val) (show t.val < |dot a.val (u i)| from mem_iInter.mp ha i)
  obtain ⟨r,ac⟩ := compact.elim_directed_cover U op cover directed
  refine ⟨r.val,r.property,?_⟩; intro u hu
  obtain ⟨a,h⟩ := mem_iUnion.mp (ac hu)
  exact ⟨a.val,a.property,fun i => (mem_iInter.mp h i).le⟩

theorem directions_protect (V : Type) [Fintype V] [Nonempty V] (d : ℕ) (hd : 0<d) :
    ∃c : ℝ,0<c ∧ ∀f : V→Vec d,∃a : Vec d,len a=1 ∧ ∀i j,
      c*len (f i-f j) ≤ |dot a (f i)-dot a (f j)| := by
  classical
  obtain ⟨c,c0,hc⟩ := uniform_avoid (V × V) d
  let base : Vec d := fun _ => 1
  have bn : base≠0 := by intro h; have := congrFun h ⟨0,hd⟩; simp [base] at this
  refine ⟨c,c0,?_⟩; intro f
  let u (z : V × V) := if f z.1=f z.2 then direction base else direction (f z.1-f z.2)
  have unit (z) : len (u z)=1 := by
    by_cases h : f z.1=f z.2
    · simpa [u,h] using direction_unit bn
    · simpa [u,h] using direction_unit (sub_ne_zero.mpr h)
  obtain ⟨a,ha,h⟩ := hc u unit; refine ⟨a,ha,?_⟩
  intro i j; by_cases eq : f i=f j
  · simp [eq,len]
  have est := h (i,j); simp only [u,if_neg eq,dot_normalize_right,abs_div] at est
  have pos : 0<len (f i-f j) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm (len_eq_zero.not.mpr (sub_ne_zero.mpr eq)))
  rw [abs_of_pos pos,le_div_iff₀ pos,dot_sub] at est; exact est

abbrev Node (n : ℕ) := Fin (2*n)
abbrev width (n : ℕ) := 2*n+2
abbrev Channel (n : ℕ) := Fin (width n)
abbrev Nodes (n : ℕ) := Bag n (Node n)

def aggregate {n d} (proj : Channel n→Vec d) (bias : Vec (width n))
    (f : Node n→Vec d) (X : Nodes n) : Vec (width n) :=
  fun j => moment (fun i => dot (proj j) (f (X.get i))) (bias j)

def thresholds {n} (s : Node n→ℝ) (R : ℝ) (j : Channel n) :=
  if h : j.val<2*n then s ⟨j.val,h⟩ else if j.val=2*n then -R-1 else -R-2
def atNode {n} (i : Node n) : Channel n := ⟨i.val,by have := i.isLt; dsimp [width]; omega⟩
def low₁ (n : ℕ) : Channel n := ⟨2*n,by dsimp [width]; omega⟩
def low₂ (n : ℕ) : Channel n := ⟨2*n+1,by dsimp [width]; omega⟩

theorem threshold_bound {n} (s : Node n→ℝ) {R : ℝ} (r0 : 0≤R) (range : ∀i,|s i|≤R) (j : Channel n) :
    |thresholds s R j|≤R+2 := by
  unfold thresholds; split
  · exact (range _).trans (by linarith)
  · split <;> rw [abs_of_nonpos (by linarith)] <;> linarith

def bank {n d} (a : Vec d) (R : ℝ) (f : Node n→Vec d) (X : Nodes n) :=
  aggregate (fun _ => a) (thresholds (fun i => dot a (f i)) R) f X

theorem at_site {n d} (a : Vec d) (R) (f : Node n→Vec d) (X : Nodes n) (i : Node n) :
    bank a R f X (atNode i)=moment (fun k => dot a (f (X.get k))) (dot a (f i)) := by
  simp [bank,aggregate,thresholds,atNode,i.isLt]

theorem low_size {n d} (a : Vec d) {R : ℝ} (f : Node n→Vec d) (h : ∀i,|dot a (f i)|≤R) (X : Nodes n) :
    bank a R f X (low₂ n)-bank a R f X (low₁ n)=(X.len : ℝ) := by
  have lo (k) := (abs_le.mp (h (X.get k))).1
  simp [bank,aggregate,low₁,low₂,thresholds,moment,← sum_sub_distrib]
  calc
    _ = ∑_k : Fin X.len,(1:ℝ) := by
      apply sum_congr rfl; intro k _
      unfold hinge; rw [max_eq_left (by linarith [lo k]),max_eq_left (by linarith [lo k])]; ring
    _ = _ := by simp

theorem card_difference {k l : ℕ} (diff : k≠l) : (1:ℝ)≤|(k:ℝ)-l| := by
  rcases lt_or_gt_of_ne diff with lt|gt
  · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast lt.le))]; have h : (k:ℝ)+1≤l := by exact_mod_cast lt
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast gt.le))]; have h : (l:ℝ)+1≤k := by exact_mod_cast gt
    linarith

theorem bank_distinct_size {n d} (a : Vec d) {R : ℝ} (f : Node n→Vec d)
    (h : ∀i,|dot a (f i)|≤R) (X Y : Nodes n) (ne : X.len≠Y.len) :
    1≤2*len (bank a R f X-bank a R f Y) := by
  let F := bank a R f X; let G := bank a R f Y
  have l₁ := (abs_le.mp (coord_len (F-G) (low₁ n)))
  have l₂ := (abs_le.mp (coord_len (F-G) (low₂ n)))
  have x := low_size a f h X; have y := low_size a f h Y
  change F _-F _=_ at x; change G _-G _=_ at y
  simp only [Pi.sub_apply] at l₁ l₂
  have size := card_difference ne
  rcases abs_cases ((X.len:ℝ)-Y.len) with a|a <;> change 1≤2*len (F-G) <;> linarith

theorem bank_equal_size {n d k} (b : k≤n) (x y : Fin k→Node n) (a : Vec d) {R : ℝ} (f : Node n→Vec d)
    {cost : Option (Node n)→Option (Node n)→ℝ} {c : ℝ} (pos : 0<c)
    (protects : ∀i j,c*cost (some i) (some j)≤|dot a (f i)-dot a (f j)|) :
    matching cost ⟨k,b,x⟩ ⟨k,b,y⟩ ≤ (n*2/c)*len (bank a R f ⟨k,b,x⟩-bank a R f ⟨k,b,y⟩) := by
  let X : Nodes n := ⟨k,b,x⟩; let Y : Nodes n := ⟨k,b,y⟩
  let B := len (bank a R f X-bank a R f Y)
  let sx (i : Fin k) := dot a (f (x i)); let sy (i : Fin k) := dot a (f (y i))
  have hb (z : Node n) : |moment sy (dot a (f z))-moment sx (dot a (f z))|≤B := by
    have e := coord_len (bank a R f X-bank a R f Y) (atNode z)
    rw [Pi.sub_apply,at_site,at_site,abs_sub_comm] at e; exact e
  obtain ⟨π,hπ⟩ := hinge_assignment sx sy (fun i => hb (x i)) (fun i => hb (y i))
  have each (i) : cost (some (x i)) (some (y (π i)))≤2*B/c := by
    apply (le_div_iff₀ pos).mpr; rw [mul_comm]; exact (protects _ _).trans (hπ i)
  calc
    _ ≤ _ := matching_same b x y π
    _ ≤ ∑_i : Fin k,2*B/c := sum_le_sum fun i _ => each i
    _ = k*(2*B/c) := by simp
    _ ≤ n*(2*B/c) := mul_le_mul_of_nonneg_right (by exact_mod_cast b) (div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) pos.le)
    _ = _ := by change _=n*2/c*B; ring

/-- A single bank of 2n+2 ReLU-sum channels works simultaneously for every
pair of neighbor bags in a pair of n-vertex graphs. -/
theorem bank_controls {n d} (a : Vec d) {R : ℝ} (f : Node n→Vec d) (range : ∀i,|dot a (f i)|≤R)
    {cost : Option (Node n)→Option (Node n)→ℝ} {C c : ℝ} (C0 : 0≤C)
    (bound : ∀i j,cost i j≤C) (c0 : 0<c)
    (protects : ∀i j,c*cost (some i) (some j)≤|dot a (f i)-dot a (f j)|) (X Y : Nodes n) :
    matching cost X Y ≤ (n*2/c+2*n*C)*len (bank a R f X-bank a R f Y) := by
  have bnn : 0≤len (bank a R f X-bank a R f Y) := Real.sqrt_nonneg _
  by_cases heq : X.len=Y.len
  · obtain ⟨k,b,x⟩ := X; obtain ⟨l,bl,y⟩ := Y; change k=l at heq; subst l
    refine (bank_equal_size (R:=R) b x y a f c0 protects).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) bnn
  · have size := bank_distinct_size a f range X Y heq
    calc
      _ ≤ _ := matching_bounded C0 bound X Y
      _ ≤ (n:ℝ)*C*(2*len (bank a R f X-bank a R f Y)) := le_mul_of_one_le_right (by positivity) size
      _ ≤ _ := by
        rw [add_mul]; have nn : 0≤((n:ℝ)*2/c)*len (bank a R f X-bank a R f Y) := by positivity
        linarith

theorem len_nonneg {d} (v : Vec d) : 0≤len v := Real.sqrt_nonneg _
theorem dot_bound {d} (a v : Vec d) (ha : len a=1) {B : ℝ} (hv : ∀i,|v i|≤B) : |dot a v|≤d*B := calc
  _ ≤ ∑j,|a j*v j| := abs_sum_le_sum_abs _ _
  _ ≤ ∑_j : Fin d,B := sum_le_sum fun j _ => by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (by simpa [ha] using coord_len a j)).trans (hv j)
  _ = _ := by simp

theorem len_le {d} (v : Vec d) {B : ℝ} (nonneg : 0≤B) (h : ∀j,|v j|≤B) : len v≤d*B := by
  have le : ∑i,|v i|≤(d:ℝ)*B := by calc
    _ ≤ ∑_i : Fin d,B := sum_le_sum fun i _ => h i
    _ = _ := by simp
  apply le_trans _ le; apply (sq_le_sq₀ (len_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)).mp
  simpa only [len_sq,sq_abs] using sum_sq_le_sq_sum_of_nonneg (s:=univ) (f:=fun i => |v i|) (fun _ _ => abs_nonneg _)

def combined {d w} (x : Vec d) (y : Vec w) : Vec (d+w) := Fin.append x y
theorem combined_left {d w} (x x' : Vec d) (y y' : Vec w) :
    len (x-x')≤len (combined x y-combined x' y') := by
  apply (sq_le_sq₀ (len_nonneg _) (len_nonneg _)).mp
  rw [len_sq,len_sq,Fin.sum_univ_add]
  simp only [combined,Pi.sub_apply,Fin.append_left,Fin.append_right]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
theorem combined_right {d w} (x x' : Vec d) (y y' : Vec w) :
    len (y-y')≤len (combined x y-combined x' y') := by
  apply (sq_le_sq₀ (len_nonneg _) (len_nonneg _)).mp
  rw [len_sq,len_sq,Fin.sum_univ_add]
  simp only [combined,Pi.sub_apply,Fin.append_left,Fin.append_right]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)

structure Shape (n : ℕ) where
  adj : Node n→Nodes n
  left : Nodes n
  right : Nodes n

instance finiteBag {n} {V : Type} [Finite V] : Finite (Bag n V) :=
  Finite.of_injective (fun b : Bag n V => (⟨⟨b.len,Nat.lt_succ_of_le b.bound⟩,b.get⟩ : Σ k : Fin (n+1), Fin k.val→V))
    (by rintro ⟨a,b,x⟩ ⟨c,e,y⟩ eq; cases eq; rfl)
instance finiteShape {n} : Finite (Shape n) := Finite.of_injective (fun a => (a.adj,a.left,a.right))
  (by rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h; cases h; rfl)

def feature {n d} (f : Node n→Vec d) : Option (Node n)→Vec d := Option.elim' 0 f
def children {n} (g : Shape n) : Option (Node n)→Nodes n := Option.elim' empty g.adj
def rootDist {n d} (f : Node n→Vec d) (i j : Option (Node n)) := len (feature f i-feature f j)
def tree {n d} (g : Shape n) (f : Node n→Vec d) (weight : ℕ→ℝ) :
    ℕ→Option (Node n)→Option (Node n)→ℝ
  | 0 => rootDist f
  | k+1 => fun i j => rootDist f i j + weight k * matching (tree g f weight k) (children g i) (children g j)
def tmd {n d} (g : Shape n) (f : Node n→Vec d) (w : ℕ→ℝ) (k : ℕ) := matching (tree g f w k) g.left g.right

def diameter (n d : ℕ) (A : ℝ) (w : ℕ→ℝ) : ℕ→ℝ
  | 0 => d*(2*A)
  | k+1 => d*(2*A) + w k*(n*diameter n d A w k)

theorem tree_bounds {n d} (g : Shape n) (f : Node n→Vec d) {A : ℝ} (a0 : 0≤A)
    (bounded : ∀i j,|f i j|≤A) (w : ℕ→ℝ) (w0 : ∀k,0≤w k) (k) :
    ∀i j,0≤tree g f w k i j ∧ tree g f w k i j≤diameter n d A w k := by
  have fb (i : Option (Node n)) (j : Fin d) : |feature f i j|≤A := by cases i <;> simp [feature,a0,bounded]
  have root (i j) : rootDist f i j≤d*(2*A) := by
    apply len_le _ (by linarith); intro k
    exact (abs_sub _ _).trans (by linarith [fb i k,fb j k])
  induction k with
  | zero => exact fun i j => ⟨len_nonneg _,root i j⟩
  | succ k ih =>
    have C0 := (ih none none).1.trans (ih none none).2
    intro i j; constructor
    · exact add_nonneg (len_nonneg _) (mul_nonneg (w0 _) (matching_nonneg (fun a b => (ih a b).1) _ _))
    · exact add_le_add (root i j) (mul_le_mul_of_nonneg_left (matching_bounded C0 (fun a b => (ih a b).2) _ _) (w0 _))

theorem previous_root {n d} (g : Shape n) (f : Node n→Vec d) {A : ℝ} (a0 : 0≤A)
    (bd : ∀i j,|f i j|≤A) (w : ℕ→ℝ) (w0 : ∀k,0≤w k) (k i j) :
    rootDist f i j≤tree g f w k i j := by
  cases k with
  | zero => rfl
  | succ k => exact le_add_of_nonneg_right (mul_nonneg (w0 _) (matching_nonneg
      (fun a b => (tree_bounds g f a0 bd w w0 k a b).1) _ _))

/-- A parameter block is one Euclidean projection row or one scalar bias.
Sampling the uniform unit ball in each row and normalizing projections yields
independent uniform sphere directions. Bias blocks have dimension one. -/
structure Schema where
  G : Type
  [fG : Fintype G]
  dim : G→ℕ
  bias : G→Bool
attribute [instance] Schema.fG
abbrev Idx (P : Schema) := Σg:P.G,Fin (P.dim g)
abbrev Raw (P : Schema) := Idx P→ℝ
def trivial : Schema := ⟨Empty,Empty.elim,Empty.elim⟩
def join (P Q : Schema) : Schema := ⟨P.G⊕Q.G,Sum.elim P.dim Q.dim,Sum.elim P.bias Q.bias⟩
def lhs {P Q} (u : Raw (join P Q)) : Raw P := fun z => u ⟨Sum.inl z.1,z.2⟩
def rhs {P Q} (u : Raw (join P Q)) : Raw Q := fun z => u ⟨Sum.inr z.1,z.2⟩
def glue {P Q} (x : Raw P) (y : Raw Q) : Raw (join P Q)
  | ⟨Sum.inl g,j⟩ => x ⟨g,j⟩
  | ⟨Sum.inr g,j⟩ => y ⟨g,j⟩
def row {P : Schema} (u : Raw P) (g : P.G) : Vec (P.dim g) := fun j => u ⟨g,j⟩
def normalized {P} (u : Raw P) : Raw P := fun z =>
  if P.bias z.1 then u z else direction (row u z.1) z.2
def proper {P : Schema} (u : Raw P) := ∀ g,if P.bias g then ∀j,|u ⟨g,j⟩|≤1/2 else len (row u g)=1
theorem proper_glue {P Q} {u : Raw P} {v : Raw Q} (p : proper u) (q : proper v) : proper (glue u v) := by
  intro g; cases g with
  | inl g => exact p g
  | inr g => exact q g

def bankSchema (n d : ℕ) : Schema :=
  ⟨Channel n × Bool,(fun g => if g.2 then 1 else d),(fun g => g.2)⟩
def combineSchema (n d : ℕ) : Schema :=
  ⟨Channel n,(fun _ => d+width n),(fun _ => false)⟩
def proj {n d} (u : Raw (bankSchema n d)) (i : Channel n) : Vec d := row u (i,false)
def biasValue {n d} (B : ℝ) (u : Raw (bankSchema n d)) (i : Channel n) : ℝ := B*u ⟨(i,true),(0 : Fin 1)⟩
def mkBank {n d} (a : Vec d) (b : Vec (width n)) : Raw (bankSchema n d)
  | ⟨(i,false),j⟩ => a j
  | ⟨(i,true),_⟩ => b i
def mkCombine {n d} (a : Vec (d+width n)) : Raw (combineSchema n d) := fun z => a z.2
def dim (n d : ℕ) : ℕ→ℕ | 0 => d | _+1 => width n
def stages (n d : ℕ) : ℕ→Schema
  | 0 => trivial
  | k+1 => join (stages n d k) (join (bankSchema n (dim n d k)) (combineSchema n (dim n d k)))
def total (n d k : ℕ) := join (stages n d k) (bankSchema n (dim n d k))

/-- A uniform upper bound for each hidden coordinate. The bias interval is twice
the projected data bound plus a margin for two below-range readouts. -/
def magnitude (n d : ℕ) (A : ℝ) : ℕ→ℝ
  | 0 => A
  | k+1 => let v := magnitude n d A k
           let R := dim n d k*v
           (dim n d k+width n:ℕ)* (v+n*(R+2*(R+2)))
def radius (n d : ℕ) (A : ℝ) (k : ℕ) := (dim n d k:ℝ)*magnitude n d A k
def biasScale (n d : ℕ) (A : ℝ) (k : ℕ) := 2*(radius n d A k+2)

def states {n d} (g : Shape n) (f : Node n→Vec d) (A : ℝ) :
    (k : ℕ)→Raw (stages n d k)→Node n→Vec (dim n d k)
  | 0,_,i => f i
  | k+1,u,i => let h := states g f A k (lhs u)
               let b := lhs (rhs u)
               let a := aggregate (proj b) (biasValue (biasScale n d A k) b) h (g.adj i)
               fun j => dot (row (rhs (rhs u)) j) (combined (h i) a)
def readout {n d} (g : Shape n) (f : Node n→Vec d) (A : ℝ) (k) (u : Raw (total n d k)) (bag : Nodes n) :=
  aggregate (proj (rhs u)) (biasValue (biasScale n d A k) (rhs u)) (states g f A k (lhs u)) bag
def response {n d} (g : Shape n) (f : Node n→Vec d) (A : ℝ) (k) (u : Raw (total n d k)) :=
  readout g f A k u g.left-readout g f A k u g.right

theorem mag_nonneg {n d} {A : ℝ} (ha : 0≤A) (k) : 0≤magnitude n d A k := by
  induction k with
  | zero => exact ha
  | succ k ih => change 0≤(_ : ℝ)*(_+_*(_+2*(_+2))); positivity

theorem r_nonneg {n d} {A : ℝ} (ha : 0≤A) (k) : 0≤radius n d A k := mul_nonneg (Nat.cast_nonneg _) (mag_nonneg ha k)
theorem bias_pos {n d} {A : ℝ} (ha : 0≤A) (k) : 0<biasScale n d A k := by
  unfold biasScale; linarith [r_nonneg (n:=n) (d:=d) ha k]
theorem dimension_pos {d} (hd : 0<d) (n k) : 0<dim n d k := by cases k <;> simp [dim,width,hd]

def bankWitness {n d} (A : ℝ) (k) (a : Vec (dim n d k)) (f : Node n→Vec (dim n d k)) :
    Raw (bankSchema n (dim n d k)) :=
  mkBank a (fun j => thresholds (fun i => dot a (f i)) (radius n d A k) j /biasScale n d A k)

theorem bank_proper {n d} {A : ℝ} (a0 : 0≤A) {k} {a : Vec (dim n d k)} (unit : len a=1)
    (f : Node n→Vec (dim n d k)) (bd : ∀i j,|f i j|≤magnitude n d A k) : proper (bankWitness A k a f) := by
  rintro ⟨i,b⟩; cases b with
  | false => exact unit
  | true =>
    change ∀j : Fin 1,|thresholds (fun i => dot a (f i)) (radius n d A k) i/biasScale n d A k|≤1/2
    intro j; have hs := bias_pos (n:=n) (d:=d) a0 k
    rw [abs_div,abs_of_pos hs,div_le_iff₀ hs]
    have t := threshold_bound _ (r_nonneg a0 k) (fun i => dot_bound _ _ unit (bd i)) i
    unfold biasScale; linarith

theorem bank_as_aggregate {n d} {A : ℝ} (a0 : 0≤A) {k} (a : Vec (dim n d k)) (f : Node n→Vec (dim n d k)) (x : Nodes n) :
    aggregate (proj (bankWitness A k a f)) (biasValue (biasScale n d A k) (bankWitness A k a f)) f x =
    bank a (radius n d A k) f x := by
  unfold bank; congr 1; funext j
  change biasScale n d A k*(_/biasScale n d A k)=_; field_simp [(bias_pos (n:=n) (d:=d) a0 k).ne']

theorem bank_bounded {n d} {a : Vec d} {R : ℝ} (r0 : 0≤R) (f : Node n→Vec d) (bd : ∀i,|dot a (f i)|≤R) (X : Nodes n) (j) :
    |bank a R f X j|≤(n:ℝ)*(R+2*(R+2)) := by
  have h j : |thresholds (fun i => dot a (f i)) R j|≤R+2 := threshold_bound _ r0 bd _
  have nonnegative (k : Fin X.len) : 0≤hinge (dot a (f (X.get k))) (thresholds (fun i => dot a (f i)) R j) := le_max_right _ _
  change |∑k, hinge (dot a (f (X.get k))) (thresholds (fun i => dot a (f i)) R j)|≤_
  rw [abs_of_nonneg (sum_nonneg (fun k _ => nonnegative k))]
  calc
    _ ≤ ∑_k : Fin X.len,(R+2*(R+2)) := by
      apply sum_le_sum; intro k _; apply max_le
      · linarith [(abs_le.mp (bd (X.get k))).2,(abs_le.mp (h j)).1]
      · linarith
    _ = X.len*(R+2*(R+2)) := by simp [mul_add]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast X.bound) (by linarith)

theorem combined_bound {d w} {B C : ℝ} (b0 : 0≤B) (c0 : 0≤C) {x : Vec d} {y : Vec w}
    (xe : ∀i,|x i|≤B) (ye : ∀i,|y i|≤C) (k) : |combined x y k|≤B+C := by
  cases k using Fin.addCases with
  | left i => simpa [combined] using (xe i).trans (le_add_of_nonneg_right c0)
  | right i => simpa [combined] using (ye i).trans (le_add_of_nonneg_left b0)

theorem layer_eval {n d} {A : ℝ} (ha : 0≤A) {k} (g : Shape n) (f : Node n→Vec d)
    (u : Raw (stages n d k)) (a : Vec (dim n d k)) (t : Vec (dim n d k+width n)) (i : Node n) (j : Channel n) :
    states g f A (k+1) (glue u (glue (bankWitness A k a (states g f A k u)) (mkCombine t))) i j =
    dot t (combined (states g f A k u i) (bank a (radius n d A k) (states g f A k u) (g.adj i))) := by
  exact congrArg (fun v => dot t (combined (states g f A k u i) v)) (bank_as_aggregate ha a (states g f A k u) (g.adj i))

theorem make_states {n d} (hn : 0<n) (hd : 0<d) (A : ℝ) (a0 : 0≤A) (w : ℕ→ℝ) (w0 : ∀k,0≤w k) (k) :
    ∃C : ℝ,0<C ∧ ∀g : Shape n,∀f : Node n→Vec d,(∀i j,|f i j|≤A) →
      ∃u : Raw (stages n d k), proper u ∧ (∀i j,|states g f A k u i j|≤magnitude n d A k) ∧
        ∀i j,tree g f w k (some i) (some j)≤C*len (states g f A k u i-states g f A k u j) := by
  classical
  letI : NeZero (2*n) := ⟨by omega⟩
  induction k with
  | zero =>
    refine ⟨1,zero_lt_one,?_⟩; intro g f bd
    refine ⟨fun z => z.1.elim,fun g => g.elim,bd,?_⟩; intro i j; change len (f i-f j) ≤ 1*len (f i-f j); rw [one_mul]
  | succ k ih =>
    obtain ⟨C,cp,go⟩ := ih
    obtain ⟨c,c0,protect⟩ := directions_protect (Node n) _ (dimension_pos hd n k)
    obtain ⟨t,t0,combine⟩ := directions_protect (Node n) (dim n d k+width n) (by have := dimension_pos hd n k; omega)
    let D := diameter n d A w k
    let L := (n:ℝ)*2/(c/C)+2*n*D
    have dn : 0≤D := by
      let g : Shape n := ⟨fun _ => empty,empty,empty⟩
      have e := tree_bounds g (fun _ => (0:Vec d)) a0 (by simpa using (fun (_ : Node n) (_ : Fin d) => a0)) w w0 k none none
      exact e.1.trans e.2
    have ln : 0≤L := by dsimp [L]; positivity
    refine ⟨(C+w k*L)/t,div_pos (by have := mul_nonneg (w0 k) ln; linarith) t0,?_⟩
    intro g f bd
    obtain ⟨u,pu,hb,hc⟩ := go g f bd
    let H := states g f A k u
    obtain ⟨a,ua,pa⟩ := protect H
    let R := radius n d A k
    have rg (i) : |dot a (H i)|≤R := dot_bound _ _ ua (hb i)
    have pv (i j) : (c/C)*tree g f w k (some i) (some j)≤|dot a (H i)-dot a (H j)| := by
      calc
        _ ≤ (c/C)*(C*len (H i-H j)) := mul_le_mul_of_nonneg_left (hc i j) (by positivity)
        _ = c*len (H i-H j) := by field_simp
        _ ≤ _ := pa i j
    let V (i) := combined (H i) (bank a R H (g.adj i))
    obtain ⟨z,uz,pz⟩ := combine V
    let p := glue u (glue (bankWitness A k a H) (mkCombine z))
    have e (i j) : states g f A (k+1) p i j=dot z (V i) := layer_eval a0 _ _ _ _ _ _ _
    refine ⟨p,proper_glue pu (proper_glue (bank_proper a0 ua _ hb) (fun _ => uz)),?_,?_⟩
    · intro i j; rw [e]; apply dot_bound _ _ uz
      have rn : 0≤R := r_nonneg a0 k
      exact combined_bound (mag_nonneg a0 k) (show 0≤(n:ℝ)*(R+2*(R+2)) by positivity)
        (hb i) (bank_bounded (r_nonneg a0 k) H rg _)
    · intro i j
      let Z := len (V i-V j)
      let F := states g f A (k+1) p
      have hh : len (H i-H j)≤Z := combined_left _ _ _ _
      have bh : len (bank a R H (g.adj i)-bank a R H (g.adj j))≤Z := combined_right _ _ _ _
      have rb := previous_root g f a0 bd w w0 k (some i) (some j)
      have self : rootDist f (some i) (some j)≤C*Z := rb.trans ((hc i j).trans (mul_le_mul_of_nonneg_left hh cp.le))
      have banked := bank_controls a H rg dn (fun l r => (tree_bounds g f a0 bd w w0 k l r).2) (div_pos c0 cp) pv (g.adj i) (g.adj j)
      have agg : matching (tree g f w k) (g.adj i) (g.adj j)≤L*Z := banked.trans (mul_le_mul_of_nonneg_left bh ln)
      let ix : Channel n := ⟨0,by dsimp [width]; omega⟩
      have eq := congrArg₂ (fun a b : ℝ => |a-b|) (e i ix).symm (e j ix).symm
      have sep : t*Z≤len (F i-F j) := (pz i j).trans (eq.le.trans (coord_len (F i-F j) ix))
      calc
        _ ≤ C*Z+w k*(L*Z) := add_le_add self (mul_le_mul_of_nonneg_left agg (w0 k))
        _ = ((C+w k*L)/t)*(t*Z) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left sep (div_nonneg (add_nonneg cp.le (mul_nonneg (w0 _) ln)) t0.le)

theorem separate_graphs {n d} (hn : 0<n) (hd : 0<d) {A : ℝ} (a0 : 0≤A) (w : ℕ→ℝ) (w0 : ∀k,0≤w k) (k) :
    ∃C : ℝ,0<C ∧ ∀g : Shape n,∀f : Node n→Vec d,(∀i j,|f i j|≤A) →
      ∃u : Raw (total n d k),proper u ∧ tmd g f w k≤C*len (response g f A k u) := by
  classical
  letI : NeZero (2*n) := ⟨by omega⟩
  obtain ⟨C,cp,init⟩ := make_states hn hd A a0 w w0 k
  obtain ⟨c,c0,hc⟩ := directions_protect (Node n) _ (dimension_pos hd n k)
  let D := diameter n d A w k
  refine ⟨1+((n:ℝ)*2/(c/C)+2*n*|D|),by positivity,?_⟩; intro g f bd
  obtain ⟨u,pu,hb,hs⟩ := init g f bd
  let H := states g f A k u
  obtain ⟨a,ua,h⟩ := hc H
  have rg (i) := dot_bound _ _ ua (hb i)
  have v (i j) : (c/C)*tree g f w k (some i) (some j)≤|dot a (H i)-dot a (H j)| := by
    calc
      _ ≤ (c/C)*(C*len (H i-H j)) := mul_le_mul_of_nonneg_left (hs i j) (by positivity)
      _ = _ := by field_simp
      _ ≤ _ := h i j
  let p := glue u (bankWitness A k a H)
  refine ⟨p,proper_glue pu (bank_proper a0 ua _ hb),?_⟩
  have e (X) : readout g f A k p X=bank a (radius n d A k) H X := bank_as_aggregate a0 _ _ _
  unfold response; rw [e,e]
  have t := bank_controls a H rg (abs_nonneg D) (fun i j => (tree_bounds g f a0 bd w w0 k i j).2.trans (le_abs_self D))
    (div_pos c0 cp) v g.left g.right
  exact t.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (len_nonneg _))

theorem reverse_len {d} (x y : Vec d) : |len x-len y|≤len (x-y) := by
  let E (x : Vec d) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
  have eq (v : Vec d) : ‖E v‖=len v := by simp [E,EuclideanSpace.norm_eq,len,Real.norm_eq_abs,sq_abs]
  change |len x-len y|≤len (x-y)
  rw [← eq,← eq,← eq]
  exact abs_norm_sub_norm_le _ _

theorem half_len {d} (x : Vec d) (u : len x=1) : len (fun j => x j/2)=1/2 := by
  have h := len_sq (fun j => x j/2); simp only [div_pow,← sum_div,← len_sq,u] at h
  nlinarith [len_nonneg (fun j => x j/2)]
def domain (P : Schema) : Set (Raw P) := {u | ∀g,if P.bias g then ∀j,|u ⟨g,j⟩|≤1 else len (row u g)≤1}
def mass (P : Schema) := (volume (domain P)).toReal
def draws (P : Schema) : Measure (Raw P) := ENNReal.ofReal (mass P)⁻¹ • volume.restrict (domain P)
def box {I : Type} (y : I→ℝ) (r : ℝ) := Set.Icc (fun i => y i-r) (fun i => y i+r)
theorem box_crit {I : Type} {x y : I→ℝ} {r} : x∈box y r ↔ ∀i,|x i-y i|≤r := by
  constructor
  · rintro ⟨a,b⟩ i; rw [abs_le]; exact ⟨by linarith [a i],by linarith [b i]⟩
  · intro h; exact ⟨fun i => by linarith [(abs_le.mp (h i)).1],fun i => by linarith [(abs_le.mp (h i)).2]⟩
theorem box_vol {I : Type} [Fintype I] (y : I→ℝ) (r : ℝ) (hn : 0≤r) :
    volume (box y r)=ENNReal.ofReal ((2*r)^Fintype.card I) := by
  rw [box,Real.volume_Icc_pi]
  have s (i) : (y i+r)-(y i-r)=2*r := by ring
  simp only [s,prod_const,card_univ,ENNReal.ofReal_pow (by positivity : 0≤2*r)]
theorem row_card (P : Schema) (g) : P.dim g≤Fintype.card (Idx P) := by
  simpa using Fintype.card_le_of_injective (fun j : Fin (P.dim g) => (⟨g,j⟩ : Idx P))
    (@sigma_mk_injective P.G (fun g => Fin (P.dim g)) g)
theorem domain_unit {P} {x : Raw P} (h : x∈domain P) (i : Idx P) : |x i|≤1 := by
  have a := h i.1
  by_cases b : P.bias i.1
  · simpa [b] using (show ∀j,|x ⟨i.1,j⟩|≤1 from by simpa [b] using a) i.2
  · exact (coord_len (row x i.1) i.2).trans (by simpa [b] using a)
theorem domain_measurable (P) : MeasurableSet (domain P) := by
  have c : IsClosed (domain P) := by
    rw [show domain P=⋂g,{x : Raw P | if P.bias g then ∀j,|x ⟨g,j⟩|≤1 else len (row x g)≤1} by ext; simp [domain]]
    apply isClosed_iInter; intro g
    by_cases b : P.bias g
    · simp only [b,ite_true,Bool.true_eq]; rw [show {x : Raw P | ∀j,|x ⟨g,j⟩|≤1}=⋂j,{x : Raw P | |x ⟨g,j⟩|≤1} by ext; simp]
      exact isClosed_iInter fun j => isClosed_le (continuous_abs.comp (continuous_apply _)) continuous_const
    · simp [b]; apply isClosed_le _ continuous_const; apply len_cont.comp; unfold row; fun_prop
  exact c.measurableSet
def axes (P : Schema) : ℝ := Fintype.card (Idx P)
theorem axes_nonneg (P) : 0≤axes P := Nat.cast_nonneg _
theorem volume_domain_ne_top (P) : volume (domain P)≠⊤ := by
  have sub : domain P⊆box 0 1 := by intro x hx; exact box_crit.mpr fun i => by simpa using domain_unit hx i
  exact ne_top_of_le_ne_top (by rw [box_vol _ _ zero_le_one]; exact ENNReal.ofReal_ne_top) (measure_mono sub)
theorem mass_pos (P) : 0<mass P := by
  let r := 1/(axes P+1)
  have rp : 0<r := by dsimp [r]; have := axes_nonneg P; positivity
  have rle : r≤1 := by dsimp [r]; have := axes_nonneg P; apply (div_le_one (by positivity)).mpr; linarith
  have sub : box 0 r⊆domain P := by
    intro x hx g; have b (i) : |x i|≤r := by simpa using box_crit.mp hx i
    split
    · exact fun j => (b _).trans rle
    · calc
        _ ≤ (P.dim g:ℝ)*r := len_le _ rp.le (fun j => b _)
        _ ≤ axes P*r := mul_le_mul_of_nonneg_right (by unfold axes; exact_mod_cast row_card P g) rp.le
        _ ≤ 1 := by dsimp [r]; have := axes_nonneg P; field_simp; linarith
  have lb : volume (box 0 r)≤volume (domain P) := measure_mono sub; rw [box_vol _ _ rp.le] at lb
  exact ENNReal.toReal_pos ((ENNReal.ofReal_pos.mpr (by positivity)).trans_le lb).ne' (volume_domain_ne_top P)
theorem draw_probability (P) : IsProbabilityMeasure (draws P) := by
  constructor
  simp only [draws,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
  have nz := (mass_pos P).ne'
  rw [← ENNReal.ofReal_toReal (volume_domain_ne_top P)]
  change ENNReal.ofReal (mass P)⁻¹*ENNReal.ofReal (mass P)=1
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (mass_pos P).le),inv_mul_cancel₀ nz]; simp
def center {P} (u : Raw P) : Raw P := fun i => if P.bias i.1 then u i else u i/2
def maxRadius (P : Schema) := 1/(4*(axes P+1))
def inflation (P : Schema) := 4*(axes P+1)
theorem radius_pos (P : Schema) : 0<maxRadius P := by unfold maxRadius; have := axes_nonneg P; positivity
theorem inflation_pos (P : Schema) : 0 < inflation P := by unfold inflation; have := axes_nonneg P; positivity

/-- An ordinary coordinate box around the radial lift of a prescribed network
lies inside the sampling law. Normalization distorts its radius by a uniform
factor independent of the graphs and of the chosen directions. -/
theorem near_center {P} {u : Raw P} (ok : proper u) {r : ℝ} (r0 : 0≤r) (rs : r≤maxRadius P)
    {x : Raw P} (hx : x∈box (center u) r) : x∈domain P ∧ ∀i,|normalized x i-u i|≤ inflation P*r := by
  have N := axes_nonneg P
  have hsmall : (axes P+1)*r≤1/4 := by
    have t := (le_div_iff₀ (show 0<4*(axes P+1) by positivity)).mp rs; linarith
  have nr := mul_nonneg N r0
  have b := box_crit.mp hx
  have all (g : P.G) :
      (if P.bias g then ∀j,|x ⟨g,j⟩|≤1 else len (row x g)≤1) ∧
      ∀j,|normalized x ⟨g,j⟩-u ⟨g,j⟩|≤ inflation P*r := by
    have h := ok g
    by_cases hg : P.bias g
    · simp only [hg,Bool.true_eq,ite_true] at h ⊢
      have close (j) : |x ⟨g,j⟩-u ⟨g,j⟩|≤r := by simpa [center,hg] using b ⟨g,j⟩
      refine ⟨fun j => ?_,fun j => ?_⟩
      · calc
          _ ≤ |x ⟨g,j⟩-u ⟨g,j⟩|+|u ⟨g,j⟩| := by simpa using abs_add_le (x ⟨g,j⟩-u ⟨g,j⟩) (u ⟨g,j⟩)
          _ ≤ 1 := by linarith [close j,h j]
      · change |(if P.bias g then x ⟨g,j⟩ else _)-u ⟨g,j⟩|≤_
        rw [if_pos hg]; unfold inflation; nlinarith [close j]
    · simp only [hg,ite_false] at h ⊢
      let v := row x g
      let a := row u g
      let t := len v
      have halfb (j) : |v j-a j/2|≤r := by simpa [v,a,row,center,hg] using b ⟨g,j⟩
      have lens : |t-1/2|≤axes P*r := by
        calc
          _ = |len v-len (fun j => a j/2)| := by rw [half_len a h]
          _ ≤ _ := reverse_len v (fun j => a j/2)
          _ ≤ (P.dim g:ℝ)*r := len_le _ r0 halfb
          _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold axes; exact_mod_cast row_card P g) r0
      obtain ⟨l₁,l₂⟩ := abs_le.mp lens
      have tp : 0<t := by linarith
      refine ⟨show t≤1 by linarith,?_⟩; intro j
      change |(if P.bias g then _ else v j/t)-a j|≤_
      rw [if_neg hg,div_sub' tp.ne',abs_div,abs_of_pos tp,div_le_iff₀ tp]
      calc
        _ = |(v j-a j/2)+a j*(1/2-t)| := by congr 1; ring
        _ ≤ |v j-a j/2|+|a j*(1/2-t)| := abs_add_le _ _
        _ ≤ r+axes P*r := by
          apply add_le_add (halfb j); rw [abs_mul,abs_sub_comm]
          exact (mul_le_of_le_one_left (abs_nonneg _) ((coord_len a j).trans (show len a≤1 from (show len a=1 from h).le))).trans lens
        _ ≤ inflation P*r*t := by
          unfold inflation; have qt : 1/4≤t := by linarith
          nlinarith [mul_le_mul_of_nonneg_left qt (show 0≤4*(axes P+1)*r by positivity)]
  exact ⟨fun g => (all g).1,fun i => (all i.1).2 i.2⟩
theorem box_mass {P} {u : Raw P} (ok : proper u) {r : ℝ} (r0 : 0≤r) (rs : r≤maxRadius P) :
    draws P (box (center u) r)=ENNReal.ofReal ((2*r)^Fintype.card (Idx P)/mass P) := by
  have sub := fun x (h : x∈box (center u) r) => (near_center ok r0 rs h).1
  rw [draws,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply (show MeasurableSet (box (center u) r) from measurableSet_Icc),inter_eq_left.mpr sub,box_vol _ _ r0]
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (mass_pos P).le)]; congr 1; ring

/-- Scalar expressions have uniform bounds and Lipschitz constants when their
inputs and parameters range over a fixed box. -/
def Stable {I : Type} (f : (I→ℝ)→ℝ) := ∀R : ℝ,0≤R → ∃B : ℝ,0≤B ∧
  (∀x,(∀i,|x i|≤R) → |f x|≤B) ∧
  ∀x y,(∀i,|x i|≤R) → (∀i,|y i|≤R) → ∀r : ℝ,0≤r → (∀i,|x i-y i|≤r) → |f x-f y|≤B*r
theorem stable_const {I : Type} (c : ℝ) : Stable (I:=I) (fun _ => c) := by
  intro R hr; refine ⟨|c|,abs_nonneg _,fun _ _ => le_rfl,?_⟩
  intro x y _ _ r r0 _; simp; positivity
theorem stable_coordinate {I : Type} (i : I) : Stable (fun x => x i) := by
  intro R h; refine ⟨max 1 R,le_trans zero_le_one (le_max_left _ _),fun x hx => (hx i).trans (le_max_right _ _),?_⟩
  intro x y _ _ r r0 hd; exact (hd i).trans (le_mul_of_one_le_left r0 (le_max_left _ _))
theorem Stable.add {I : Type} {f g : (I→ℝ)→ℝ} (hf : Stable f) (hg : Stable g) : Stable (fun x => f x+g x) := by
  intro R h; obtain ⟨F,hF,fB,fL⟩ := hf R h; obtain ⟨G,hG,gB,gL⟩ := hg R h
  refine ⟨F+G,add_nonneg hF hG,fun x hx => (abs_add_le _ _).trans (add_le_add (fB x hx) (gB x hx)),?_⟩
  intro x y a b r r0 close
  rw [show (f x+g x)-(f y+g y)=(f x-f y)+(g x-g y) by ring,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (fL x y a b r r0 close) (gL x y a b r r0 close))
theorem Stable.neg {I : Type} {f : (I→ℝ)→ℝ} (hf : Stable f) : Stable (fun x => -f x) := by
  intro R h; obtain ⟨F,hF,fB,fL⟩ := hf R h; refine ⟨F,hF,fun x hx => by simpa using fB x hx,?_⟩
  intro x y a b r r0 close; rw [show -f x- -f y= -(f x-f y) by ring,abs_neg]
  exact fL x y a b r r0 close
theorem Stable.sub {I : Type} {f g : (I→ℝ)→ℝ} (hf : Stable f) (hg : Stable g) : Stable (fun x => f x-g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg
theorem Stable.mul {I : Type} {f g : (I→ℝ)→ℝ} (hf : Stable f) (hg : Stable g) : Stable (fun x => f x*g x) := by
  intro R h; obtain ⟨F,hF,fB,fL⟩ := hf R h; obtain ⟨G,hG,gB,gL⟩ := hg R h
  refine ⟨2*(F*G),by positivity,?_,?_⟩
  · intro x hx; rw [abs_mul]; exact (mul_le_mul (fB _ hx) (gB _ hx) (abs_nonneg _) hF).trans (by nlinarith [mul_nonneg hF hG])
  · intro x y a b r r0 close
    rw [show f x*g x-f y*g y=(f x-f y)*g x+f y*(g x-g y) by ring]
    calc
      _ ≤ _ := abs_add_le _ _
      _ = _ := by rw [abs_mul,abs_mul]
      _ ≤ (F*r)*G+F*(G*r) := add_le_add
        (mul_le_mul (fL _ _ a b r r0 close) (gB _ a) (abs_nonneg _) (by positivity))
        (mul_le_mul (fB _ b) (gL _ _ a b r r0 close) (abs_nonneg _) hF)
      _ = _ := by ring
theorem Stable.relu {I : Type} {f : (I→ℝ)→ℝ} (hf : Stable f) : Stable (fun x => max (f x) 0) := by
  intro R h; obtain ⟨F,hF,fB,fL⟩ := hf R h; refine ⟨F,hF,?_,?_⟩
  · intro x hx; rw [abs_of_nonneg (le_max_right _ _)]; exact max_le ((le_abs_self _).trans (fB _ hx)) hF
  · intro x y a b r r0 close
    exact (abs_max_sub_max_le_abs (f x) (f y) 0).trans (fL x y a b r r0 close)
theorem stable_sum {I J : Type} [Fintype J] (f : J→(I→ℝ)→ℝ) (h : ∀j,Stable (f j)) :
    Stable (fun x => ∑j,f j x) := by
  classical
  have aux (s : Finset J) : Stable (fun x => ∑j∈s,f j x) := by
    induction s using Finset.induction_on with
    | empty => simpa using stable_const (I:=I) 0
    | insert j s hj ih => simpa [sum_insert hj] using (h j).add ih
  exact aux univ
theorem stable_dot {I : Type} {d} (a b : (I→ℝ)→Vec d)
    (ha : ∀j,Stable (fun x => a x j)) (hb : ∀j,Stable (fun x => b x j)) :
    Stable (fun x => dot (a x) (b x)) := stable_sum _ (fun j => (ha j).mul (hb j))
theorem stable_bank {I : Type} {n d} (a : (I→ℝ)→Channel n→Vec d) (b : (I→ℝ)→Vec (width n))
    (f : (I→ℝ)→Node n→Vec d) (ha : ∀c j,Stable (fun x => a x c j)) (hb : ∀c,Stable (fun x => b x c))
    (hf : ∀v j,Stable (fun x => f x v j)) (X : Nodes n) (c) :
    Stable (fun x => aggregate (a x) (b x) (f x) X c) :=
  stable_sum _ (fun i => ((stable_dot (fun x => a x c) (fun x => f x (X.get i)) (ha c) (hf _)).sub (hb c)).relu)
theorem stable_states {I : Type} {n d} (g : Shape n) (A : ℝ) (k) :
    ∀(u : (I→ℝ)→Raw (stages n d k)) (f : (I→ℝ)→Node n→Vec d),
    (∀z,Stable (fun x => u x z)) → (∀v j,Stable (fun x => f x v j)) →
    ∀v j,Stable (fun x => states g (f x) A k (u x) v j) := by
  induction k with
  | zero => intro _ _ _ h; exact h
  | succ k ih =>
    intro u f hu hf v j
    let H x := states g (f x) A k (lhs (u x))
    have hs : ∀v j,Stable (fun x => H x v j) := ih _ f (fun z => hu ⟨Sum.inl z.1,z.2⟩) hf
    let B x := lhs (rhs (u x))
    let agg x := aggregate (proj (B x)) (biasValue (biasScale n d A k) (B x)) (H x) (g.adj v)
    have ab : ∀c,Stable (fun x => agg x c) := stable_bank _ _ H (fun c l => hu ⟨Sum.inr (Sum.inl (c,false)),l⟩)
      (fun c => (stable_const (biasScale n d A k)).mul (hu ⟨Sum.inr (Sum.inl (c,true)),(0:Fin 1)⟩)) hs _ 
    apply stable_dot (fun x => row (rhs (rhs (u x))) j) (fun x => combined (H x v) (agg x))
    · intro l; exact hu ⟨Sum.inr (Sum.inr j),l⟩
    · intro l; cases l using Fin.addCases with
      | left l => simpa [combined] using hs v l
      | right l => simpa [combined] using ab l
theorem stable_output {n d} (g : Shape n) (A : ℝ) (k : ℕ) (j : Channel n) :
    Stable (fun x : (Idx (total n d k) ⊕ (Node n × Fin d))→ℝ =>
      response g (fun i l => x (Sum.inr (i,l))) A k (x ∘ Sum.inl) j) := by
  let I := Idx (total n d k) ⊕ (Node n × Fin d)
  let u (x : I→ℝ) := x ∘ Sum.inl
  let f (x : I→ℝ) (i : Node n) (l : Fin d) := x (Sum.inr (i,l))
  let H (x : I→ℝ) := states g (f x) A k (lhs (u x))
  have hs : ∀v j,Stable (fun x => H x v j) := stable_states (I:=I) g A k (fun x => lhs (u x)) f
    (fun z => stable_coordinate (I:=I) (Sum.inl ⟨Sum.inl z.1,z.2⟩)) (fun v l => stable_coordinate (I:=I) (Sum.inr (v,l)))
  have out (X : Nodes n) : Stable (fun x => readout g (f x) A k (u x) X j) :=
    stable_bank _ _ H (fun c l => stable_coordinate (I:=I) (Sum.inl ⟨Sum.inr (c,false),l⟩))
      (fun c => (stable_const (biasScale n d A k)).mul (stable_coordinate (I:=I) (Sum.inl ⟨Sum.inr (c,true),(0:Fin 1)⟩))) hs X j
  exact (out g.left).sub (out g.right)

/-- With a bounded feature box and fixed graph size, a single finite Lipschitz
constant works for all graph structures and all their features. -/
theorem response_lipschitz (n d k : ℕ) (A : ℝ) :
    ∃L : ℝ,0<L ∧ ∀g : Shape n,∀f : Node n→Vec d,(∀i j,|f i j|≤A) →
      ∀u v : Raw (total n d k),(∀i,|u i|≤1) → (∀i,|v i|≤1) → ∀r : ℝ,0≤r →
      (∀i,|u i-v i|≤r) → ∀j,|response g f A k u j-response g f A k v j|≤L*r := by
  classical
  let R := max 1 A
  have r0 : 0≤R := zero_le_one.trans (le_max_left _ _)
  choose B nn _ lip using (fun z : Shape n × Channel n => stable_output z.1 A k z.2 R r0)
  letI := Fintype.ofFinite (Shape n)
  let M := ∑z,B z
  have pos : 0≤M := sum_nonneg fun z _ => nn z
  refine ⟨1+M,by linarith,?_⟩; intro g f bd u v ub vb r rr same j
  let F (v : Raw (total n d k)) := Sum.elim v (fun z : Node n × Fin d => f z.1 z.2)
  have bounded (v : Raw (total n d k)) (hv : ∀i,|v i|≤1) (z) : |F v z|≤R := by
    cases z with
    | inl i => exact (hv i).trans (le_max_left _ _)
    | inr i => exact (bd _ _).trans (le_max_right _ _)
  have near (z) : |F u z-F v z|≤r := by cases z with
    | inl i => exact same i
    | inr i => simpa [F] using rr
  have s := lip (g,j) (F u) (F v) (bounded u ub) (bounded v vb) r rr near
  have le : B (g,j)≤M := single_le_sum (fun z _ => nn z) (mem_univ _)
  exact s.trans (mul_le_mul_of_nonneg_right (by linarith) rr)
theorem proper_coordinates {P} {u : Raw P} (h : proper u) (i) : |u i|≤1 := by
  have a := h i.1
  by_cases b : P.bias i.1
  · simp only [b,Bool.true_eq,ite_true] at a; have e := a i.2; linarith
  · exact (coord_len (row u i.1) i.2).trans (show len (row u i.1)≤1 from (show len (row u i.1)=1 by simpa [b] using a).le)
theorem normalized_coordinates {P} {u : Raw P} (h : u∈domain P) (i) : |normalized u i|≤1 := by
  by_cases b : P.bias i.1
  · simpa [normalized,b] using domain_unit h i
  · by_cases z : row u i.1=0
    · simp [normalized,b,z,direction,len]
    · simpa [normalized,b,direction_unit z] using coord_len (direction (row u i.1)) i.2
def energy {d} (p : ℝ) (v : Vec d) : ℝ := ∑j,|v j|^p
def expected {n d} (g : Shape n) (f : Node n→Vec d) (A p : ℝ) (k : ℕ) :=
  ∫⁻u,ENNReal.ofReal (energy p (response g f A k (normalized u))) ∂draws (total n d k)
theorem gain_coordinate {h} (wh : 0<h) (v : Vec h) {C D : ℝ} (cp : 0<C) (e : D≤C*len v) :
    ∃j,D/(C*h)≤|v j| := by
  letI : Nonempty (Fin h) := ⟨⟨0,wh⟩⟩
  obtain ⟨j,_,maximal⟩ := exists_max_image univ (fun j => |v j|) univ_nonempty
  refine ⟨j,(div_le_iff₀ (mul_pos cp (by exact_mod_cast wh))).mpr ?_⟩
  calc
    _ ≤ _ := e
    _ ≤ C*(h*|v j|) := mul_le_mul_of_nonneg_left (len_le _ (abs_nonneg _) (fun i => maximal i (mem_univ _))) cp.le
    _ = _ := by ring

/-- Polynomial lower separation in expected p-th power, for the linear-combine
ReLU-sum network and the recursively padded tree-matching distance. The law
normalizes independent uniform unit-ball projections and leaves scalar uniform
biases linear on their bounded intervals. -/
theorem wide_separation {n d : ℕ} (hn : 0<n) (hd : 0<d) (k : ℕ) {A p : ℝ} (a0 : 0≤A) (hp : 1≤p)
    (w : ℕ→ℝ) (w0 : ∀j,0≤w j) :
    ∃c : ℝ,0<c ∧ ∀g : Shape n,∀f : Node n→Vec d,(∀i j,|f i j|≤A) →
      ENNReal.ofReal (c*(tmd g f w k)^(p+axes (total n d k)))≤expected g f A p k := by
  classical
  let P := total n d k
  let H := (width n : ℝ)
  have Hpos : 0<H := by dsimp [H,width]; positivity
  obtain ⟨C,cp,deter⟩ := separate_graphs hn hd a0 w w0 k
  obtain ⟨L,lp,stability⟩ := response_lipschitz n d k A
  let s := 1/(2*C*H)
  have sp : 0<s := by dsimp [s]; positivity
  let cap := (n:ℝ)*|diameter n d A w k|
  have cz : 0≤cap := by dsimp [cap]; positivity
  let δ := min (maxRadius P/(cap+1)) (s/(L*inflation P))
  have dp : 0<δ := lt_min (div_pos (radius_pos _) (by linarith)) (div_pos sp (mul_pos lp (inflation_pos _)))
  let N := Fintype.card (Idx P)
  let c := s^p*(2*δ)^N/mass P
  refine ⟨c,div_pos (mul_pos (Real.rpow_pos_of_pos sp _) (pow_pos (by positivity) _)) (mass_pos _),?_⟩
  intro g f bound
  let D := tmd g f w k
  have nd : 0≤D := matching_nonneg (fun i j => (tree_bounds g f a0 bound w w0 k i j).1) _ _
  have upper : D≤cap := matching_bounded (abs_nonneg _) (fun i j =>
    (tree_bounds g f a0 bound w w0 k i j).2.trans (le_abs_self _)) _ _
  by_cases dz : D=0
  · change ENNReal.ofReal (c*D^(p+axes P))≤_
    have power : 0<p+axes P := by linarith [axes_nonneg P]
    simp [dz,Real.zero_rpow power.ne']
  have dpos := lt_of_le_of_ne nd (Ne.symm dz)
  let r := δ*D
  have r0 : 0≤r := mul_nonneg dp.le nd
  have rs : r≤maxRadius P := by
    have h := (le_div_iff₀ (show 0<cap+1 by linarith)).mp (min_le_left (maxRadius P/(cap+1)) (s/(L*inflation P)))
    exact (mul_le_mul_of_nonneg_left (show D≤cap+1 by linarith) dp.le).trans h
  obtain ⟨u,properu,uv⟩ := deter g f bound
  obtain ⟨i,big⟩ := gain_coordinate (by dsimp [width]; omega) (response g f A k u) cp uv
  have big' : 2*(s*D)≤|response g f A k u i| := by convert big using 1; dsimp [s,H]; ring
  let boxU := box (center u) r
  have localBound (x : Raw P) (hx : x∈boxU) : (s*D)^p≤energy p (response g f A k (normalized x)) := by
    obtain ⟨inside,near⟩ := near_center properu r0 rs hx
    have infpos := inflation_pos P
    have l := stability g f bound (normalized x) u (normalized_coordinates inside) (proper_coordinates properu)
      (inflation P*r) (mul_nonneg infpos.le r0) near i
    have dr := (le_div_iff₀ (mul_pos lp infpos)).mp (min_le_right (maxRadius P/(cap+1)) (s/(L*inflation P)))
    have cost : L*(inflation P*r)≤s*D := by
      calc _ = (δ*(L*inflation P))*D := by dsimp [r]; ring
           _ ≤ _ := mul_le_mul_of_nonneg_right dr nd
    have ab := abs_sub_abs_le_abs_sub (response g f A k u i) (response g f A k (normalized x) i)
    rw [abs_sub_comm (response g f A k u i)] at ab
    have good : s*D≤|response g f A k (normalized x) i| := by linarith
    exact (Real.rpow_le_rpow (mul_nonneg sp.le nd) good (by linarith)).trans
      (single_le_sum (fun j _ => Real.rpow_nonneg (abs_nonneg (response g f A k (normalized x) j)) p) (mem_univ i))
  have prob := box_mass properu r0 rs
  have eq : c*D^(p+axes P)=(s*D)^p*((2*r)^N/mass P) := by
    dsimp [c,r,axes,N]; rw [Real.rpow_add dpos,Real.rpow_natCast,Real.mul_rpow sp.le nd]
    rw [show 2*(δ*D)=(2*δ)*D by ring,mul_pow]; ring
  change ENNReal.ofReal (c*D^(p+axes P))≤_
  rw [eq,ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg sp.le nd) p),← prob]
  rw [← lintegral_indicator_const (μ:=draws P) (show MeasurableSet boxU from measurableSet_Icc)]
  apply lintegral_mono; intro x
  by_cases hx : x∈boxU
  · simpa [hx] using ENNReal.ofReal_le_ofReal (localBound x hx)
  · simp [hx]

/-- A graph of at most n vertices with d real-valued features on each vertex. -/
structure Featured (n d : ℕ) where
  size : ℕ
  bound : size ≤ n
  graph : SimpleGraph (Fin size)
  data : Fin size → Vec d
def leftLabel {n m} (h : m≤n) (i : Fin m) : Node n :=
  ⟨i.val, (i.isLt.trans_le h).trans_le (Nat.le_trans (Nat.le_add_right n n) (Nat.le_of_eq (two_mul n).symm))⟩
def rightLabel {n m} (h : m≤n) (i : Fin m) : Node n :=
  ⟨n+i.val, (Nat.add_lt_add_left (i.isLt.trans_le h) n).trans_le (Nat.le_of_eq (two_mul n).symm)⟩
def listNeighbors {n d} (G : Featured n d) (label : Fin G.size → Node n)
    (i : Fin G.size) : Nodes n := by
  classical
  let vs := G.graph.neighborFinset i
  have small : vs.card ≤ n := (Finset.card_le_univ vs).trans (by simpa using G.bound)
  exact ⟨vs.card,small,fun j => label (vs.orderEmbOfFin rfl j)⟩
def pairNode {n d} {X : Type} (G H : Featured n d) (l : Fin G.size → X)
    (r : Fin H.size → X) (fallback : X) (i : Node n) : X :=
  if a : i.val < G.size then l ⟨i.val,a⟩
  else if b : n ≤ i.val ∧ i.val-n < H.size then r ⟨i.val-n,b.2⟩ else fallback
def pairShape {n d} (G H : Featured n d) : Shape n :=
  ⟨pairNode G H (listNeighbors G (leftLabel G.bound)) (listNeighbors H (rightLabel H.bound)) empty,
    ⟨G.size,G.bound,leftLabel G.bound⟩,⟨H.size,H.bound,rightLabel H.bound⟩⟩
def pairData {n d} (G H : Featured n d) := pairNode G H G.data H.data 0

/-- Width 2n+2 separates all pairs of bounded-feature graphs of size at most n
in expectation. A single positive constant works across the entire graph class. -/
theorem graph_separation {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (k : ℕ) {A p : ℝ}
    (a0 : 0 ≤ A) (hp : 1 ≤ p) (w : ℕ → ℝ) (w0 : ∀j,0 ≤ w j) :
    ∃ c : ℝ, 0 < c ∧ ∀ G H : Featured n d,
      (∀ i j, |G.data i j| ≤ A) → (∀ i j, |H.data i j| ≤ A) →
      ENNReal.ofReal (c * (tmd (pairShape G H) (pairData G H) w k)^(p+axes (total n d k))) ≤
        expected (pairShape G H) (pairData G H) A p k := by
  obtain ⟨c,cp,e⟩ := wide_separation hn hd k a0 hp w w0
  refine ⟨c,cp,?_⟩
  intro G H gb hb
  apply e
  intro i j
  unfold pairData pairNode
  split
  · exact gb _ _
  · split
    · exact hb _ _
    · simpa using a0

/-- A compact set of input features admits one bounded initialization regime and a
uniform positive separation constant across every pair of featured graphs. -/
theorem compact_graph_separation {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (k : ℕ) {p : ℝ}
    (hp : 1 ≤ p) (w : ℕ → ℝ) (w0 : ∀j,0 ≤ w j) (S : Set (Vec d)) (hc : IsCompact S) :
    ∃ A c : ℝ, 0 ≤ A ∧ 0 < c ∧ ∀ G H : Featured n d,
      (∀ i,G.data i ∈ S) → (∀ i,H.data i ∈ S) →
      ENNReal.ofReal (c * (tmd (pairShape G H) (pairData G H) w k)^(p+axes (total n d k))) ≤
        expected (pairShape G H) (pairData G H) A p k := by
  obtain ⟨R,r⟩ := hc.isBounded.exists_norm_le
  obtain ⟨c,cp,main⟩ := graph_separation hn hd k (le_max_left 0 R) hp w w0
  refine ⟨max 0 R,c,le_max_left _ _,cp,?_⟩
  have coord (x : Vec d) (h : x ∈ S) (j : Fin d) : |x j| ≤ max 0 R :=
    (norm_le_pi_norm x j).trans ((r x h).trans (le_max_right _ _))
  exact fun G H g h => main G H (fun i j => coord _ (g i) j) (fun i j => coord _ (h i) j)

end
end WideGraph
