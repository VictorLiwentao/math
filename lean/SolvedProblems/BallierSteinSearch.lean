module
public import SolvedProblems.BallierSteinHNN
public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.Data.Nat.Find
@[expose] public section
namespace BallierStein.Search

/-- Enumerate functions on a finite listed domain by successively setting their values. -/
def assignments {I V : Type*} [DecidableEq I] (values : List V) (initial : V) :
    List I → List (I → V)
  | [] => [fun _ => initial]
  | i::is => (assignments values initial is).flatMap (fun f => values.map (Function.update f i))

theorem assignments_complete {I V : Type*} [DecidableEq I] (values : List V)
    (exhaust : ∀ v, v∈values) (initial : V) (indices : List I) (f : I → V) :
    ∃ h ∈ assignments values initial indices, ∀ i ∈ indices, h i = f i := by
  induction indices with
  | nil => exact ⟨_,List.mem_singleton_self _,fun _ hi => (List.not_mem_nil hi).elim⟩
  | cons i is ih =>
    obtain ⟨h,mem,agree⟩ := ih
    refine ⟨Function.update h i (f i),List.mem_flatMap.mpr ⟨h,mem,List.mem_map_of_mem (exhaust _)⟩,?_⟩
    intro j hj
    by_cases e : j=i
    · simp [e]
    · simp [Function.update_of_ne e,agree j ((List.mem_cons.mp hj).resolve_left e)]

theorem assignments_mem {I V : Type*} [DecidableEq I] (values : List V)
    (exhaust : ∀ v, v∈values) (initial : V) (indices : List I) (all : ∀ i,i∈indices)
    (f : I → V) : f∈assignments values initial indices := by
  obtain ⟨h,mem,ag⟩ := assignments_complete values exhaust initial indices f
  exact (funext (fun i=>ag i (all i))) ▸ mem

abbrev Site (n : ℕ) := Fin (n+1)

structure Table (K A : Type*) (n : ℕ) where
  unit : Site n
  mul : Site n × Site n → Site n
  inv : Site n → Site n
  base : K → Site n
  time : Site n
  color : Site n → A

variable {K A : Type} [Group K] [Fintype K] [DecidableEq K] [Fintype A]
variable (C D : Subgroup K) (θ : C ≃* D) (inside : (K → A) → Prop) (edge : A → A → Prop)

def Table.Valid {n} (v : Table K A n) : Prop :=
  (∀ x y z, v.mul (v.mul (x,y),z) = v.mul (x,v.mul (y,z))) ∧
  (∀ x,v.mul (v.unit,x)=x) ∧ (∀ x,v.mul (v.inv x,x)=v.unit) ∧
  v.base 1 = v.unit ∧ (∀ x y,v.base (x*y)=v.mul (v.base x,v.base y)) ∧
  (∀ c : C,v.mul (v.time,v.base c) = v.mul (v.base (θ c),v.time)) ∧
  ∀ h,inside (fun k=>v.color (v.mul (h,v.base k))) ∧ edge (v.color h) (v.color (v.mul (h,v.time)))

instance {n} (v : Table K A n) [Fintype C] [DecidablePred inside] [DecidableRel edge] :
    Decidable (v.Valid C D θ inside edge) := by unfold Table.Valid; infer_instance

def enumerate (ks : List K) (colors : List A) (n : ℕ) : List (Table K A n) := do
  let sites := List.finRange (n+1)
  let c₀ ← colors
  let color ← assignments colors c₀ sites
  let unit ← sites
  let mul ← assignments sites 0 (sites.product sites)
  let inv ← assignments sites 0 sites
  let base ← assignments sites 0 ks
  let time ← sites
  return ⟨unit,mul,inv,base,time,color⟩

omit [Group K] [Fintype K] [Fintype A] in
theorem enumerates (ks : List K) (ks_all : ∀ k,k∈ks) (colors : List A) (cs_all : ∀ c,c∈colors)
    (n : ℕ) (v : Table K A n) : v∈enumerate ks colors n := by
  rcases v with ⟨unit,mul,inv,base,time,color⟩
  let sites := List.finRange (n+1)
  have all (i : Site n) : i∈sites := List.mem_finRange i
  have prod (p : Site n × Site n) : p∈sites.product sites := List.mem_product.mpr ⟨all _,all _⟩
  change _ ∈ colors.flatMap _
  apply List.mem_flatMap.mpr
  refine ⟨color 0,cs_all _,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨color,assignments_mem _ cs_all _ sites all _,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨unit,all _,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨mul,assignments_mem sites all 0 _ prod _,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨inv,assignments_mem sites all 0 sites all _,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨base,assignments_mem sites all 0 ks ks_all _,?_⟩
  exact List.mem_flatMap.mpr ⟨time,all _,List.mem_singleton_self _⟩

variable {C D θ inside edge}

theorem table_exists (h : Nonempty (Stage.Counts C D θ inside edge)) :
    ∃ (n : ℕ) (v : Table K A n), v.Valid C D θ inside edge := by
  classical
  obtain ⟨Q,gQ,finQ,π,_,x,sat⟩ := Stage.hnn_quotient_of_counts h.some
  let _ : Fintype Q := Fintype.ofFinite Q
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α:=Q))
  let e : Q ≃ Site n := Fintype.equivFinOfCardEq hn
  let v : Table K A n := ⟨e 1,fun ij => e (e.symm ij.1 * e.symm ij.2),fun i=>e (e.symm i)⁻¹,
    fun k=>e (π (HNNExtension.of k)),e (π HNNExtension.t),fun i=>x (e.symm i)⟩
  refine ⟨n,v,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j k; simp [v,mul_assoc]
  · intro i; simp [v]
  · intro i; simp [v]
  · simp [v]
  · intro k l; simp [v]
  · intro c; simp only [v,Equiv.symm_apply_apply,←map_mul,HNNExtension.t_mul_of]
  · intro i; simpa only [v,Equiv.symm_apply_apply] using sat (e.symm i)

variable (C D θ inside edge)
variable [Fintype C] [DecidablePred inside] [DecidableRel edge]

/-- Search the finite group, generator-image and colouring tables of one order.
The dependent result retains the proof of all the tested relations. -/
def searchAt (ks : List K) (colors : List A) (n : ℕ) :
    Option {v : Table K A n // v.Valid C D θ inside edge} :=
  (enumerate ks colors n).findSome? (fun v=>if h : v.Valid C D θ inside edge then some ⟨v,h⟩ else none)

theorem search_succeeds (ks : List K) (ks_all : ∀ k,k∈ks) (colors : List A) (cs_all : ∀ c,c∈colors)
    (h : Nonempty (Stage.Counts C D θ inside edge)) :
    ∃ n,(searchAt C D θ inside edge ks colors n).isSome := by
  obtain ⟨n,v,good⟩ := table_exists h
  refine ⟨n,List.findSome?_isSome_iff.mpr ⟨v,enumerates ks ks_all colors cs_all n v,?_⟩⟩
  simp [good]

/-- Extract a marked finite group and legal colouring by an executable, proved
terminating search. Classical choices in the existence proof are erased. -/
def extract (ks : List K) (ks_all : ∀ k,k∈ks) (colors : List A) (cs_all : ∀ c,c∈colors)
    (h : Nonempty (Stage.Counts C D θ inside edge)) :
    (n : ℕ) × {v : Table K A n // v.Valid C D θ inside edge} :=
  let found := search_succeeds C D θ inside edge ks ks_all colors cs_all h
  ⟨Nat.find found, (searchAt C D θ inside edge ks colors (Nat.find found)).get (Nat.find_spec found)⟩

end BallierStein.Search
