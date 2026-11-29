module

public import SolvedProblems.ResistanceRefinement
public import SolvedProblems.ResistanceSoundness
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace GistResistance

open ResistanceLifts
open scoped Matrix

abbrev V := Fin 11
def hub : V := 10
def kind (x : V) : Bool := x == hub
def representative (x : V) : V := if kind x then hub else 0

/-- The hub is adjacent to every rim vertex. The other edges form one cycle of
length 10 or two cycles of length 5. -/
def link (t : Bool) (x y : V) : Bool :=
  x != y && (kind x || kind y ||
    ((!t || x.val/5 == y.val/5) &&
      ((x.val+1) % (if t then 5 else 10) == y.val % (if t then 5 else 10) ||
       (y.val+1) % (if t then 5 else 10) == x.val % (if t then 5 else 10))))

theorem link_symm : ∀ t x y, link t x y = link t y x := of_decide_eq_true rfl
theorem link_irrefl (t x) : link t x x = false := by simp [link]

def cone (t : Bool) : SimpleGraph V where
  Adj x y := link t x y = true
  symm := ⟨fun x y h => (link_symm t x y) ▸ h⟩
  loopless := ⟨fun x => by simp [link_irrefl]⟩

instance (t) : DecidableRel (cone t).Adj := fun x y => inferInstanceAs (Decidable (link t x y = true))

theorem hub_links : ∀ t x, x ≠ hub → link t x hub = true := by decide +kernel

theorem connected (t) : (cone t).Connected := by
  constructor
  intro x y
  have reaches (v : V) : (cone t).Reachable v hub := by
    by_cases h : v = hub
    · exact h ▸ SimpleGraph.Reachable.refl _
    · exact (show (cone t).Adj v hub from hub_links t v h).reachable
  exact (reaches x).trans (reaches y).symm

def d (t : Bool) (x y : V) : ℕ := if x=y then 0 else if link t x y then 1 else 2

theorem true_distance (t : Bool) (x y : V) : (cone t).dist x y = d t x y := by
  by_cases e : x=y
  · subst y; simp [d]
  by_cases h : link t x y = true
  · simpa [d,e,h] using (SimpleGraph.dist_eq_one_iff_adj.mpr (show (cone t).Adj x y from h))
  have ex : x ≠ hub := fun eq => h (by rw [eq,link_symm]; exact hub_links t y (fun ey => e (eq.trans ey.symm)))
  have ey : y ≠ hub := fun eq => h (by rw [eq]; exact hub_links t x ex)
  have common : ((cone t).commonNeighbors x y).Nonempty :=
    ⟨hub,(show (cone t).Adj x hub from hub_links t x ex),(show (cone t).Adj y hub from hub_links t y ey)⟩
  have ed := SimpleGraph.edist_eq_two_iff.mpr ⟨e,h,common⟩
  simp [SimpleGraph.dist,ed,d,e,h]

/-- All nine cells of the ordered distance-intersection table, with source and partner
types and endpoint distance. Truncation at any radius only forgets data. -/
def signature (D : V → V → ℕ) (u v : V) : Bool × Bool × ℕ × List ℕ :=
  (kind u,kind v,D u v,(List.range 9).map fun i =>
    ((List.finRange 11).filter fun w => D u w == i/3 && D v w == i%3).length)

def permute (t : Bool) (u : V) : V → V :=
  if t then
    (![![0,1,2,8,9,3,4,5,6,7,10],
      ![1,0,9,2,8,3,4,5,6,7,10],
      ![2,1,0,9,8,3,4,5,6,7,10],
      ![2,8,1,0,9,3,4,5,6,7,10],
      ![1,2,8,9,0,3,4,5,6,7,10],
      ![3,4,5,6,7,0,1,2,8,9,10],
      ![3,4,5,6,7,1,0,9,2,8,10],
      ![3,4,5,6,7,2,1,0,9,8,10],
      ![3,4,5,6,7,2,8,1,0,9,10],
      ![3,4,5,6,7,1,2,8,9,0,10],
      ![0,1,2,3,4,5,6,7,8,9,10]] : V → V → V) u

  else
    (![![0,1,2,3,4,5,6,7,8,9,10],
      ![1,0,9,2,3,4,5,6,7,8,10],
      ![2,1,0,9,8,3,4,5,6,7,10],
      ![3,2,1,0,9,8,4,5,6,7,10],
      ![3,4,2,1,0,9,8,5,6,7,10],
      ![3,4,5,2,1,0,9,8,6,7,10],
      ![3,4,5,6,2,1,0,9,8,7,10],
      ![3,4,5,6,7,2,1,0,9,8,10],
      ![2,3,4,5,6,7,8,1,0,9,10],
      ![1,2,3,4,5,6,7,8,9,0,10],
      ![0,1,2,3,4,5,6,7,8,9,10]] : V → V → V) u

def unpermute (t : Bool) (u : V) : V → V :=
  if t then
    (![![0,1,2,5,6,7,8,9,3,4,10],
      ![1,0,3,5,6,7,8,9,4,2,10],
      ![2,1,0,5,6,7,8,9,4,3,10],
      ![3,2,0,5,6,7,8,9,1,4,10],
      ![4,0,1,5,6,7,8,9,2,3,10],
      ![5,6,7,0,1,2,3,4,8,9,10],
      ![6,5,8,0,1,2,3,4,9,7,10],
      ![7,6,5,0,1,2,3,4,9,8,10],
      ![8,7,5,0,1,2,3,4,6,9,10],
      ![9,5,6,0,1,2,3,4,7,8,10],
      ![0,1,2,3,4,5,6,7,8,9,10]] : V → V → V) u

  else
    (![![0,1,2,3,4,5,6,7,8,9,10],
      ![1,0,3,4,5,6,7,8,9,2,10],
      ![2,1,0,5,6,7,8,9,4,3,10],
      ![3,2,1,0,6,7,8,9,5,4,10],
      ![4,3,2,0,1,7,8,9,6,5,10],
      ![5,4,3,0,1,2,8,9,7,6,10],
      ![6,5,4,0,1,2,3,9,8,7,10],
      ![7,6,5,0,1,2,3,4,9,8,10],
      ![8,7,0,1,2,3,4,5,6,9,10],
      ![9,0,1,2,3,4,5,6,7,8,10],
      ![0,1,2,3,4,5,6,7,8,9,10]] : V → V → V) u

set_option maxRecDepth 50000 in
theorem inverse_left : ∀ t u v, unpermute t u (permute t u v) = v := by decide +kernel
set_option maxRecDepth 50000 in
theorem inverse_right : ∀ t u v, permute t u (unpermute t u v) = v := by decide +kernel

def rowPerm (t : Bool) (u : V) : V ≃ V :=
  ⟨permute t u,unpermute t u,inverse_left t u,inverse_right t u⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem tables_match : ∀ t u v,
    signature (d t) u v = signature (d false) (representative u) (permute t u v) := by
  decide +kernel

theorem representative_kind : ∀ x, kind (representative x) = kind x := by decide +kernel

theorem representative_idem : ∀ x, representative (representative x) = representative x := by decide +kernel

set_option maxRecDepth 50000 in
theorem perm_type : ∀ t u v, representative (permute t u v) = representative v := by decide +kernel

/-- Any recoding of the intersection signatures, including restricting their radii,
leaves all refinement rounds identical across the two graphs. -/
theorem gist_equal {D A : Type} (label : (Bool × Bool × ℕ × List ℕ) → D) (init : Bool → A)
    (n : ℕ) :
    histogram (refine (fun u v => label (signature (cone false).dist u v)) (fun v => init (kind v)) n) =
    histogram (refine (fun u v => label (signature (cone true).dist u v)) (fun v => init (kind v)) n) := by
  let h t := refine (fun u v => label (signature (d t) u v)) (fun v => init (kind v))
  have uniform (k : ℕ) (t : Bool) (u : V) : h t k u = h false k (representative u) := by
    induction k generalizing t u with
    | zero => exact congrArg init (representative_kind u).symm
    | succ k ih =>
      apply Prod.ext (ih t u)
      let f (w : V) := (label (signature (d false) (representative u) w), h false k w)
      change histogram (fun w : V => (label (signature (d t) u w),h t k w)) = histogram f
      rw [← histogram_perm (rowPerm t u) f]
      apply congrArg histogram
      funext v
      apply Prod.ext (congrArg label (tables_match t u v))
      exact (ih t v).trans (by rw [← perm_type t u v]; exact (ih false (permute t u v)).symm)
  have hd t : (cone t).dist = d t := funext fun x => funext fun y => true_distance t x y
  rw [hd false,hd true]
  apply congrArg histogram
  funext v
  exact (uniform n false v).trans (uniform n true v).symm

def adjacentSet (t : Bool) (x : V) : Finset V := Finset.univ.filter (fun y => link t x y = true)

theorem adjacentSet_eq (t : Bool) (x : V) : adjacentSet t x = (cone t).neighborFinset x := by
  ext y
  rw [SimpleGraph.mem_neighborFinset]
  exact (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ y)))

/-- Grounded Green matrix multiplied by 275. The hub is the ground node. -/
def green (t : Bool) (x y : V) : ℤ :=
  if kind x || kind y then 0 else
    if t then
      if x.val/5 = y.val/5 then
        (![125,50,25,25,50] : Fin 5 → ℤ) ⟨(x.val+5-y.val)%5,Nat.mod_lt _ (by decide)⟩
      else 0
    else (![123,47,18,7,3,2,3,7,18,47] : Fin 10 → ℤ) ⟨(x.val+10-y.val)%10,Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem column : ∀ t x z, ((adjacentSet t x).card : ℤ)*green t x z -
    ∑ y ∈ adjacentSet t x, green t y z =
      (if x=z then 275 else 0) - (if x=hub then 275 else 0) := by decide +kernel

theorem column_real (t : Bool) (x z : V) :
    ((cone t).lapMatrix ℝ *ᵥ (fun y => (green t y z : ℝ))) x =
      (if x=z then 275 else 0) - (if x=hub then 275 else 0) := by
  have h := column t x z
  rw [adjacentSet_eq,SimpleGraph.card_neighborFinset_eq_degree] at h
  rw [SimpleGraph.lapMatrix_mulVec_apply]
  split_ifs at h ⊢ <;> exact_mod_cast h

def numerator (t : Bool) (a b : V) : ℤ :=
  green t a a - green t a b - (green t b a - green t b b)

theorem resistance_value (t : Bool) (a b : V) :
    resistance (cone t) a b = (numerator t a b : ℝ) / 275 := by
  let col (z : V) := fun x => (green t x z : ℝ)
  let u : V → ℝ := (275 : ℝ)⁻¹ • (col a - col b)
  have hu : UnitPotential (cone t) a b u := by
    unfold UnitPotential
    rw [show (fun i j => Classical.propDecidable ((cone t).Adj i j)) =
      (inferInstance : DecidableRel (cone t).Adj) from Subsingleton.elim _ _]
    rw [show u = (275 : ℝ)⁻¹ • (col a - col b) from rfl,Matrix.mulVec_smul,Matrix.mulVec_sub]
    ext x
    simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,col]
    rw [column_real,column_real]
    split_ifs <;> norm_num
  rw [resistance_of_potential (connected t a b) hu]
  simp only [u,col,numerator,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,Int.cast_sub]
  ring

set_option maxRecDepth 50000 in
theorem missing_value : numerator false hub 0 = 123 ∧ ∀ x y, numerator true x y ≠ 123 := by decide +kernel

/-- The first resistance histogram already distinguishes the cone graphs. -/
theorem resistance_distinguishes :
    histogram (refine (resistance (cone false)) (fun _ => ()) 1) ≠
    histogram (refine (resistance (cone true)) (fun _ => ()) 1) := by
  intro h
  let a := refine (resistance (cone false)) (fun _ => ()) 1 hub
  have mem : a ∈ histogram (refine (resistance (cone false)) (fun _ => ()) 1) :=
    Multiset.mem_map.mpr ⟨hub,Finset.mem_val.mpr (Finset.mem_univ _),rfl⟩
  rw [h] at mem
  obtain ⟨x,_,hx⟩ := Multiset.mem_map.mp mem
  have value : (resistance (cone false) hub 0,()) ∈ a.2 :=
    Multiset.mem_map.mpr ⟨(0 : V),Finset.mem_val.mpr (Finset.mem_univ _),rfl⟩
  rw [← hx] at value
  change (resistance (cone false) hub 0,()) ∈ Multiset.map (fun w : V => (resistance (cone true) x w,())) (Finset.univ : Finset V).val at value
  obtain ⟨y,_,hy⟩ := Multiset.mem_map.mp value
  have eq : resistance (cone true) x y = resistance (cone false) hub 0 := congrArg Prod.fst hy
  rw [resistance_value,resistance_value,missing_value.1] at eq
  have casted : (numerator true x y : ℝ) = (123 : ℝ) := by push_cast at eq; linarith
  exact missing_value.2 x y (by exact_mod_cast casted)

/-- The full ordered GIST table fails to see a pair that actual current-flow resistances
distinguish on the first round. Both graphs are connected finite simple graphs. -/
theorem separation : ∃ G H : SimpleGraph V, G.Connected ∧ H.Connected ∧
    (∀ n, histogram (refine (signature G.dist) (fun _ => ()) n) =
      histogram (refine (signature H.dist) (fun _ => ()) n)) ∧
    histogram (refine (resistance G) (fun _ => ()) 1) ≠
      histogram (refine (resistance H) (fun _ => ()) 1) := by
  exact ⟨cone false,cone true,connected false,connected true,
    fun n => gist_equal id (fun _ => ()) n,resistance_distinguishes⟩

end GistResistance
