module

public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases

@[expose] public section

section

open scoped Matrix

namespace ResistanceLifts

/-- The two sheets over each vertex of the 39-vertex base graph. -/
abbrev Vertex := Fin 39 × Bool

/-- Literal signatures keep the old color and the multiset of labeled neighbors' colors.
Every vertex occurs in the multiset, including the vertex at distance zero. -/
def Color (D A : Type u) : ℕ → Type u
  | 0 => A
  | n + 1 => Color D A n × Multiset (D × Color D A n)

/-- The histogram of a vertex labeling, with one occurrence per vertex. -/
def histogram {V A : Type*} [Fintype V] (f : V → A) : Multiset A :=
  (Finset.univ : Finset V).val.map f

def refine {V : Type*} {D A : Type u} [Fintype V] (dist : V → V → D) (initial : V → A) :
    (n : ℕ) → V → Color D A n
  | 0, v => initial v
  | n + 1, v => (refine dist initial n v, histogram fun w => (dist v w, refine dist initial n w))

/-- Kirchhoff's equations for one unit of current injected at `a` and removed at `b`
with a unit conductance on each edge. -/
noncomputable def UnitPotential {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a b : V) (u : V → ℝ) : Prop := by
  classical
  exact G.lapMatrix ℝ *ᵥ u = fun i => (if i = a then 1 else 0) - (if i = b then 1 else 0)

/-- Effective resistance is the voltage drop under a unit current. The fallback is
only relevant if Kirchhoff's equations are insoluble, e.g. in disconnected graphs. -/
noncomputable def resistance {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a b : V) : ℝ := by
  classical
  exact if h : ∃ u, UnitPotential G a b u then h.choose a - h.choose b else 0

/-- The characteristic polynomial records the full ordinary Laplacian spectrum
with multiplicities. -/
noncomputable def laplacianPolynomial {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Polynomial ℝ := by
  classical
  exact (G.lapMatrix ℝ).charpoly

end ResistanceLifts

end

section

namespace ResistanceLifts

/-- Relabeling a finite vertex set leaves its color histogram unchanged. -/
theorem histogram_perm {V A : Type*} [Fintype V] (e : V ≃ V) (f : V → A) :
    histogram (fun w => f (e w)) = histogram f := by
  change Finset.univ.val.map (f ∘ e) = _
  rw [← Multiset.map_map]
  change (Finset.univ.map e.toEmbedding).val.map f = _
  rw [Finset.map_univ_equiv]
  rfl

/-- Independently exchange the two sheets over any chosen set of base vertices. -/
def sheetPermutation (swap : Fin 39 → Bool) : Vertex ≃ Vertex where
  toFun x := (x.1, xor x.2 (swap x.1))
  invFun x := (x.1, xor x.2 (swap x.1))
  left_inv x := by rcases x with ⟨a,e⟩; cases e <;> cases h : swap a <;> simp [h]
  right_inv x := by rcases x with ⟨a,e⟩; cases e <;> cases h : swap a <;> simp [h]

/-- Paired distances suffice for every refinement depth, even starting with
arbitrary (and possibly all distinct) base-fiber colors. -/
theorem refine_of_fiber_pairs {D A : Type} (d : Bool → Vertex → Vertex → D)
    (pairs : ∀ t a b e, ∃ flip : Bool, ∀ s : Bool,
      d t (a,e) (b,s) = d false (a,false) (b,xor s flip))
    (f : Fin 39 → A) (n : ℕ) (t : Bool) (a : Fin 39) (e : Bool) :
    refine (d t) (fun x => f x.1) n (a,e) = refine (d false) (fun x => f x.1) n (a,false) := by
  classical
  induction n generalizing t a e with
  | zero => rfl
  | succ n ih =>
    apply Prod.ext (ih _ _ _)
    let swap (b : Fin 39) := (pairs t a b e).choose
    let perm := sheetPermutation swap
    let label (w : Vertex) := (d false (a,false) w, refine (d false) (fun x => f x.1) n w)
    change histogram (fun w : Vertex => (d t (a,e) w, refine (d t) (fun x => f x.1) n w)) = histogram label
    rw [← histogram_perm perm label]
    apply congrArg histogram
    funext ⟨b,s⟩
    change (_, _) = (d false (a,false) (b,xor s (swap b)), refine _ _ n (b,xor s (swap b)))
    exact Prod.ext ((pairs t a b e).choose_spec s) ((ih t b s).trans (ih false b _).symm)

end ResistanceLifts

end

section

namespace ResistanceLifts

/-- Number the three terminals first. Each side then contains four length-four
paths, with three fresh interior vertices on each path. -/
def base (n : ℕ) : Fin 39 := ⟨n % 39, Nat.mod_lt _ (by decide)⟩

def interior (s path pos : ℕ) : Fin 39 := base (3 + s * 12 + path * 3 + pos)

/-- The direct edge changes sheet on side zero exactly in the twisted graph. -/
def direct (twist : Bool) (s : ℕ) : Bool := twist && (s == 0)

/-- An explicit neighborhood list for the unweighted two-sheet lift. All sheet
changes on a long path are concentrated at its final edge. -/
def neighbors (t : Bool) (x : Vertex) : List Vertex :=
  let b := x.1.val
  let e := x.2
  if b < 3 then
    let prev := (b + 2) % 3
    [(base ((b+1)%3), xor e (direct t b)), (base prev, xor e (direct t prev))] ++
      (List.range 4).map (fun p => (interior b p 0, e)) ++
      (List.range 4).map (fun p => (interior prev p 2, xor e (!(direct t prev))))
  else
    let s := (b - 3) / 12
    let p := ((b - 3) / 3) % 4
    let k := (b - 3) % 3
    [(if k = 0 then base s else interior s p (k-1), e),
      if k = 2 then (base ((s+1)%3), xor e (!(direct t s))) else (interior s p (k+1), e)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem neighbors_valid : ∀ t : Bool, ∀ x : Vertex,
    (neighbors t x).Nodup ∧ x ∉ neighbors t x ∧
    ∀ y ∈ neighbors t x, x ∈ neighbors t y := by decide +kernel

def graph (t : Bool) : SimpleGraph Vertex where
  Adj x y := y ∈ neighbors t x
  symm := ⟨fun x y h => (neighbors_valid t x).2.2 y h⟩
  loopless := ⟨fun x => (neighbors_valid t x).2.1⟩

instance (t : Bool) : DecidableRel (graph t).Adj := fun _ _ => inferInstanceAs (Decidable (_ ∈ _))

theorem neighborFinset_eq (t : Bool) (v : Vertex) :
    (graph t).neighborFinset v = (neighbors t v).toFinset := by
  ext w
  rw [SimpleGraph.mem_neighborFinset, List.mem_toFinset]
  rfl

end ResistanceLifts

end

section

namespace ResistanceLifts

/-- The terminals met at either end of the long path containing `x`, and the
distance from its left end. A terminal has zero distance and both ends equal. -/
structure Ends where
  left : Vertex
  right : Vertex
  pos : ℕ

def ends (t : Bool) (x : Vertex) : Ends :=
  let b := x.1.val
  if b < 3 then ⟨x, x, 0⟩ else
    let s := (b-3)/12
    ⟨(base s, x.2), (base ((s+1)%3), xor x.2 (!(direct t s))), (b-3)%3 + 1⟩

def commonPath (x y : Vertex) : Bool :=
  3 ≤ x.1.val && 3 ≤ y.1.val && (x.1.val-3)/3 == (y.1.val-3)/3 && x.2 == y.2

/-- The terminal Schur complement is the Laplacian of the complete tripartite
K₂,₂,₂. Its inverse on zero-mean terminal loads, multiplied by 72. -/
def terminalGreen (x y : Vertex) : ℤ :=
  if x.1 != y.1 then -2 else if x.2 == y.2 then 13 else -5

/-- Green kernel multiplied by 1152. Linearly interpolate from each pair of
endpoints, then add the length-four Dirichlet kernel for a common path interior. -/
def green (t : Bool) (x y : Vertex) : ℤ :=
  let a := ends t x
  let b := ends t y
  let p : ℤ := a.pos
  let q : ℤ := b.pos
  (4-p)*((4-q)*terminalGreen a.left b.left + q*terminalGreen a.left b.right) +
    p*((4-q)*terminalGreen a.right b.left + q*terminalGreen a.right b.right) +
    (if commonPath x y then 288 * min p q * (4-max p q) else 0)

/-- Kirchhoff's equation with a source at `z` and one sixth of the return current
at each terminal, in the same integer scaling as `green`. -/
def columnHolds (t : Bool) (z x : Vertex) : Prop :=
  (neighbors t x).length * green t x z - ((neighbors t x).map fun y => green t y z).sum =
    (if x = z then 1152 else 0) - (if x.1.val < 3 then 192 else 0)

instance (t : Bool) (z x : Vertex) : Decidable (columnHolds t z x) :=
  inferInstanceAs (Decidable ((_ : ℤ) = _))

/-- Raw resistance numerator as the voltage drop of the difference of columns. -/
def numerator (t : Bool) (x y : Vertex) : ℤ :=
  (green t x x - green t x y) - (green t y x - green t y y)

end ResistanceLifts

end

section

open scoped Matrix

namespace ResistanceLifts

/-- Any solution to the unit current equations gives the same terminal drop. -/
theorem resistance_of_potential {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a b : V} (hab : G.Reachable a b) {u : V → ℝ}
    (hu : UnitPotential G a b u) : resistance G a b = u a - u b := by
  classical
  have ex : ∃ v, UnitPotential G a b v := ⟨u, hu⟩
  rw [resistance, dite_eq_left ex]
  have he : G.lapMatrix ℝ *ᵥ ex.choose = G.lapMatrix ℝ *ᵥ u := ex.choose_spec.trans hu.symm
  have hz : G.lapMatrix ℝ *ᵥ (ex.choose - u) = 0 := by rw [Matrix.mulVec_sub, he, sub_self]
  have hv := (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mp hz) a b hab
  simp only [Pi.sub_apply] at hv
  linarith

theorem degree_eq_length (t : Bool) (v : Vertex) :
    (graph t).degree v = (neighbors t v).length := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_eq,
    List.toFinset_card_of_nodup (neighbors_valid t v).1]

theorem column_real {t : Bool} {z : Vertex} (h : ∀ x, columnHolds t z x) (x : Vertex) :
    ((graph t).lapMatrix ℝ *ᵥ (fun v => (green t v z : ℝ))) x =
    (if x = z then (1152 : ℝ) else 0) - (if x.1.val < 3 then 192 else 0) := by
  have hz := h x
  unfold columnHolds at hz
  rw [← degree_eq_length, ← List.sum_toFinset _ (neighbors_valid t x).1, ← neighborFinset_eq] at hz
  rw [SimpleGraph.lapMatrix_mulVec_apply]
  split_ifs at hz ⊢ <;> exact_mod_cast hz

/-- The explicit scaled integer kernel certifies the true real effective resistance. -/
theorem resistance_from_columns {t : Bool} (cols : ∀ z x, columnHolds t z x)
    (hc : (graph t).Connected) (a b : Vertex) :
    resistance (graph t) a b = (numerator t a b : ℝ) / 1152 := by
  let col (z : Vertex) := fun x => (green t x z : ℝ)
  let u : Vertex → ℝ := (1152 : ℝ)⁻¹ • (col a - col b)
  have hu : UnitPotential (graph t) a b u := by
    unfold UnitPotential
    rw [show (fun i j => Classical.propDecidable ((graph t).Adj i j)) =
      (inferInstance : DecidableRel (graph t).Adj) from Subsingleton.elim _ _]
    rw [show u = (1152 : ℝ)⁻¹ • (col a - col b) from rfl, Matrix.mulVec_smul, Matrix.mulVec_sub]
    ext x
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, col]
    rw [column_real (cols a), column_real (cols b)]
    split_ifs <;> norm_num
  rw [resistance_of_potential (hc a b) hu]
  simp only [u, col, numerator, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Int.cast_sub]
  ring

end ResistanceLifts

end

section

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

end
