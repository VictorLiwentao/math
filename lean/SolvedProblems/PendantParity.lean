module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section

namespace PendantParity

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- An independent set which dominates all vertices outside it. -/
def Independent (D : Finset V) : Prop := ∀ x ∈ D, ∀ y ∈ D, ¬ G.Adj x y
def Dominates (D : Finset V) : Prop := ∀ x ∉ D, ∃ y ∈ D, G.Adj x y

def iNumber : ℕ := sInf {k | ∃ D : Finset V, Independent G D ∧ Dominates G D ∧ D.card = k}

/-- A leaf has exactly one neighbor. -/
def Leaf (x : V) := ∃! y, G.Adj x y

def leaves : Finset V := by classical exact Finset.univ.filter (Leaf G)
def supports : Finset V := by classical exact Finset.univ.filter (fun x => ∃ y, Leaf G y ∧ G.Adj y x)

@[simp] theorem mem_leaves (x : V) : x ∈ leaves G ↔ Leaf G x := by classical simp [leaves]
@[simp] theorem mem_supports (x : V) : x ∈ supports G ↔ ∃ y, Leaf G y ∧ G.Adj y x := by classical simp [supports]

theorem extend {D : Finset V} (ind : Independent G D) :
    ∃ I : Finset V, D ⊆ I ∧ Independent G I ∧ Dominates G I := by
  classical
  let F := (Finset.univ : Finset (Finset V)).filter (fun J => D ⊆ J ∧ Independent G J)
  have mem (J : Finset V) : J ∈ F ↔ D ⊆ J ∧ Independent G J := by simp [F]
  obtain ⟨I,hI,hmax⟩ := F.exists_max_image Finset.card ⟨D,(mem D).mpr ⟨fun _ h => h,ind⟩⟩
  obtain ⟨hD,hind⟩ := (mem I).mp hI
  refine ⟨I,hD,hind,?_⟩
  intro x hx
  by_contra! h
  have hins : Independent G (insert x I) := by
    intro a ha b hb
    rcases Finset.mem_insert.mp ha with ea | haI <;> rcases Finset.mem_insert.mp hb with eb | hbI
    · simpa [ea, eb] using G.loopless.irrefl x
    · simpa [ea] using h _ hbI
    · subst b; exact fun e => h _ haI e.symm
    · exact hind a haI b hbI
  have := hmax (insert x I) ((mem _).mpr ⟨hD.trans (Finset.subset_insert _ _),hins⟩)
  simp [Finset.card_insert_of_notMem hx] at this

theorem witness : ∃ D : Finset V, Independent G D ∧ Dominates G D ∧ D.card = iNumber G := by
  apply Nat.sInf_mem (s := {k | ∃ D : Finset V, Independent G D ∧ Dominates G D ∧ D.card = k})
  obtain ⟨D,_,h,d⟩ := extend G (D:=∅) (by simp [Independent])
  exact ⟨D.card,D,h,d,rfl⟩

theorem number_le {D : Finset V} (h : Independent G D) (d : Dominates G D) :
    iNumber G ≤ D.card := Nat.sInf_le ⟨D,h,d,rfl⟩

theorem unique_neighbor {x y z : V} (h : Leaf G x) (hy : G.Adj x y) (hz : G.Adj x z) : y=z :=
  h.unique hy hz

theorem leaves_independent (conn : G.Connected) (n : 2 < Fintype.card V) :
    Independent G (leaves G) := by
  classical
  intro x hx y hy xy
  have lx := (mem_leaves G x).mp hx
  have ly := (mem_leaves G y).mp hy
  have closed {a b : V} (a0 : a=x ∨ a=y) (ab : G.Adj a b) : b=x ∨ b=y := by
    rcases a0 with rfl | rfl
    · exact Or.inr (unique_neighbor G lx ab xy)
    · exact Or.inl (unique_neighbor G ly ab xy.symm)
  have walk {a b : V} (p : G.Walk a b) (ha : a=x ∨ a=y) : b=x ∨ b=y := by
    induction p with
    | nil => exact ha
    | cons e _ ih => exact ih (closed ha e)
  have sub : (Finset.univ : Finset V) ⊆ {x,y} := by
    intro v _
    simpa using walk (conn x v).some (Or.inl rfl)
  have card := Finset.card_le_card sub
  rw [Finset.card_univ,Finset.card_pair xy.ne] at card
  omega

theorem ordinary_bound (conn : G.Connected) (n : 2 < Fintype.card V) :
    iNumber G + (supports G).card ≤ Fintype.card V := by
  classical
  obtain ⟨I,sub,ind,dom⟩ := extend G (leaves_independent G conn n)
  have dis : Disjoint I (supports G) := Finset.disjoint_left.mpr (by
    intro x hx hs
    obtain ⟨y,hy,yx⟩ := (mem_supports G x).mp hs
    exact ind y (sub ((mem_leaves G y).mpr hy)) x hx yx)
  have card := (I ∪ supports G).card_le_univ
  rw [Finset.card_union_of_disjoint dis] at card
  exact (Nat.add_le_add_right (number_le G ind dom) _).trans card

/-- Leaf edges at different supports are disjoint. Any dominating set meets each one. -/
theorem supports_le {D : Finset V} (conn : G.Connected) (n : 2 < Fintype.card V) (dom : Dominates G D) :
    (supports G).card ≤ D.card := by
  classical
  have no (x : V) (hs : x ∈ supports G) : ¬ Leaf G x := by
    obtain ⟨y,hy,e⟩ := (mem_supports G x).mp hs
    exact fun hx => leaves_independent G conn n y ((mem_leaves G y).mpr hy) x ((mem_leaves G x).mpr hx) e
  let l (x : ↥(supports G)) := Classical.choose ((mem_supports G x).mp x.property)
  have hl (x : ↥(supports G)) : Leaf G (l x) ∧ G.Adj (l x) x :=
    Classical.choose_spec ((mem_supports G x).mp x.property)
  let f (x : ↥(supports G)) := if x.val ∈ D then x.val else l x
  have hf (x : ↥(supports G)) : f x ∈ D := by
    by_cases h : x.val ∈ D
    · simpa [f,h] using h
    · simp only [f,if_neg h]
      by_contra bad
      obtain ⟨z,hz,adj⟩ := dom _ bad
      exact h ((unique_neighbor G (hl x).1 adj (hl x).2) ▸ hz)
  have inj : Function.Injective f := by
    intro x y eq
    apply Subtype.ext
    by_cases hx : x.val ∈ D <;> by_cases hy : y.val ∈ D <;> simp only [f,hx,hy,if_true,if_false] at eq
    · exact eq
    · exact (no _ x.property (eq.symm ▸ (hl y).1)).elim
    · exact (no _ y.property (eq ▸ (hl x).1)).elim
    · exact unique_neighbor G (hl y).1 (eq ▸ (hl x).2) (hl y).2
  have card := Fintype.card_le_of_injective (fun x => (⟨f x,hf x⟩ : ↥D))
    (fun a b e => inj (congrArg Subtype.val e))
  simpa only [Fintype.card_coe] using card

def part (c : G.Coloring (Fin 2)) (b : Fin 2) : Finset V := by
  classical exact Finset.univ.filter (fun x => c x = b)

theorem part_ok (conn : G.Connected) [Nontrivial V] (c : G.Coloring (Fin 2)) (b : Fin 2) :
    Independent G (part G c b) ∧ Dominates G (part G c b) := by
  classical
  have mem (x : V) : x ∈ part G c b ↔ c x = b := by simp [part]
  constructor
  · intro x hx y hy e
    exact c.valid e (((mem x).mp hx).trans ((mem y).mp hy).symm)
  · intro x hx
    obtain ⟨y,e⟩ := conn.preconnected.exists_adj_of_nontrivial x
    have h := c.valid e
    have h' : c x ≠ b := fun q => hx ((mem x).mpr q)
    refine ⟨y,(mem y).mpr ?_,e⟩
    omega

def parityDifference (v : V) : ℤ := by
  classical exact ((Finset.univ.filter (fun w => G.dist v w % 2 = 0)).card : ℤ) -
    (Finset.univ.filter (fun w => G.dist v w % 2 = 1)).card

theorem walk_parity (c : G.Coloring (Fin 2)) {x y : V} (p : G.Walk x y) :
    p.length % 2 = 0 ↔ c x = c y := by
  induction p with
  | nil => simp
  | cons e q ih =>
    have ne := c.valid e
    simp only [SimpleGraph.Walk.length_cons]
    omega

theorem parity_value (conn : G.Connected) (c : G.Coloring (Fin 2)) (x : V) :
    parityDifference G x = ((part G c (c x)).card : ℤ) -
      (Fintype.card V - ((part G c (c x)).card : ℤ)) := by
  classical
  have eq (y : V) : G.dist x y % 2 = 0 ↔ c x = c y := by
    obtain ⟨p,hp⟩ := conn.exists_walk_length_eq_dist x y
    rw [←hp]; exact walk_parity G c p
  have ev : (Finset.univ.filter (fun y => G.dist x y % 2 = 0)) = part G c (c x) := by
    ext y; simp [part,eq,eq_comm]
  have od : (Finset.univ.filter (fun y => G.dist x y % 2 = 1)) = (part G c (c x))ᶜ := by
    ext y
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_compl,part]
    have := eq y
    omega
  rw [parityDifference,ev,od,Finset.card_compl, Nat.cast_sub (Finset.card_le_univ _)]

def minimumParity [Nonempty V] : ℤ :=
  (Finset.univ.image (parityDifference G)).min' (Finset.univ_nonempty.image _)

/-- Graffiti.pc 432b, with the counts at actual shortest-path distance and the
bipartite correction set to zero outside the bipartite case. -/
theorem graffiti432b [Nonempty V] (conn : G.Connected) (n : 3 < Fintype.card V) :
    (iNumber G : ℤ) ≤ (Fintype.card V : ℤ) - (supports G).card +
      (@ite ℤ G.IsBipartite (Classical.propDecidable _) (minimumParity G) 0) := by
  classical
  by_cases bip : G.IsBipartite
  · rw [if_pos bip]
    obtain ⟨c⟩ := bip
    letI := Fintype.one_lt_card_iff_nontrivial.mp (show 1 < Fintype.card V by omega)
    obtain ⟨D,_,hD,card⟩ := witness G
    have low := supports_le G conn (by omega) hD
    have mem := Finset.min'_mem (Finset.univ.image (parityDifference G)) (Finset.univ_nonempty.image _)
    obtain ⟨v,_,ev⟩ := Finset.mem_image.mp mem
    change parityDifference G v = minimumParity G at ev
    rw [← ev,parity_value G conn c v]
    obtain ⟨ii,dd⟩ := part_ok G conn c (c v)
    have high := number_le G ii dd
    omega
  · rw [if_neg bip]
    have := ordinary_bound G conn (by omega)
    omega

theorem parity_minimum [Nonempty V] [Nontrivial V] (conn : G.Connected) (c : G.Coloring (Fin 2)) :
    minimumParity G = 2 * (min (part G c 0).card (part G c 1).card : ℕ) - (Fintype.card V : ℤ) := by
  classical
  have realizes (b : Fin 2) : ∃ v, c v = b := by
    obtain ⟨x⟩ := ‹Nonempty V›
    by_cases h : c x = b
    · exact ⟨x,h⟩
    obtain ⟨y,e⟩ := conn.preconnected.exists_adj_of_nontrivial x
    have := c.valid e
    exact ⟨y,by omega⟩
  have ub (b : Fin 2) : minimumParity G ≤ 2 * ((part G c b).card : ℤ) - Fintype.card V := by
    obtain ⟨v,h⟩ := realizes b
    have p := Finset.min'_le (Finset.univ.image (parityDifference G)) (parityDifference G v)
      (Finset.mem_image_of_mem _ (Finset.mem_univ v))
    change minimumParity G ≤ parityDifference G v at p
    rw [parity_value G conn c v,h] at p
    omega
  have mem := Finset.min'_mem (Finset.univ.image (parityDifference G)) (Finset.univ_nonempty.image _)
  obtain ⟨v,_,ev⟩ := Finset.mem_image.mp mem
  change parityDifference G v = minimumParity G at ev
  rw [parity_value G conn c v] at ev
  have h : c v = 0 ∨ c v = 1 := by omega
  have u := ub 0
  have w := ub 1
  cases h with
  | inl h => rw [h] at ev; omega
  | inr h => rw [h] at ev; omega

/-- In the bipartite case equality holds exactly when there is one
distinct support per vertex of the smaller color class. -/
theorem sharp_iff [Nonempty V] (conn : G.Connected) (n : 3 < Fintype.card V) (c : G.Coloring (Fin 2)) :
    ((iNumber G : ℤ) = (Fintype.card V : ℤ) - (supports G).card + minimumParity G) ↔
      (supports G).card = min (part G c 0).card (part G c 1).card := by
  letI := Fintype.one_lt_card_iff_nontrivial.mp (show 1 < Fintype.card V by omega)
  obtain ⟨D,_,hD,card⟩ := witness G
  have low := supports_le G conn (by omega) hD
  have bound (b : Fin 2) := number_le G (part_ok G conn c b).1 (part_ok G conn c b).2
  have a := bound 0
  have b := bound 1
  rw [parity_minimum G conn c]
  omega

end PendantParity
