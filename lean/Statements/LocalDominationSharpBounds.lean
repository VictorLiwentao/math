module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

section
namespace LocalDomination

open Finset
open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

def Indep (S : Finset V) := ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y
def Dom (S : Finset V) := ∀ x ∉ S, ∃ y ∈ S, G.Adj x y
def domNumber := sInf {n | ∃ S : Finset V, Dom G S ∧ S.card = n}
def indepNumber := sInf {n | ∃ S : Finset V, Indep G S ∧ Dom G S ∧ S.card = n}

def neighbors (x : V) : Finset V := by classical exact univ.filter (G.Adj x)
@[simp] theorem mem_neighbors {x y : V} : y ∈ neighbors G x ↔ G.Adj x y := by classical simp [neighbors]

/-- Largest neighborhood union over adjacent vertices. The empty supremum is zero. -/
def edgeSize : ℕ := by
  classical exact (univ : Finset (V × V)).sup (fun p => if G.Adj p.1 p.2 then
    (neighbors G p.1 ∪ neighbors G p.2).card else 0)

theorem le_edgeSize {x y : V} (h : G.Adj x y) :
    (neighbors G x ∪ neighbors G y).card ≤ edgeSize G := by
  classical
  unfold edgeSize
  exact le_trans (by simp [h] : _ ≤ (if G.Adj x y then (neighbors G x ∪ neighbors G y).card else 0))
    (Finset.le_sup (f := fun p : V × V => if G.Adj p.1 p.2 then (neighbors G p.1 ∪ neighbors G p.2).card else 0) (b:=(x,y)) (mem_univ _))

theorem minimum_dom : ∃ D : Finset V, Dom G D ∧ D.card = domNumber G := by
  apply Nat.sInf_mem (s:={n | ∃ S : Finset V, Dom G S ∧ S.card = n})
  exact ⟨_,univ,by simp [Dom],rfl⟩

theorem number_le {I : Finset V} (h : Indep G I) (d : Dom G I) : indepNumber G ≤ I.card :=
  Nat.sInf_le ⟨I,h,d,rfl⟩

/-- Greedily retain a vertex of largest priority, delete its closed neighborhood,
and recurse on the remaining candidate vertices. -/
theorem greedy (w : V → ℕ) (D : Finset V) :
    ∃ J ⊆ D, Indep G J ∧ ∀ x ∈ D, x ∉ J → ∃ y ∈ J, G.Adj x y ∧ w x ≤ w y := by
  classical
  by_cases h : D.Nonempty
  · obtain ⟨v,hv,best⟩ := D.exists_max_image w h
    let R := D.filter (fun z => z ≠ v ∧ ¬ G.Adj z v)
    have memR (z : V) : z ∈ R ↔ z ∈ D ∧ z ≠ v ∧ ¬ G.Adj z v := by simp [R]
    have lt : R.card < D.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨filter_subset ..,fun eq => by have := (memR v).mp (eq ▸ hv); simp_all⟩)
    obtain ⟨K,kR,ind,cover⟩ := greedy w R
    refine ⟨insert v K,insert_subset hv (kR.trans (filter_subset ..)),?_,?_⟩
    · intro a ha b hb
      rcases mem_insert.mp ha with ea | ha <;> rcases mem_insert.mp hb with eb | hb
      · subst a; subst b; exact G.loopless.irrefl _
      · subst a; exact fun e => ((memR _).mp (kR hb)).2.2 e.symm
      · subst b; exact ((memR _).mp (kR ha)).2.2
      · exact ind a ha b hb
    · intro x hx hxJ
      have ne : x ≠ v := fun e => hxJ (mem_insert.mpr (Or.inl e))
      by_cases adj : G.Adj x v
      · exact ⟨v,mem_insert_self ..,adj,best _ hx⟩
      obtain ⟨y,hy,edge,weight⟩ := cover x ((memR _).mpr ⟨hx,ne,adj⟩) (fun h => hxJ (mem_insert_of_mem h))
      exact ⟨y,mem_insert_of_mem hy,edge,weight⟩
  · exact ⟨∅,empty_subset _,by simp [Indep],fun x hx => (h ⟨x,hx⟩).elim⟩
termination_by D.card

theorem extension {J : Finset V} (ind : Indep G J) :
    ∃ I : Finset V, J ⊆ I ∧ Indep G I ∧ Dom G I := by
  classical
  let R := univ.filter (fun x => x ∉ J ∧ ∀ j ∈ J, ¬G.Adj x j)
  obtain ⟨K,kR,ki,ck⟩ := greedy G (fun _ => 0) R
  have rel {x : V} (hx : x ∈ K) := (mem_filter.mp (kR hx)).2
  refine ⟨J ∪ K,subset_union_left,?_,?_⟩
  · intro x hx y hy
    rcases mem_union.mp hx with a|a <;> rcases mem_union.mp hy with b|b
    · exact ind _ a _ b
    · exact fun e => (rel b).2 _ a e.symm
    · exact (rel a).2 _ b
    · exact ki _ a _ b
  · intro x hx
    by_cases hit : ∃ j ∈ J, G.Adj x j
    · obtain ⟨j,hj,e⟩ := hit; exact ⟨j,mem_union_left _ hj,e⟩
    have hr : x ∈ R := mem_filter.mpr ⟨mem_univ _,fun h => hx (mem_union_left _ h),by simpa using hit⟩
    obtain ⟨j,hj,e,-⟩ := ck x hr (fun h => hx (mem_union_right _ h))
    exact ⟨j,mem_union_right _ hj,e⟩

/-- Every proper nonempty set in a connected graph has an edge leaving it. -/
theorem exit_edge (conn : G.Connected) {S : Finset V} (ne : S.Nonempty) (small : S.card < Fintype.card V) :
    ∃ x ∈ S, ∃ y ∉ S, G.Adj x y := by
  classical
  by_contra! closed
  have step {a b : V} (ha : a ∈ S) (e : G.Adj a b) : b ∈ S := by
    by_contra no
    exact closed a ha b no e
  have walk {a b : V} (p : G.Walk a b) (h : a ∈ S) : b ∈ S := by
    induction p with
    | nil => exact h
    | cons e _ ih => exact ih (step h e)
  obtain ⟨a,ha⟩ := ne
  have sub : (univ : Finset V) ⊆ S := fun b _ => walk (conn a b).some ha
  have := card_le_card sub
  simp at this
  omega

theorem four_le_edgeSize (conn : G.Connected) (n : 3 < Fintype.card V) : 4 ≤ edgeSize G := by
  classical
  letI := Fintype.one_lt_card_iff_nontrivial.mp (show 1 < Fintype.card V by omega)
  obtain ⟨x⟩ := (inferInstance : Nonempty V)
  obtain ⟨y,xy⟩ := conn.preconnected.exists_adj_of_nontrivial x
  have xyne := xy.ne
  obtain ⟨a,ha,z,hz,az⟩ := exit_edge G conn (S:={x,y}) (by simp)
    (by rw [card_pair xyne]; omega)
  have zx : z ≠ x := fun e => hz (e ▸ by simp)
  have zy : z ≠ y := fun e => hz (e ▸ by simp)
  let T : Finset V := {z,x,y}
  have cT : T.card = 3 := by simp [T,zx,zy,xyne]
  obtain ⟨b,hb,u,hu,bu⟩ := exit_edge G conn (S:=T) (by simp [T]) (cT ▸ n)
  have four {p q : V} (adj : G.Adj p q) (sub : insert u T ⊆ neighbors G p ∪ neighbors G q) :
      4 ≤ edgeSize G := by
    have cnt := (card_le_card sub).trans (le_edgeSize G adj)
    rwa [card_insert_of_notMem hu,cT] at cnt
  have sub {p q : V} (cover : ∀ v, v=u ∨ v=z ∨ v=x ∨ v=y → G.Adj p v ∨ G.Adj q v) :
      insert u T ⊆ neighbors G p ∪ neighbors G q := by
    intro v hv
    apply mem_union.mpr
    simpa only [mem_neighbors] using cover v (by simpa [T] using hv)
  simp only [T,mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl|rfl
  all_goals first
    | exact four xy (sub (by grind [SimpleGraph.Adj.symm]))
    | exact four az (sub (by grind [SimpleGraph.Adj.symm]))

/-- The vertices outside the initial independent set are charged only to
the unretained vertices of the input dominating set. -/
theorem count_charges {D J I : Finset V} (dom : Dom G D) (jD : J ⊆ D) (jI : J ⊆ I)
    (ind : Indep G I) (cover : ∀ v ∈ D, v ∉ J → ∃ j ∈ J, G.Adj v j)
    {k : ℕ} (one : 1 ≤ k) (lim : ∀ v ∈ D, v ∉ J → ((I \ J) ∩ neighbors G v).card ≤ k) :
    I.card ≤ k * D.card := by
  classical
  let load (v : V) := if v ∈ J then {v} else (I \ J) ∩ neighbors G v
  have incl : I ⊆ D.biUnion load := by
    intro v hv
    apply mem_biUnion.mpr
    by_cases vj : v ∈ J
    · exact ⟨v,jD vj,by simp [load,vj]⟩
    have vd : v ∉ D := by
      intro h
      obtain ⟨j,hj,e⟩ := cover v h vj
      exact ind v hv j (jI hj) e
    obtain ⟨t,ht,e⟩ := dom v vd
    have tj : t ∉ J := fun h => ind v hv t (jI h) e
    exact ⟨t,ht,by simp [load,tj,hv,vj,e.symm]⟩
  calc
    I.card ≤ _ := (card_le_card incl).trans card_biUnion_le
    _ ≤ ∑ _v ∈ D, k := Finset.sum_le_sum (fun v hv => by
      by_cases h : v ∈ J
      · simpa [load,h] using one
      · simpa [load,h] using lim v hv h)
    _ = _ := by simp [mul_comm]

/-- Graffiti.pc 421b. A degree-ordered greedy conversion works for any
dominating set, including a smallest one. -/
theorem edge_bound (conn : G.Connected) (n : 3 < Fintype.card V) :
    indepNumber G ≤ (edgeSize G / 2 - 1) * domNumber G := by
  classical
  obtain ⟨D,dom,cd⟩ := minimum_dom G
  obtain ⟨J,jD,ji,sel⟩ := greedy G (fun v => (neighbors G v).card) D
  obtain ⟨I,jI,ii,idom⟩ := extension G ji
  have cv (v : V) (hv : v ∈ D) (no : v ∉ J) : ∃ j ∈ J, G.Adj v j := by
    obtain ⟨j,hj,e,-⟩ := sel v hv no
    exact ⟨j,hj,e⟩
  rw [← cd]
  refine (number_le G ii idom).trans (count_charges G dom jD jI ii cv (by have := four_le_edgeSize G conn n; omega) ?_)
  intro v hv no
  obtain ⟨u,hu,e,deg⟩ := sel v hv no
  let A := (I \ J) ∩ neighbors G v
  have ua : u ∉ A := by simp [A,hu]
  have sub : insert u A ⊆ neighbors G v := by
    intro x hx
    rcases mem_insert.mp hx with rfl|h
    · exact (mem_neighbors G).mpr e
    · exact (mem_inter.mp h).2
  have dis : Disjoint (insert u A) (neighbors G u) := disjoint_left.mpr (by
    intro x hx nh
    rcases mem_insert.mp hx with rfl|h
    · exact G.loopless.irrefl _ ((mem_neighbors G).mp nh)
    · exact ii u (jI hu) x (mem_sdiff.mp (mem_inter.mp h).1).1 ((mem_neighbors G).mp nh))
  have d := card_le_card sub
  have bnd := (card_le_card (union_subset_union_left (t := neighbors G u) sub)).trans (le_edgeSize G e)
  rw [card_union_of_disjoint dis,card_insert_of_notMem ua] at bnd
  rw [card_insert_of_notMem ua] at d
  change A.card ≤ _
  omega

/-- The independence number of the graph induced by the open neighborhood. -/
def localInd (v : V) := (univ.filter (fun A : Finset V => A ⊆ neighbors G v ∧ Indep G A)).sup Finset.card
def peak := (univ : Finset V).sup (localInd G)
def centers := (univ : Finset V).filter (fun v => localInd G v = peak G)
def zone := (centers G).biUnion (fun x => insert x (neighbors G x))

theorem ind_le {A : Finset V} {v : V} (sub : A ⊆ neighbors G v) (ind : Indep G A) :
    A.card ≤ localInd G v := Finset.le_sup (mem_filter.mpr ⟨mem_univ _,sub,ind⟩)
theorem le_peak (v : V) : localInd G v ≤ peak G := Finset.le_sup (mem_univ v)
theorem mem_center {v : V} : v ∈ centers G ↔ localInd G v = peak G := by simp [centers]
theorem closed_subset {v : V} (h : v ∈ centers G) : insert v (neighbors G v) ⊆ zone G := by
  intro y hy
  exact mem_biUnion.mpr ⟨v,h,hy⟩

theorem local_witness (v : V) : ∃ A : Finset V, A ⊆ neighbors G v ∧ Indep G A ∧ A.card = localInd G v := by
  classical
  let F := univ.filter (fun A : Finset V => A ⊆ neighbors G v ∧ Indep G A)
  obtain ⟨A,hA,maxA⟩ := F.exists_max_image Finset.card ⟨∅,mem_filter.mpr ⟨mem_univ _,empty_subset _,by simp [Indep]⟩⟩
  obtain ⟨sub,ind⟩ := (mem_filter.mp hA).2
  exact ⟨A,sub,ind,(ind_le G sub ind).antisymm (Finset.sup_le maxA)⟩

theorem center_exists [Nonempty V] : (centers G).Nonempty := by
  obtain ⟨v,_,h⟩ := (univ : Finset V).exists_max_image (localInd G) univ_nonempty
  exact ⟨v,(mem_center G).mpr ((le_peak G v).antisymm (Finset.sup_le h))⟩

/-- Apart from one possible exceptional center, the closed neighborhood of
the centers has at least two vertices more than any local independent set. -/
theorem zone_structure (conn : G.Connected) (n : 3 < Fintype.card V) :
    4 ≤ (zone G).card ∧ ∃ x : V, ∀ v ≠ x, localInd G v + 2 ≤ (zone G).card := by
  classical
  letI := Fintype.one_lt_card_iff_nontrivial.mp (show 1 < Fintype.card V by omega)
  have pos (v : V) : 1 ≤ localInd G v := by
    obtain ⟨u,e⟩ := conn.preconnected.exists_adj_of_nontrivial v
    have h := ind_le G (A:={u}) (v:=v) (by simp [e]) (by simp [Indep])
    simpa using h
  obtain ⟨x,hx⟩ := center_exists G
  have peakx := (mem_center G).mp hx
  by_cases tiny : peak G ≤ 1
  · have all : zone G = univ := eq_univ_of_forall fun v =>
      closed_subset G ((mem_center G).mpr (by have := le_peak G v; have := pos v; omega)) (mem_insert_self v _)
    rw [all,card_univ]
    exact ⟨n,x,fun v _ => by have := le_peak G v; omega⟩
  obtain ⟨A,sub,ind,card⟩ := local_witness G x
  have nx : x ∉ A := fun h => G.loopless.irrefl x ((mem_neighbors G).mp (sub h))
  have part : insert x A ⊆ zone G := (insert_subset_insert x sub).trans (closed_subset G hx)
  have ca : (insert x A).card = peak G + 1 := by rw [card_insert_of_notMem nx,card,peakx]
  by_cases big : peak G + 2 ≤ (zone G).card
  · exact ⟨by omega,x,fun v _ => by have := le_peak G v; omega⟩
  have eq : insert x A = zone G := eq_of_subset_of_card_le part (by omega)
  have full : (zone G).card = peak G + 1 := by rw [←eq,ca]
  have unique {y : V} (yc : y ∈ centers G) : y = x := by
    by_contra ne
    have inzone := closed_subset G yc (mem_insert_self y _)
    rw [←eq] at inzone
    have yy := (mem_insert.mp inzone).resolve_left ne
    have enclosed : neighbors G y ⊆ {x} := by
      intro z hz
      have h : z ∈ zone G := closed_subset G yc (mem_insert_of_mem hz)
      rw [←eq] at h
      rcases mem_insert.mp h with h|h
      · simpa using h
      · exact (ind y yy z h ((mem_neighbors G).mp hz)).elim
    obtain ⟨B,bsub,_,bc⟩ := local_witness G y
    have one := card_le_card (bsub.trans enclosed)
    rw [card_singleton,bc,(mem_center G).mp yc] at one
    omega
  have four : 4 ≤ (zone G).card := by
    by_contra! small
    obtain ⟨v,hv,u,hu,vu⟩ := exit_edge G conn (S:=zone G) ⟨x,part (mem_insert_self ..)⟩ (by omega)
    have ux : u ≠ x := fun e => hu (e ▸ part (mem_insert_self ..))
    have xu : ¬G.Adj x u := fun e => hu ((closed_subset G hx) (mem_insert_of_mem ((mem_neighbors G).mpr e)))
    rw [←eq] at hv
    rcases mem_insert.mp hv with rfl|va
    · exact xu vu
    have xv := (mem_neighbors G).mp (sub va)
    have two := ind_le G (A:={u,x}) (v:=v) (insert_subset ((mem_neighbors G).mpr vu) (singleton_subset_iff.mpr ((mem_neighbors G).mpr xv.symm)))
      (by
        intro a ha b hb
        simp only [mem_insert,mem_singleton] at ha hb
        rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> first | exact G.loopless.irrefl _ | exact xu | exact fun e => xu e.symm)
    rw [card_pair ux] at two
    have vc := (mem_center G).mpr (show localInd G v = peak G by have := le_peak G v; omega)
    exact nx ((unique vc) ▸ va)
  refine ⟨four,x,fun v ne => ?_⟩
  have h : localInd G v ≠ peak G := fun e => ne (unique ((mem_center G).mpr e))
  have := le_peak G v
  omega

/-- Graffiti.pc 421c. Favoring the exceptional vertex gives the claimed
bound even when the closed neighborhood of the centers is smallest. -/
theorem center_bound (conn : G.Connected) (n : 3 < Fintype.card V) :
    indepNumber G ≤ ((zone G).card - 3) * domNumber G := by
  classical
  obtain ⟨four,x,cap⟩ := zone_structure G conn n
  obtain ⟨D,dom,cd⟩ := minimum_dom G
  obtain ⟨J,jD,ji,sel⟩ := greedy G (fun v => if v=x then 1 else 0) D
  obtain ⟨I,jI,ii,idom⟩ := extension G ji
  have cv (v : V) (hv : v ∈ D) (no : v ∉ J) : ∃ j ∈ J, G.Adj v j := by
    obtain ⟨j,hj,e,-⟩ := sel v hv no
    exact ⟨j,hj,e⟩
  rw [←cd]
  refine (number_le G ii idom).trans (count_charges G dom jD jI ii cv (by omega) ?_)
  intro v hv no
  obtain ⟨u,hu,e,hp⟩ := sel v hv no
  have ne : v ≠ x := by
    rintro rfl
    have := e.ne'
    simp [this] at hp
  let A := (I \ J) ∩ neighbors G v
  have ua : u ∉ A := by simp [A,hu]
  have sub : insert u A ⊆ neighbors G v := by
    intro z hz
    rcases mem_insert.mp hz with rfl|h
    · exact (mem_neighbors G).mpr e
    · exact (mem_inter.mp h).2
  have subi : insert u A ⊆ I := by
    intro z hz
    rcases mem_insert.mp hz with rfl|h
    · exact jI hu
    · exact (mem_sdiff.mp (mem_inter.mp h).1).1
  have bound := ind_le G sub (fun a ha b hb => ii a (subi ha) b (subi hb))
  rw [card_insert_of_notMem ua] at bound
  have := cap v ne
  change A.card ≤ _
  omega

end LocalDomination
end

section
namespace LocalDomination.CliqueFamily

open Finset Filter
open scoped Topology
abbrev Vertex (t s : ℕ) := Fin t × Option (Fin s)
abbrev center {t s : ℕ} (i : Fin t) : Vertex t s := (i,none)
abbrev leaf {t s : ℕ} (i : Fin t) (p : Fin s) : Vertex t s := (i,some p)
def Relation {t s : ℕ} : Vertex t s → Vertex t s → Prop
  | (i,none),(j,none) => i≠j
  | (i,none),(j,some _) | (i,some _),(j,none) => i=j
  | (_,some _),(_,some _) => False

theorem flip_edge {t s : ℕ} : ∀ a b : Vertex t s, Relation a b → Relation b a
  | (_,none),(_,none),h => h.symm
  | (_,none),(_,some _),h | (_,some _),(_,none),h => h.symm
  | (_,some _),(_,some _),h => h

theorem no_loop {t s : ℕ} : ∀ a : Vertex t s, ¬Relation a a
  | (_,none), h => h rfl
  | (_,some _),h => h

def cliqueLeaves (t s : ℕ) : SimpleGraph (Vertex t s) where
  Adj := Relation
  symm := ⟨flip_edge⟩
  loopless := ⟨no_loop⟩

theorem connected (t s : ℕ) (ht : 2≤t) : (cliqueLeaves t s).Connected := by
  letI : NeZero t := ⟨by omega⟩
  have toCenter (a : Vertex t s) : (cliqueLeaves t s).Reachable a (center a.1) := by
    rcases a with ⟨i,_|p⟩
    · exact .refl _
    · exact (show (cliqueLeaves t s).Adj (leaf i p) (center i) from rfl).reachable
  have link (i j : Fin t) : (cliqueLeaves t s).Reachable (center i) (center j) := by
    by_cases eq : i=j
    · subst j; exact .refl _
    · exact (show (cliqueLeaves t s).Adj (center i) (center j) from eq).reachable
  exact ⟨fun a b => (toCenter a).trans ((link _ _).trans (toCenter b).symm)⟩

def centers (t s : ℕ) : Finset (Vertex t s) := univ.image center
def tips (s : ℕ) := (univ : Finset (Fin s)).image some
def chosen {t : ℕ} (s : ℕ) (i : Fin t) := insert (center i) ((univ.erase i).product (tips s))

@[simp] theorem in_centers {t s : ℕ} (a : Vertex t s) : a∈centers t s ↔ a.2=none := by
  rcases a with ⟨i,_|p⟩ <;> simp [centers,center]
@[simp] theorem in_tips {s : ℕ} (a : Option (Fin s)) : a∈tips s ↔ a≠none := by cases a <;> simp [tips]
@[simp] theorem count_centers (t s : ℕ) : (centers t s).card = t := by
  simpa [centers] using card_image_of_injective (univ : Finset (Fin t))
    (show Function.Injective (center (s:=s)) from fun a b h => congrArg Prod.fst h)
@[simp] theorem count_tips (s : ℕ) : (tips s).card=s := by
  simpa [tips] using card_image_of_injective (univ : Finset (Fin s)) (Option.some_injective _)

theorem chosen_count {t : ℕ} (s : ℕ) (i : Fin t) : (chosen s i).card = (t-1)*s+1 := by
  have no : center i ∉ ((univ.erase i).product (tips s)) := by simp [center]
  simp [chosen,card_insert_of_notMem no]

theorem center_dom (t s : ℕ) : Dom (cliqueLeaves t s) (centers t s) := by
  intro a ha
  rcases a with ⟨i,_|p⟩
  · simp at ha
  · exact ⟨center i,by simp [center],rfl⟩

theorem leaf_neighbor {t s : ℕ} {i : Fin t} {p : Fin s} {a : Vertex t s}
    (e : (cliqueLeaves t s).Adj (leaf i p) a) : a=center i := by
  rcases a with ⟨j,_|q⟩
  · exact congrArg (fun k : Fin t => (k,none)) e.symm
  · exact False.elim e

theorem missing_center {t s : ℕ} {i : Fin t} {D : Finset (Vertex t s)} (dom : Dom (cliqueLeaves t s) D)
    (no : center i ∉ D) (p : Fin s) : leaf i p ∈ D := by
  by_contra h
  obtain ⟨a,ha,e⟩ := dom _ h
  exact no ((leaf_neighbor e) ▸ ha)

theorem dom_formula (t s : ℕ) (hs : 2 ≤ s) : domNumber (cliqueLeaves t s)=t := by
  have upper : domNumber (cliqueLeaves t s) ≤ (centers t s).card := Nat.sInf_le ⟨_,center_dom _ _,rfl⟩
  obtain ⟨D,dom,hD⟩ := minimum_dom (cliqueLeaves t s)
  let p : Fin s := ⟨0,by omega⟩
  let f (i : Fin t) : Vertex t s := if center i ∈ D then center i else leaf i p
  have chosenMem (i : Fin t) : f i ∈ D := by
    by_cases h : center i ∈ D
    · simpa [f,h] using h
    · simpa [f,h] using missing_center dom h p
  have first (i : Fin t) : (f i).1=i := by by_cases h : center i ∈ D <;> simp [f,h,center,leaf]
  have inj : Function.Injective f := fun a b eq => (first a).symm.trans ((congrArg Prod.fst eq).trans (first b))
  have lower := Fintype.card_le_of_injective (fun i => (⟨f i,chosenMem i⟩ : ↥D))
    (fun a b eq => inj (congrArg Subtype.val eq))
  simp only [Fintype.card_fin,Fintype.card_coe] at lower
  rw [count_centers] at upper; omega

theorem chosen_ok {t : ℕ} (s : ℕ) (i : Fin t) : Indep (cliqueLeaves t s) (chosen s i) ∧
    Dom (cliqueLeaves t s) (chosen s i) := by
  have cen (j : Fin t) : center (s:=s) j ∈ chosen s i ↔ j=i := by simp [chosen,center]
  have lf (j : Fin t) (p : Fin s) : leaf j p ∈ chosen s i ↔ j≠i := by simp [chosen,leaf,center]
  constructor
  · intro a ha b hb
    rcases a with ⟨j,_|p⟩ <;> rcases b with ⟨l,_|q⟩
    · exact fun e => e (((cen j).mp ha).trans ((cen l).mp hb).symm)
    · exact fun e => (lf _ _).mp hb (e.symm.trans ((cen _).mp ha))
    · exact fun e => (lf _ _).mp ha (e.trans ((cen _).mp hb))
    · exact id
  · intro a ha
    rcases a with ⟨j,_|p⟩
    · exact ⟨center i,(cen i).mpr rfl,fun eq => ha ((cen j).mpr eq)⟩
    · have ji : j=i := not_not.mp (fun ne => ha ((lf _ _).mpr ne))
      exact ⟨center i,(cen i).mpr rfl,ji⟩

theorem indep_formula (t s : ℕ) (ht : 2≤t) (hs : 2≤s) :
    indepNumber (cliqueLeaves t s) = (t-1)*s+1 := by
  let G := cliqueLeaves t s
  let i : Fin t := ⟨0,by omega⟩
  have high := number_le G (chosen_ok s i).1 (chosen_ok s i).2
  rw [chosen_count] at high
  obtain ⟨D,ind,dom,cD⟩ : ∃ D : Finset (Vertex t s), Indep G D ∧ Dom G D ∧ D.card=indepNumber G := by
    apply Nat.sInf_mem (s:={n | ∃ D : Finset (Vertex t s), Indep G D ∧ Dom G D ∧ D.card=n})
    exact ⟨_,_,(chosen_ok s i).1,(chosen_ok s i).2,rfl⟩
  by_cases h : ∃ j : Fin t, center j ∈ D
  · obtain ⟨j,hj⟩ := h
    have sub : chosen s j ⊆ D := by
      intro a ha
      rcases mem_insert.mp ha with rfl|h
      · exact hj
      · rcases a with ⟨l,_|p⟩
        · simp at h
        · have ne : l≠j := (mem_erase.mp (mem_product.mp h).1).1
          exact missing_center dom (fun hc => ind (center l) hc (center j) hj ne) _
    have low := card_le_card sub
    rw [chosen_count,cD] at low
    exact high.antisymm low
  · have sub : ((univ : Finset (Fin t)).product (tips s)) ⊆ D := by
      rintro ⟨j,_|p⟩ ha
      · simp at ha
      · exact missing_center dom (fun hc => h ⟨j,hc⟩) _
    have low := card_le_card sub
    rw [show ((univ : Finset (Fin t)).product (tips s)).card = _ from card_product _ _,card_univ,Fintype.card_fin,count_tips,cD] at low
    have eq : (t-1+1)*s=t*s := congrArg (· * s) (by omega)
    rw [Nat.add_mul,one_mul] at eq
    exact high.antisymm (by omega)

theorem union_count {t s : ℕ} (I : Finset (Fin t)) :
    (centers t s ∪ I.product (tips s)).card=t+I.card*s := by
  have d : Disjoint (centers t s) (I.product (tips s)) := disjoint_left.mpr (by
    intro x ha hb
    exact ((in_tips x.2).mp (mem_product.mp hb).2) ((in_centers x).mp ha))
  rw [card_union_of_disjoint d,count_centers,show (I.product (tips s)).card = _ from card_product _ _,count_tips]

theorem cc_union {t s : ℕ} {i j : Fin t} (e : i ≠ j) :
    neighbors (cliqueLeaves t s) (center i) ∪ neighbors (cliqueLeaves t s) (center j) =
    centers t s ∪ ({i,j} : Finset (Fin t)).product (tips s) := by
  ext a
  simp only [mem_union,mem_neighbors,in_centers,mem_product,mem_insert,mem_singleton,in_tips]
  rcases a with ⟨l,_|p⟩
  · change (i≠l ∨ j≠l) ↔ _
    simp only [true_or,iff_true]; by_cases h : i=l
    · exact Or.inr (h ▸ e.symm)
    · exact Or.inl h
  · change (i=l ∨ j=l) ↔ _
    simp [eq_comm]

theorem cl_union {t s : ℕ} (i : Fin t) (p : Fin s) :
    neighbors (cliqueLeaves t s) (center i) ∪ neighbors (cliqueLeaves t s) (leaf i p) =
    centers t s ∪ ({i} : Finset (Fin t)).product (tips s) := by
  ext a
  simp only [mem_union,mem_neighbors,in_centers,mem_product,mem_singleton,in_tips]
  rcases a with ⟨l,_|q⟩
  · change (i≠l ∨ i=l) ↔ _; simp [em']
  · change (i=l ∨ False) ↔ _; simp [eq_comm]

theorem edge_formula (t s : ℕ) (ht : 2 ≤ t) : edgeSize (cliqueLeaves t s) = t+2*s := by
  let G := cliqueLeaves t s
  have up {a b : Vertex t s} (e : G.Adj a b) : (neighbors G a ∪ neighbors G b).card ≤ t+2*s := by
    rcases a with ⟨i,_|p⟩ <;> rcases b with ⟨j,_|q⟩
    · rw [cc_union (s:=s) e,union_count,card_pair e]
    · change i=j at e; subst j; rw [cl_union,union_count,card_singleton]; omega
    · change i=j at e; subst j; rw [union_comm,cl_union,union_count,card_singleton]; omega
    · exact False.elim e
  have high : edgeSize G ≤ t+2*s := by
    apply Finset.sup_le
    intro ab _
    by_cases e : G.Adj ab.1 ab.2
    · simp only [if_pos e]; convert up e using 3 <;> congr!
    · simp [e]
  let i : Fin t := ⟨0,by omega⟩
  let j : Fin t := ⟨1,by omega⟩
  have ne : i≠j := by intro eq; have := congrArg Fin.val eq; simp [i,j] at this
  have low := le_edgeSize G (show G.Adj (center i) (center j) from ne)
  have le : (neighbors G (center i) ∪ neighbors G (center j)).card ≤ edgeSize G := by
    convert low using 3 <;> congr!
  have eq : neighbors G (center i) ∪ neighbors G (center j) = centers t s ∪ ({i,j} : Finset (Fin t)).product (tips s) := cc_union ne
  rw [eq,union_count,card_pair ne] at le
  exact high.antisymm le

/-- The coefficient of the edge-neighborhood parameter approaches one half
on the private-leaf clique family with s=t² and t tending to infinity. -/
theorem sharp_coefficient :
    Tendsto (fun n : ℕ =>
      let t := n+2
      let G := cliqueLeaves t (t^2)
      (indepNumber G : ℝ) / ((edgeSize G : ℝ) * (domNumber G : ℝ))) atTop (𝓝 (1/2 : ℝ)) := by
  have inv : Tendsto (fun n : ℕ => ((n:ℝ)+2)⁻¹) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
    convert h using 1 <;> norm_num [Function.comp_def, Nat.cast_add,one_div,add_assoc]
  let f (n : ℕ) := ((n:ℝ)+2)⁻¹
  have lim : Tendsto (fun n => (1-f n+(f n)^3)/(2+f n)) atTop (𝓝 (1/2:ℝ)) := by
    have h := ((tendsto_const_nhds (x:=1)).sub inv |>.add (inv.pow 3)).div
      ((tendsto_const_nhds (x:=2)).add inv) (by norm_num)
    convert h using 1 <;> norm_num [f,Pi.div_def]
  apply lim.congr
  intro n
  let t := n+2
  have ht : 2≤t := by dsimp [t]; omega
  have hs : 2≤t^2 := by nlinarith
  change (1-f n+(f n)^3)/(2+f n) = (indepNumber (cliqueLeaves t (t^2)) : ℝ)/
    ((edgeSize (cliqueLeaves t (t^2)) : ℝ)*(domNumber (cliqueLeaves t (t^2)) : ℝ))
  rw [indep_formula t _ ht hs,edge_formula t _ ht,dom_formula t _ hs]
  push_cast [Nat.cast_sub (show 1 ≤ t by omega)]
  have p : (0:ℝ)<(t:ℝ) := by positivity
  have fval : f n=(t:ℝ)⁻¹ := by simp [f,t]
  rw [fval]
  field_simp
  ring

end LocalDomination.CliqueFamily
end
