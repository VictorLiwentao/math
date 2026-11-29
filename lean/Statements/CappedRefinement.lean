module

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace CappedRefinement

open SimpleGraph
open scoped Classical

def Shade : ℕ → Type
  | 0 => Unit
  | n+1 => Shade n × (Shade n → ℕ)

noncomputable def neighbors {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : Finset V :=
  Finset.univ.filter (G.Adj v)

/-- The pair itself is the injective hash of the previous color and the clipped counts. -/
noncomputable def color {V : Type} [Fintype V] (G : SimpleGraph V) (cap : ℕ) :
    (n : ℕ) → V → Shade n
  | 0, _ => ()
  | n+1, v => (color G cap n v, fun a =>
      min cap (((neighbors G v).filter fun w => color G cap n w = a).card))

noncomputable def histogram {V : Type} [Fintype V] (G : SimpleGraph V) (c n : ℕ)
    (a : Shade n) := (Finset.univ.filter fun v => color G c n v = a).card

def Same {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (cap : ℕ) := ∀ n a, histogram G cap n a = histogram H cap n a

noncomputable def saturated (c : ℕ) : (n : ℕ) → Shade n
  | 0 => ()
  | n+1 => (saturated c n, fun a => if saturated c n = a then c else 0)

theorem saturation {V : Type} [Fintype V] (G : SimpleGraph V) (c : ℕ)
    (large : ∀ v, c ≤ (neighbors G v).card) (n : ℕ) (v : V) :
    color G c n v = saturated c n := by
  classical
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    apply Prod.ext (ih v)
    funext a
    by_cases e : saturated c n = a
    · simp [color,saturated,ih,e,min_eq_left (large v)]
    · simp [color,saturated,ih,e]

theorem same_dense {V : Type} [Fintype V] {G H : SimpleGraph V} {c : ℕ}
    (hG : ∀ v, c ≤ (neighbors G v).card) (hH : ∀ v, c ≤ (neighbors H v).card) : Same G H c := by
  intro n a
  simp [histogram,saturation G c hG,saturation H c hH]

abbrev Bi (s : ℕ) := completeBipartiteGraph (Fin s) (Fin s)

theorem bi_degree (s : ℕ) (v : Fin s ⊕ Fin s) : s ≤ (neighbors (Bi s) v).card := by
  classical
  cases v with
  | inl v =>
    let e : Fin s ↪ Fin s ⊕ Fin s := ⟨Sum.inr, Sum.inr_injective⟩
    have sub : Finset.univ.map e ⊆ neighbors (Bi s) (.inl v) := by
      intro x hx
      obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl ⟨rfl,rfl⟩⟩
    simpa using Finset.card_le_card sub
  | inr v =>
    let e : Fin s ↪ Fin s ⊕ Fin s := ⟨Sum.inl, Sum.inl_injective⟩
    have sub : Finset.univ.map e ⊆ neighbors (Bi s) (.inr v) := by
      intro x hx
      obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr ⟨rfl,rfl⟩⟩
    simpa using Finset.card_le_card sub

theorem degree_mono {V : Type} [Fintype V] {G H : SimpleGraph V} (le : G ≤ H) (v : V) :
    (neighbors G v).card ≤ (neighbors H v).card :=
  Finset.card_le_card (fun _ hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _,le (Finset.mem_filter.mp hw).2⟩)

theorem bi_connected (s : ℕ) [NeZero s] : (Bi s).Connected := by
  constructor
  intro u v
  cases u with
  | inl u =>
    cases v with
    | inr v => exact (show (Bi s).Adj (.inl u) (.inr v) from Or.inl ⟨rfl,rfl⟩).reachable
    | inl v =>
      have a : (Bi s).Adj (.inl u) (.inr 0) := Or.inl ⟨rfl,rfl⟩
      have b : (Bi s).Adj (.inr 0) (.inl v) := Or.inr ⟨rfl,rfl⟩
      exact a.reachable.trans b.reachable
  | inr u =>
    cases v with
    | inl v => exact (show (Bi s).Adj (.inr u) (.inl v) from Or.inr ⟨rfl,rfl⟩).reachable
    | inr v =>
      have a : (Bi s).Adj (.inr u) (.inl 0) := Or.inr ⟨rfl,rfl⟩
      have b : (Bi s).Adj (.inl 0) (.inr v) := Or.inl ⟨rfl,rfl⟩
      exact a.reachable.trans b.reachable

noncomputable def homCount {n : ℕ} {V : Type} (P : SimpleGraph (Fin n)) (G : SimpleGraph V) :=
  Nat.card (P →g G)

theorem strict_counts {n s : ℕ} (hs : n ≤ s) (P : SimpleGraph (Fin n))
    {a b} (edge : P.Adj a b) : homCount P (Bi s) < homCount P (⊤ : SimpleGraph (Fin s ⊕ Fin s)) := by
  classical
  let T := (⊤ : SimpleGraph (Fin s ⊕ Fin s))
  let inc (f : P →g Bi s) : P →g T := (Hom.ofLE le_top).comp f
  have inj : Function.Injective inc := by
    intro f g eq
    ext x
    exact DFunLike.congr_fun eq x
  let place (x : Fin n) : Fin s ⊕ Fin s := .inl (Fin.castLE hs x)
  let missing : P →g T := ⟨place,fun {u v} h => (top_adj _ _).mpr (by
    intro eq
    have castEq : Fin.castLE hs u = Fin.castLE hs v := Sum.inl.inj eq
    exact h.ne (Fin.ext (congrArg (fun z : Fin s => z.val) castEq)))⟩
  have notOnto : ¬Function.Surjective inc := by
    intro hon
    obtain ⟨f,ef⟩ := hon missing
    have ha : f a = place a := DFunLike.congr_fun ef a
    have hb : f b = place b := DFunLike.congr_fun ef b
    have ge : (Bi s).Adj (f a) (f b) := f.map_rel' edge
    rw [ha,hb] at ge
    simpa [place,Bi,completeBipartiteGraph_adj] using ge
  letI := Fintype.ofFinite (P →g Bi s)
  letI := Fintype.ofFinite (P →g T)
  simpa only [homCount,Nat.card_eq_fintype_card] using Fintype.card_lt_of_injective_not_surjective inc inj notOnto

theorem first_color {V : Type} [Fintype V] (G : SimpleGraph V) (c : ℕ) (x : V) :
    color G c 1 x = ((),fun _ : Unit => min c (neighbors G x).card) := by
  classical
  refine Prod.ext ?_ ?_
  · rfl
  funext u
  cases u
  simp only [color]
  apply congrArg (min c)
  apply congrArg Finset.card
  apply Finset.filter_eq_self.mpr
  intro w hw
  rfl

theorem path_end : neighbors (pathGraph 3) 0 = {1} := by
  classical
  ext v
  simp only [neighbors,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,pathGraph_adj]
  fin_cases v <;> decide

theorem clique_degree3 (v : Fin 3) : (neighbors (⊤ : SimpleGraph (Fin 3)) v).card = 2 := by
  classical
  have eq : neighbors (⊤ : SimpleGraph (Fin 3)) v = Finset.univ.erase v := by
    ext x
    simp [neighbors,top_adj,ne_comm]
  simp [eq]

theorem path_clique_distinct {c : ℕ} (cap : 2 ≤ c) : ¬Same (pathGraph 3) (⊤ : SimpleGraph (Fin 3)) c := by
  classical
  intro same
  let witness := color (pathGraph 3) c 1 0
  have pos : 0 < histogram (pathGraph 3) c 1 witness :=
    Finset.card_pos.mpr ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  have he := same 1 witness
  rw [he] at pos
  obtain ⟨v,hv⟩ := Finset.card_pos.mp pos
  have eq := (Finset.mem_filter.mp hv).2
  have counts := congrFun (congrArg Prod.snd eq) ()
  change (color (⊤ : SimpleGraph (Fin 3)) c 1 v).2 () = (color (pathGraph 3) c 1 0).2 () at counts
  simp [first_color,clique_degree3,path_end,min_eq_right cap,min_eq_right (show 1 ≤ c by omega)] at counts

theorem empty_counts {n : ℕ} {P : SimpleGraph (Fin n)} (noEdge : ∀ a b, ¬P.Adj a b)
    {V : Type} (G H : SimpleGraph V) : homCount P G = homCount P H := by
  let equ : (P →g G) ≃ (P →g H) :=
    ⟨fun f => ⟨f,fun {a b} h => (noEdge a b h).elim⟩,
     fun f => ⟨f,fun {a b} h => (noEdge a b h).elim⟩,fun _ => rfl,fun _ => rfl⟩
  exact Nat.card_congr equ

/-- No family of ordinary homomorphism counts represents capped refinement, even
when both input graphs must be finite, connected, and on the same vertex set. -/
theorem no_count_family (c : ℕ) (hc : 2 ≤ c) :
    ¬∃ family : (n : ℕ) → Set (SimpleGraph (Fin n)),
      ∀ (V : Type) [Fintype V] (G H : SimpleGraph V), G.Connected → H.Connected →
        (Same G H c ↔ ∀ n (P : SimpleGraph (Fin n)), P ∈ family n → homCount P G = homCount P H) := by
  classical
  rintro ⟨family,represents⟩
  have empty (n) (P : SimpleGraph (Fin n)) (hP : P ∈ family n) (a b) : ¬P.Adj a b := by
    intro edge
    let s := c+n+1
    haveI : NeZero s := ⟨by dsimp [s]; omega⟩
    have deg : ∀ v, c ≤ (neighbors (Bi s) v).card := fun v => le_trans (by dsimp [s]; omega) (bi_degree s v)
    have consistent := same_dense deg (fun v => (deg v).trans (degree_mono (H := ⊤) le_top v))
    have agree := (represents _ (Bi s) ⊤ (bi_connected s) (connected_top_iff.mpr inferInstance)).mp consistent n P hP
    exact (strict_counts (s := s) (by dsimp [s]; omega) P edge).ne agree
  apply path_clique_distinct hc
  apply (represents (Fin 3) _ _ (connected_pathGraph_add_one 2) (connected_top_iff.mpr inferInstance)).mpr
  exact fun n P hP => empty_counts (empty n P hP) _ _

end CappedRefinement
