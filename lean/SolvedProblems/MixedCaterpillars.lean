module

public import Mathlib.Data.List.Permutation
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.Data.Finite.Card
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace MixedCaterpillars

/-- Record consecutive descents, starting from a sentinel. At sentinel 0
the first entry is false, so this records exactly the usual descent set. -/
def scan (p : ℕ) : List ℕ → List Bool
  | [] => []
  | x :: xs => decide (p > x) :: scan x xs

theorem prefix_lift {k : ℕ} (a : List ℕ) {s t : List ℕ} (small : ∀ x ∈ a, x ≤ k)
    (step : ∀ p ≤ k, scan p s = scan p t) (p : ℕ) (hp : p ≤ k) :
    scan p (a++s) = scan p (a++t) := by
  induction a generalizing p with
  | nil => exact step _ hp
  | cons x xs ih =>
    simp only [List.cons_append, scan, List.cons.injEq, true_and]
    exact ih (fun y hy => small _ (by simp [hy])) _ (small _ (by simp))

theorem first_desc (k : ℕ) (a : List ℕ) (b : ℕ) (bs : List ℕ)
    (h : ∀ x ∈ a++b::bs, x ≤ k) :
    scan 0 (a ++ (k+2)::b::(bs++[k+1,k+3])) =
    scan 0 (a ++ (k+1)::b::(bs++[k+2,k+3])) := by
  apply prefix_lift (k := k) _ (fun x hx => h x (by simp [hx])) _ _ (Nat.zero_le k)
  intro p hp
  have hb := h b (by simp)
  simp only [scan, show ¬p>k+2 by omega, show ¬p>k+1 by omega, show k+2>b by omega,
    show k+1>b by omega, decide_true, decide_false, List.cons.injEq, true_and]
  apply prefix_lift (k := k) _ (fun x hx => h x (by simp [hx])) _ _ hb
  intro q hq
  simp [scan, show ¬q>k+1 by omega, show ¬q>k+2 by omega]

theorem last_desc (k : ℕ) (a b : List ℕ) (ha : ∀ x ∈ a, x ≤ k)
    (hb : ∀ x ∈ b, x < k) :
    scan 0 (a ++ k::(b++[k+2,k+1,k+3])) =
    scan 0 (a ++ (k+1)::(b++[k+2,k,k+3])) := by
  apply prefix_lift (k := k) _ ha _ _ (Nat.zero_le k)
  intro p hp
  simp only [scan, show ¬p>k by omega, show ¬p>k+1 by omega, decide_false, List.cons.injEq, true_and]
  cases b with
  | nil => simp [scan]
  | cons x xs =>
    have hx := hb x (by simp)
    simp only [List.cons_append, scan, show k>x by omega, show k+1>x by omega,
      decide_true, List.cons.injEq, true_and]
    apply prefix_lift (k := k) _ (fun y hy => (hb y (by simp [hy])).le) _ _ hx.le
    intro q hq
    simp [scan, show ¬q>k+2 by omega]

/-- Linear extensions of the side poset use each label 0,...,k once
and put no strictly larger element before a smaller one. -/
def side (k : ℕ) (lt : ℕ → ℕ → Prop) (w : List ℕ) : Prop :=
  w.Perm (List.range (k+1)) ∧ w.Pairwise (fun a b => ¬lt b a)

def pieces (k : ℕ) : Finset (List ℕ) :=
  (((List.range (k+1)).permutations).flatMap List.sublists).toFinset

theorem piece_mem {k} {lt} {w l : List ℕ} (h : side k lt w) (sub : l.Sublist w) :
    l ∈ pieces k := by
  apply List.mem_toFinset.mpr
  exact List.mem_flatMap.mpr ⟨w,List.mem_permutations.mpr h.1,List.mem_sublists.mpr sub⟩

abbrev Piece (k : ℕ) := {l : List ℕ // l ∈ pieces k}

/-- The place of u splits the side word in a source extension.
The vertices m and r come last. -/
abbrev Source (k : ℕ) (lt : ℕ → ℕ → Prop) :=
  {p : Piece k × Piece k // side k lt (p.1.val ++ p.2.val)}

/-- In a target extension the positions of u and m divide the side
word into three pieces. The vertex r comes last. -/
abbrev Target (k : ℕ) (lt : ℕ → ℕ → Prop) :=
  {p : Piece k × Piece k × Piece k // side k lt (p.1.val ++ (p.2.1.val ++ p.2.2.val))}

def sourceWord {k lt} (p : Source k lt) :=
  p.val.1.val ++ (k+2)::(p.val.2.val++[k+1,k+3])

def targetWord {k lt} (p : Target k lt) :=
  p.val.1.val ++ (k+1)::(p.val.2.1.val ++ (k+2)::(p.val.2.2.val++[k+3]))

def mkTarget {k lt} (a b c : List ℕ) (h : side k lt (a++(b++c))) : Target k lt :=
  ⟨(⟨a,piece_mem h (List.sublist_append_left ..)⟩,
    ⟨b,piece_mem h ((List.sublist_append_left b c).trans (List.sublist_append_right ..))⟩,
    ⟨c,piece_mem h ((List.sublist_append_right b c).trans (List.sublist_append_right ..))⟩),h⟩

def recover {k lt} (p : Target k lt) : List ℕ × List ℕ :=
  if p.val.2.2.val = [] then (p.val.1.val,p.val.2.1.val)
  else (p.val.1.val ++ k :: p.val.2.1.val,[])

theorem place_last {k lt} (maximal : ∀ x ≤ k, ¬lt k x) (a b : List ℕ)
    (w : side k lt (a++k::b)) : side k lt (a++(b++[k])) := by
  have hperm : (a++(b++[k])).Perm (a++k::b) :=
    by simpa using (List.perm_middle (l₁ := b) (l₂ := []) (a := k)).append_left a
  refine ⟨hperm.trans w.1, ?_⟩
  obtain ⟨hA,hKB,across⟩ := List.pairwise_append.mp w.2
  obtain ⟨_,hB⟩ := List.pairwise_cons.mp hKB
  apply List.pairwise_append.mpr
  refine ⟨hA, List.pairwise_append.mpr ⟨hB, by simp, ?_⟩, ?_⟩
  · intro x hx y hy
    have ey : y=k := by simpa using hy
    subst y
    apply maximal
    have hm := w.1.mem_iff.mp (show x ∈ a++k::b by simp [hx])
    simpa using (Nat.le_of_lt_succ (List.mem_range.mp hm))
  · intro x hx y hy
    apply across x hx
    simpa [or_comm] using hy

theorem witness {k lt} (maximal : ∀ x ≤ k, ¬lt k x) (p : Source k lt) :
    ∃ q : Target k lt, recover q = (p.val.1.val,p.val.2.val) ∧
      scan 0 (sourceWord p) = scan 0 (targetWord q) := by
  obtain ⟨⟨⟨a,ha⟩,⟨b,hb⟩⟩,w⟩ := p
  have sm (x) (hx : x ∈ a++b) : x ≤ k := Nat.le_of_lt_succ (List.mem_range.mp (w.1.mem_iff.mp hx))
  cases b with
  | cons v vs =>
    let q := mkTarget a (v::vs) [] (by simpa using w)
    exact ⟨q, rfl, by simpa [q,sourceWord,targetWord,mkTarget] using first_desc k a v vs sm⟩
  | nil =>
    have wa : side k lt a := by simpa using w
    have hz : k ∈ a := wa.1.mem_iff.mpr (by simp)
    obtain ⟨u,v,h⟩ := List.append_of_mem hz
    subst a
    have hvnz := List.Nodup.of_append_right (wa.1.nodup_iff.mpr List.nodup_range)
    have hv : ∀ x ∈ v, x < k := by
      intro x hx
      have hbound := sm x (by simp [hx])
      have hne := (List.nodup_cons.mp hvnz).1
      exact lt_of_le_of_ne hbound (fun e => hne (e ▸ hx))
    let q := mkTarget u v [k] (place_last maximal u v wa)
    refine ⟨q, rfl, ?_⟩
    simpa [sourceWord,targetWord,mkTarget,q,List.append_assoc] using
      last_desc k u v (fun x hx => sm x (by simp [hx])) hv

/-- Every descent fiber injects, giving the fundamental-coefficient
inequality by the descent expansion of linear extensions. -/
theorem fundamental_positive {k lt} (maximal : ∀ x ≤ k, ¬lt k x) (D : List Bool) :
    Nat.card {p : Source k lt // scan 0 (sourceWord p) = D} ≤
      Nat.card {q : Target k lt // scan 0 (targetWord q) = D} := by
  classical
  let pick (p : Source k lt) := (witness maximal p).choose
  have good (p : Source k lt) := (witness maximal p).choose_spec
  let image (p : {p : Source k lt // scan 0 (sourceWord p) = D}) :
      {q : Target k lt // scan 0 (targetWord q) = D} := ⟨pick p, (good p).2.symm.trans p.2⟩
  apply Nat.card_le_card_of_injective image
  intro p s equ
  have e : pick p = pick s := congrArg Subtype.val equ
  have raw := ((good p).1.symm.trans (congrArg recover e)).trans (good s).1
  exact Subtype.ext (Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst raw)) (Subtype.ext (congrArg Prod.snd raw))))

end MixedCaterpillars
