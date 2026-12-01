module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Permutation
public import Mathlib.Order.Extension.Linear
public import Mathlib.Order.Hom.Set
public import Mathlib.Order.WellFoundedSet
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Sets.Closeds
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Algebra.Group.Action.Pi

@[expose] public section

namespace AffineCompact

/-- Push an integral weight vector along a map between finite sets. -/
noncomputable def marginal {X : Type u} {Y : Type v} [Fintype X]
    (f : X → Y) (m : X → ℤ) (y : Y) : ℤ := by
  classical
  exact ∑ x, if f x = y then m x else 0

noncomputable def point {X : Type u} (x : X) (v : ℤ) (z : X) : ℤ := by
  classical
  exact if z = x then v else 0

private theorem marginal_sub {X : Type u} {Y : Type v} [Fintype X]
    (f : X → Y) (a b : X → ℤ) (y : Y) :
    marginal f (fun x => a x - b x) y = marginal f a y - marginal f b y := by
  classical
  rw [marginal, marginal, marginal, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun x _ => by by_cases h : f x = y <;> simp [h])

private theorem marginal_add {X : Type u} {Y : Type v} [Fintype X]
    (f : X → Y) (a b : X → ℤ) (y : Y) :
    marginal f (fun x => a x + b x) y = marginal f a y + marginal f b y := by
  classical
  rw [marginal, marginal, marginal, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun x _ => by by_cases h : f x = y <;> simp [h])

private theorem marginal_point {X : Type u} {Y : Type v} [Fintype X]
    (f : X → Y) (x : X) (a : ℤ) (y : Y) : marginal f (point x a) y = point (f x) a y := by
  classical
  unfold marginal
  rw [Finset.sum_eq_single x]
  · by_cases h : y = f x <;> simp [point, h, Ne.symm]
  · intro z _ h
    simp [point,h]
  · simp

private theorem marginal_one_fiber {X : Type u} {Y : Type v} [Fintype X]
    (f : X → Y) (m : X → ℤ) (x : X)
    (h : ∀ y, y ≠ x → f y = f x → m y = 0) : marginal f m (f x) = m x := by
  classical
  unfold marginal
  rw [Finset.sum_eq_single x]
  · simp
  · intro z _ hz
    split <;> first | exact h z hz (by assumption) | rfl
  · simp

/-- A full word projects to a word on each one-point deletion. The two maps
from one-point faces to each common two-point deletion agree on each full word. -/
structure Deletions (W : Type u) (I : Type v) (F : I → Type w) (R : I → I → Type z) where
  face : ∀ i, W → F i
  left : ∀ i j, F i → R i j
  right : ∀ i j, F j → R i j
  commute : ∀ i j t, left i j (face i t) = right i j (face j t)

namespace Deletions
variable {W : Type u} {I : Type v} {F : I → Type w} {R : I → I → Type z}
variable (D : Deletions W I F R)

/-- Every older facet meeting a new facet on a ridge produces an older facet
meeting it on one of the two intervening codimension-one faces. The list removes
facets in reverse shelling order. -/
def Shelled : List W → Prop
  | [] => True
  | t :: old => (∀ s ∈ old, ∀ i j, i ≠ j →
      D.left i j (D.face i s) = D.left i j (D.face i t) →
      (∃ u ∈ old, D.face i u = D.face i t) ∨ (∃ u ∈ old, D.face j u = D.face j t)) ∧
      Shelled old

def Compatible [∀ i, Fintype (F i)] (m : ∀ i, F i → ℤ) : Prop :=
  ∀ i j r, marginal (D.left i j) (m i) r = marginal (D.right i j) (m j) r

def Supported (l : List W) (m : ∀ i, F i → ℤ) : Prop :=
  ∀ i x, m i x ≠ 0 → ∃ t ∈ l, D.face i t = x

/-- Compatible codimension-one marginals supported by the shelling have a
simultaneous integral lift. Negative weights are allowed. The new faces of the
last facet all have the same coefficient, by their common-ridge equations. -/
theorem lift_shell [Fintype W] [∀ i, Fintype (F i)] (l : List W) (hs : D.Shelled l)
    (m : ∀ i, F i → ℤ) (hc : D.Compatible m) (hm : D.Supported l m) :
    ∃ c : W → ℤ, ∀ i x, marginal (D.face i) c x = m i x := by
  classical
  induction l generalizing m with
  | nil =>
    refine ⟨fun _ => 0, fun i x => ?_⟩
    have hz : m i x = 0 := by
      by_contra h
      obtain ⟨_,hh,_⟩ := hm i x h
      exact List.not_mem_nil hh
    simp [marginal,hz]
  | cons t old ih =>
    let newFace := fun i => ¬ ∃ w ∈ old, D.face i w = D.face i t
    have same {i j} (ni : newFace i) (nj : newFace j) :
        m i (D.face i t) = m j (D.face j t) := by
      by_cases eq : i = j
      · subst j
        rfl
      have no_old (s : W) (hso : s ∈ old) :
          D.left i j (D.face i s) ≠ D.left i j (D.face i t) :=
        fun e => (hs.1 s hso i j eq e).elim ni nj
      have lone_i := marginal_one_fiber (D.left i j) (m i) (D.face i t) (by
        intro x hxt hx
        by_contra mn
        obtain ⟨s,hs',rfl⟩ := hm i x mn
        rcases List.mem_cons.mp hs' with rfl | ho
        · exact hxt rfl
        · exact no_old s ho hx)
      have lone_j := marginal_one_fiber (D.right i j) (m j) (D.face j t) (by
        intro x hxt hx
        by_contra mn
        obtain ⟨s,hs',rfl⟩ := hm j x mn
        rcases List.mem_cons.mp hs' with rfl | ho
        · exact hxt rfl
        · exact no_old s ho ((D.commute i j s).trans (hx.trans (D.commute i j t).symm)))
      rw [← lone_i, ← lone_j, ← D.commute i j t, hc]
    let a := if h : ∃ i, newFace i then m h.choose (D.face h.choose t) else 0
    have ha {i} (hn : newFace i) : a = m i (D.face i t) := by
      have h : ∃ i, newFace i := ⟨i,hn⟩
      simp only [a,dite_eq_left h]
      exact same h.choose_spec hn
    let rest := fun i x => m i x - point (D.face i t) a x
    have restComp : D.Compatible rest := by
      intro i j r
      simp only [rest, marginal_sub, marginal_point, hc i j r, D.commute i j t]
    have restSupp : D.Supported old rest := by
      intro i x nz
      by_contra no
      by_cases hx : x = D.face i t
      · subst x
        exact nz (by simp [rest, point, ha no])
      · have zero : m i x = 0 := by
          by_contra h
          obtain ⟨s,hso,hsx⟩ := hm i x h
          rcases List.mem_cons.mp hso with rfl | ho
          · exact hx hsx.symm
          · exact no ⟨s,ho,hsx⟩
        exact nz (by simp [rest,point,hx,zero])
    obtain ⟨v,hv⟩ := ih hs.2 rest restComp restSupp
    exact ⟨fun w => v w + point t a w, fun i x => by simp [marginal_add, hv, marginal_point, rest]⟩

end Deletions
end AffineCompact

namespace AffineCompact

variable {A : Type u} [DecidableEq A]

/-- A linear extension of the induced strict poset on S, recorded as a
duplicate-free word. A later letter can never be below an earlier letter. -/
structure Word (P : A → A → Prop) (S : Finset A) where
  letters : List A
  nodup : letters.Nodup
  support : ∀ a, a ∈ letters ↔ a ∈ S
  respects : letters.Pairwise (fun a b => ¬ P b a)

namespace Word
variable {P : A → A → Prop} {S : Finset A}

omit [DecidableEq A] in
theorem ext {x y : Word P S} (h : x.letters = y.letters) : x = y := by
  cases x
  cases y
  congr

noncomputable instance : Fintype (Word P S) := by
  classical
  let l := S.toList
  let full := l.permutations.toFinset
  have incl (x : Word P S) : x.letters ∈ full := by
    apply List.mem_toFinset.mpr
    apply List.mem_permutations.mpr
    apply (List.perm_ext_iff_of_nodup x.nodup S.nodup_toList).mpr
    intro a
    exact (x.support a).trans Finset.mem_toList.symm
  exact Fintype.ofInjective (fun x : Word P S => (⟨x.letters,incl x⟩ : full))
    (fun _ _ eq => ext (congrArg Subtype.val eq))

/-- Delete one letter if it occurs. -/
def drop (w : Word P S) (a : A) : Word P (S.erase a) where
  letters := w.letters.filter (· != a)
  nodup := w.nodup.filter _
  support z := ⟨fun h => Finset.mem_erase.mpr ⟨bne_iff_ne.mp (List.mem_filter.mp h).2,
    (w.support z).mp (List.mem_filter.mp h).1⟩, fun h => List.mem_filter.mpr
    ⟨(w.support z).mpr (Finset.mem_erase.mp h).2,bne_iff_ne.mpr (Finset.mem_erase.mp h).1⟩⟩
  respects := w.respects.sublist (List.filter_sublist ..)

private def put [DecidableRel P] (a : A) : List A → List A
  | [] => [a]
  | x :: l => if P a x then a :: x :: l else x :: put a l

omit [DecidableEq A] in
private theorem mem_put [DecidableRel P] (a x : A) (l : List A) :
    x ∈ put (P := P) a l ↔ x = a ∨ x ∈ l := by
  induction l with
  | nil => simp [put]
  | cons b l ih =>
    by_cases h : P a b <;> simp [put,h,ih,or_left_comm]

omit [DecidableEq A] in
private theorem nodup_put [DecidableRel P] (a : A) (l : List A) (n : l.Nodup)
    (h : a ∉ l) : (put (P := P) a l).Nodup := by
  induction l with
  | nil => simp [put]
  | cons x l ih =>
    have hx := List.nodup_cons.mp n
    by_cases ax : P a x
    · simpa [put,ax] using And.intro h n
    · simp only [put,ite_eq_right ax,List.nodup_cons,mem_put]
      exact ⟨fun | .inl hx' => h (List.mem_cons.mpr (Or.inl hx'.symm)) | .inr hxl => hx.1 hxl,
        ih hx.2 (fun hh => h (List.mem_cons_of_mem _ hh))⟩

omit [DecidableEq A] in
private theorem put_respects [DecidableRel P] (trans : ∀ {x y z}, P x y → P y z → P x z)
    (ir : ∀ x, ¬ P x x) (a : A) (l : List A) (ok : l.Pairwise (fun x y => ¬ P y x)) :
    (put (P := P) a l).Pairwise (fun x y => ¬ P y x) := by
  induction l with
  | nil => simp [put]
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.pairwise_cons.mp ok
    by_cases ax : P a x
    · simp only [put,ite_eq_left ax,List.pairwise_cons]
      refine ⟨?_,hx,hl⟩
      intro z hz hza
      rcases List.mem_cons.mp hz with rfl | hzl
      · exact ir _ (trans hza ax)
      · exact hx _ hzl (trans hza ax)
    · simp only [put,ite_eq_right ax,List.pairwise_cons]
      refine ⟨?_,ih hl⟩
      intro z hz
      rcases (mem_put a z l).mp hz with rfl | hzl
      · exact ax
      · exact hx z hzl

private theorem remove_put [DecidableRel P] (a : A) (l : List A) (ha : a ∉ l) :
    (put (P := P) a l).filter (· != a) = l := by
  have plain {s : List A} (h : a ∉ s) : s.filter (· != a) = s := by
    apply List.filter_eq_self.mpr
    intro x hx
    simpa using (show x ≠ a from fun e => h (e ▸ hx))
  induction l with
  | nil => simp [put]
  | cons b l ih =>
    have hne : b ≠ a := fun e => ha (List.mem_cons.mpr (Or.inl e.symm))
    have hn : a ∉ l := fun h => ha (List.mem_cons_of_mem _ h)
    by_cases h : P a b <;> simp [put,h,hne,plain hn,ih hn]

/-- An extension of a one-point deletion can always be completed. Insert the
missing point immediately before its first successor, or at the end. -/
theorem extend_drop [DecidableRel P] (trans : ∀ {x y z}, P x y → P y z → P x z)
    (ir : ∀ x, ¬ P x x) {a : A} (ha : a ∈ S) (w : Word P (S.erase a)) :
    ∃ t : Word P S, (t.drop a).letters = w.letters := by
  have missing : a ∉ w.letters := fun h => Finset.notMem_erase a S ((w.support a).mp h)
  let t : Word P S := {
    letters := put (P := P) a w.letters
    nodup := nodup_put (P := P) a _ w.nodup missing
    support := by
      intro x
      rw [mem_put, w.support, Finset.mem_erase]
      by_cases e : x = a <;> simp [e, ha]
    respects := put_respects (P := P) trans ir a _ w.respects }
  exact ⟨t,remove_put (P := P) a _ missing⟩

end Word

/-- The codimension-two datum is simply the word with both indicated vertices
deleted; the underlying list records the full induced order. -/
def wordDeletions (P : A → A → Prop) (S : Finset A) :
    Deletions (Word P S) {x // x ∈ S} (fun i => Word P (S.erase i.val)) (fun _ _ => List A) where
  face i t := t.drop i.val
  left _ j w := w.letters.filter (· != j.val)
  right i _ w := w.letters.filter (· != i.val)
  commute i j w := by
    simp only [Word.drop, List.filter_filter]
    congr 1
    funext x
    exact Bool.and_comm ..

end AffineCompact

namespace AffineCompact

variable {A : Type u} [LinearOrder A]

omit [LinearOrder A] in
/-- The part before the first retained letter contains no other retained letter. -/
private theorem omitted_prefix (keep : A → Bool) (a : A) (p q r : List A)
    (nd : (p ++ a :: q).Nodup) (eq : (p ++ a :: q).filter keep = a :: r) :
    ∀ x ∈ p, keep x = false := by
  induction p with
  | nil => simp
  | cons b p ih =>
    change (b :: (p ++ a :: q)).Nodup at nd
    by_cases hb : keep b = true
    · have eq' : b :: (p ++ a :: q).filter keep = a :: r := by simpa [hb] using eq
      have hba := (List.cons.inj eq').1
      exact (nd.notMem (hba ▸ (by simp))).elim
    · have eq' : (p ++ a :: q).filter keep = a :: r := by simpa [hb] using eq
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hp
      · exact Bool.eq_false_iff.mpr hb
      · exact ih (List.nodup_cons.mp nd).2 eq' x hp

/-- Between a larger first point and a smaller endpoint lies an adjacent
descent. Here every possible left endpoint is outside the retained subword. -/
private theorem find_descent (keep : A → Bool) {a b : A} (ab : a < b)
    (p q : List A) (outside : ∀ x ∈ b :: p, keep x = false) :
    ∃ (s : List A) (x y : A) (t : List A), b :: (p ++ a :: q) = s ++ x :: y :: t ∧
      y < x ∧ keep x = false := by
  induction p generalizing b with
  | nil => exact ⟨[], b, a, q, rfl, ab, outside b List.mem_cons_self⟩
  | cons c p ih =>
    by_cases cb : c < b
    · exact ⟨[], b, c, p ++ a :: q, rfl, cb, outside b List.mem_cons_self⟩
    · obtain ⟨s,x,y,t,eq,hy,hx⟩ := ih (lt_of_lt_of_le ab (le_of_not_gt cb))
        (fun z hz => outside z (List.mem_cons_of_mem _ hz))
      exact ⟨b :: s, x, y, t, congrArg (b :: ·) eq, hy, hx⟩

private theorem swap_respects {P : A → A → Prop} (lext : ∀ {x y}, P x y → x < y)
    (s t : List A) (x y : A) (hyx : y < x)
    (old : (s ++ x :: y :: t).Pairwise (fun a b => ¬ P b a)) :
    (s ++ y :: x :: t).Pairwise (fun a b => ¬ P b a) := by
  obtain ⟨hs,ht,cross⟩ := List.pairwise_append.mp old
  obtain ⟨xt,yt,tt⟩ := (show (∀ z ∈ y :: t, ¬ P z x) ∧ (∀ z ∈ t, ¬ P z y) ∧
      t.Pairwise (fun a b => ¬ P b a) by simpa only [List.pairwise_cons] using ht)
  apply List.pairwise_append.mpr
  refine ⟨hs, List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_,tt⟩⟩, ?_⟩
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact fun h => (lt_asymm hyx) (lext h)
    · exact yt _ hz
  · exact fun z hz => xt z (List.mem_cons_of_mem _ hz)
  · intro a ha b hb
    exact cross a ha b ((List.Perm.swap x y t).subset hb)

private theorem prefix_lt (s : List A) (x y : A) (t : List A) (hyx : y < x) :
    s ++ y :: x :: t < s ++ x :: y :: t := by
  induction s with
  | nil => exact List.cons_lt_cons_iff.mpr (Or.inl hyx)
  | cons _ _ ih => exact List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl, ih⟩)

/-- If an earlier linear extension agrees on a retained subword, a single
omitted letter can be moved to obtain an earlier linear extension. The lexicographic
reference order extends P; it need not be the auxiliary order in the manuscript. -/
private theorem word_shell {P : A → A → Prop} (lext : ∀ {x y}, P x y → x < y)
    (keep : A → Bool) (u w : List A) (pe : u.Perm w) (nd : w.Nodup)
    (pu : u.Pairwise (fun a b => ¬ P b a)) (pw : w.Pairwise (fun a b => ¬ P b a))
    (lt : u < w) (same : u.filter keep = w.filter keep) :
    ∃ (v : List A) (x : A), v.Perm w ∧ v.Pairwise (fun a b => ¬ P b a) ∧ v < w ∧
      keep x = false ∧ v.filter (· != x) = w.filter (· != x) := by
  induction u generalizing w with
  | nil =>
    have wn := pe.nil_eq
    subst w
    exact (lt_irrefl _ lt).elim
  | cons a us ih =>
    cases w with
    | nil => exact (List.not_mem_nil (pe.subset List.mem_cons_self)).elim
    | cons b ws =>
      rcases List.cons_lt_cons_iff.mp lt with ab | ⟨eq,tailLt⟩
      · have ane : a ≠ b := ne_of_lt ab
        have ain : a ∈ b :: ws := pe.subset List.mem_cons_self
        by_cases ka : keep a = true
        · obtain ⟨p,q,hws⟩ := List.append_of_mem ((List.mem_cons.mp ain).resolve_left ane)
          subst ws
          have kept : (b :: (p ++ a :: q)).filter keep = a :: us.filter keep := by
            simpa [ka] using same.symm
          have outside := omitted_prefix keep a (b :: p) q (us.filter keep) nd kept
          obtain ⟨s,x,y,t,eq,hyx,kx⟩ := find_descent keep ab p q outside
          rw [eq] at pw ⊢
          refine ⟨s ++ y :: x :: t, x, (List.Perm.swap x y t).append_left s,
            swap_respects (P := P) lext s t x y hyx pw, prefix_lt s x y t hyx, kx, ?_⟩
          simp [List.filter_append, ne_of_lt hyx]
        · let rest := (b :: ws).erase a
          have pv : (a :: rest).Perm (b :: ws) := (List.perm_cons_erase ain).symm
          have restPerm : rest.Perm us := (pv.trans pe.symm).cons_inv
          have ok : (a :: rest).Pairwise (fun a b => ¬ P b a) :=
            List.pairwise_cons.mpr ⟨fun z hz => (List.pairwise_cons.mp pu).1 z (restPerm.subset hz),
              pw.sublist List.erase_sublist⟩
          refine ⟨a :: rest, a, pv, ok, List.cons_lt_cons_iff.mpr (Or.inl ab),
            Bool.eq_false_iff.mpr ka, ?_⟩
          change (a :: (b :: ws).erase a).filter (· != a) = (b :: ws).filter (· != a)
          simp [nd.erase_eq_filter, List.filter_filter]
      · subst b
        have eq' : us.filter keep = ws.filter keep := by
          by_cases k : keep a = true <;> simpa [k] using same
        obtain ⟨v,x,pv,ok,vlt,kx,fx⟩ := ih ws pe.cons_inv (List.nodup_cons.mp nd).2
          (List.pairwise_cons.mp pu).2 (List.pairwise_cons.mp pw).2 tailLt eq'
        refine ⟨a :: v, x, pv.cons _, List.pairwise_cons.mpr ⟨?_,ok⟩,
          List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl,vlt⟩), kx, ?_⟩
        · exact fun z hz => (List.pairwise_cons.mp pw).1 z (pv.subset hz)
        · by_cases h : a = x <;> simp [h,fx]

private theorem descending_shell {W I : Type*} [LinearOrder W] {F : I → Type*}
    {R : I → I → Type*} (D : Deletions W I F R)
    (localShell : ∀ u w : W, u < w → ∀ i j, i ≠ j →
      D.left i j (D.face i u) = D.left i j (D.face i w) →
      ∃ v : W, v < w ∧ (D.face i v = D.face i w ∨ D.face j v = D.face j w))
    (l : List W) (sorted : l.Pairwise (· > ·))
    (down : ∀ w ∈ l, ∀ v, v < w → v ∈ l) : D.Shelled l := by
  induction l with
  | nil => trivial
  | cons w l ih =>
    have before := List.pairwise_cons.mp sorted
    constructor
    · intro u hu i j ne eq
      obtain ⟨v,hv,h⟩ := localShell u w (before.1 u hu) i j ne eq
      have hvl := (List.mem_cons.mp (down w List.mem_cons_self v hv)).resolve_left hv.ne
      exact h.elim (fun h => Or.inl ⟨v,hvl,h⟩) (fun h => Or.inr ⟨v,hvl,h⟩)
    · apply ih before.2
      intro u hu v hv
      exact (List.mem_cons.mp (down u (List.mem_cons_of_mem _ hu) v hv)).resolve_left
        (lt_trans hv (before.1 _ hu)).ne

/-- The complex of linear-extension words admits the ridge shelling used for
integer marginal lifting, for every finite induced poset. -/
theorem linear_extension_shell {P : A → A → Prop} (lext : ∀ {x y}, P x y → x < y)
    (S : Finset A) : ∃ l : List (Word P S), (∀ w, w ∈ l) ∧ (wordDeletions P S).Shelled l := by
  classical
  let _ := LinearOrder.lift' (fun w : Word P S => w.letters) (fun _ _ => Word.ext)
  let l := (Finset.univ : Finset (Word P S)).sort (· ≥ ·)
  have all_mem (w : Word P S) : w ∈ l  := by simp [l]
  refine ⟨l, all_mem, descending_shell _ ?_ l Finset.univ.sortedGT_sort.pairwise
    (fun _ _ v _ => all_mem v)⟩
  intro u w lt i j _ agree
  let keep := fun a => (a != j.val) && (a != i.val)
  have same : u.letters.filter keep = w.letters.filter keep := by
    simpa [wordDeletions, Word.drop, List.filter_filter, keep] using agree
  have pe : u.letters.Perm w.letters := (List.perm_ext_iff_of_nodup u.nodup w.nodup).mpr
    (fun x => (u.support x).trans (w.support x).symm)
  obtain ⟨v,x,pv,hv,vlt,kx,eq⟩ := word_shell (P := P) lext keep u.letters w.letters pe w.nodup
    u.respects w.respects lt same
  let z : Word P S := ⟨v, pv.nodup_iff.mpr w.nodup, fun a => pv.mem_iff.trans (w.support a), hv⟩
  refine ⟨z,vlt,?_⟩
  have e : x = j.val ∨ x = i.val := by
    by_cases hj : x = j.val
    · exact Or.inl hj
    · right
      by_contra hi
      simp [keep,hj,hi] at kx
  rcases e with e | e
  · subst x
    exact Or.inr (Word.ext eq)
  · subst x
    exact Or.inl (Word.ext eq)

end AffineCompact

namespace AffineCompact

/-- Every integral family on the one-point deletions of a finite poset which
agrees after deleting a second point is the family of marginals of an integral
weight on the full linear extensions. The background partial order is unrestricted. -/
theorem integral_marginal_lift {A : Type u} [orig : PartialOrder A] [eqA : DecidableEq A] (S : Finset A)
    (m : ∀ i : {x // x ∈ S}, Word ((· < ·) : A → A → Prop) (S.erase i.val) → ℤ)
    (compatible : (wordDeletions ((· < ·) : A → A → Prop) S).Compatible m) :
    ∃ c : Word ((· < ·) : A → A → Prop) S → ℤ, ∀ (i : {x // x ∈ S}) w,
      marginal (fun t => t.drop i.val) c w = m i w := by
  classical
  let P : A → A → Prop := (· < ·)
  obtain ⟨r, hr, hle⟩ := extend_partialOrder ((· ≤ ·) : A → A → Prop)
  let lo : LinearOrder A := {
    le := r, lt := fun x y => r x y ∧ ¬ r y x, le_refl := hr.refl, le_trans := hr.trans, le_antisymm := hr.antisymm,
    le_total := hr.total, toDecidableLE := Classical.decRel r, toDecidableEq := eqA }
  have lext {a b : A} (h : P a b) : @LT.lt A lo.toLT a b :=
    @lt_of_le_of_ne A lo.toPartialOrder a b (hle a b h.le) h.ne
  obtain ⟨l,cover,hs⟩ := @linear_extension_shell A lo P (fun {_ _} => lext) S
  let D := wordDeletions P S
  have shell : D.Shelled l := hs
  apply D.lift_shell l shell m compatible
  intro i w _
  obtain ⟨v,hv⟩ := Word.extend_drop (P := P) lt_trans lt_irrefl i.property w
  exact ⟨v,cover v,Word.ext hv⟩

theorem lift_relation {A : Type u} [DecidableEq A] {P : A → A → Prop}
    (tr : ∀ {a b c}, P a b → P b c → P a c) (ir : ∀ a, ¬ P a a)
    (S : Finset A) (m : ∀ i : {x // x ∈ S}, Word P (S.erase i.val) → ℤ)
    (hc : (wordDeletions P S).Compatible m) :
    ∃ c : Word P S → ℤ, ∀ (i : {x // x ∈ S}) w, marginal (fun t => t.drop i.val) c w = m i w := by
  let order : PartialOrder A := {
    le := fun x y => x = y ∨ P x y
    lt := P
    le_refl := fun _ => Or.inl rfl
    le_trans := by rintro x y z (rfl | xy) (rfl | yz) <;> first | exact Or.inl rfl | exact Or.inr xy | exact Or.inr yz | exact Or.inr (tr xy yz)
    le_antisymm := by rintro x y (rfl | xy) (yx | yx) <;> first | rfl | exact yx.symm | exact (ir x (tr xy yx)).elim
    lt_iff_le_not_ge := by
      intro x y
      constructor
      · intro h
        exact ⟨Or.inr h, fun | .inl eq => ir _ (eq ▸ h) | .inr rev => ir _ (tr h rev)⟩
      · rintro ⟨rfl | h,hn⟩
        · exact (hn (Or.inl rfl)).elim
        · exact h }
  exact @integral_marginal_lift A order _ S m hc

end AffineCompact

namespace AffineCompact
variable {A : Type u} [LinearOrder A] {P : A → A → Prop} {S T U : Finset A}

/-- Isomorphism of two finite induced posets together with the independent
auxiliary order. Such a map is unique when it exists, by rigidity of finite chains. -/
structure Relabel (P : A → A → Prop) (S T : Finset A) where
  ord : S ≃o T
  rel : ∀ x y : S, P (ord x).val (ord y).val ↔ P x.val y.val

namespace Relabel

instance : Subsingleton (Relabel P S T) where
  allEq e f := by
    cases e with | mk e he =>
      cases f with | mk f hf =>
        obtain rfl : e = f := Subsingleton.elim _ _
        rfl

def refl (P : A → A → Prop) (S : Finset A) : Relabel P S S :=
  ⟨OrderIso.refl _, fun _ _ => Iff.rfl⟩

def symm (e : Relabel P S T) : Relabel P T S :=
  ⟨e.ord.symm, fun x y => by simpa using (e.rel (e.ord.symm x) (e.ord.symm y)).symm⟩

def trans (e : Relabel P S T) (d : Relabel P T U) : Relabel P S U :=
  ⟨e.ord.trans d.ord, fun x y => (d.rel (e.ord x) (e.ord y)).trans (e.rel x y)⟩

/-- Apply the relabelling to a supported letter; the outside value is immaterial. -/
def onLetters (e : Relabel P S T) (x : A) : A :=
  if h : x ∈ S then (e.ord ⟨x,h⟩).val else x

theorem on_mem (e : Relabel P S T) {x} (h : x ∈ S) : e.onLetters x = (e.ord ⟨x,h⟩).val :=
  dite_eq_left h

theorem inTarget (e : Relabel P S T) {x} (h : x ∈ S) : e.onLetters x ∈ T :=
  e.on_mem h ▸ (e.ord ⟨x,h⟩).property

theorem injOn (e : Relabel P S T) {x y} (hx : x ∈ S) (hy : y ∈ S)
    (eq : e.onLetters x = e.onLetters y) : x = y := by
  rw [e.on_mem hx, e.on_mem hy] at eq
  exact congrArg Subtype.val (e.ord.injective (Subtype.ext eq))

def move (e : Relabel P S T) (w : Word P S) : Word P T where
  letters := w.letters.map e.onLetters
  nodup := by
    apply List.pairwise_map.mpr
    exact w.nodup.imp_of_mem fun hx hy ne eq =>
      ne (e.injOn ((w.support _).mp hx) ((w.support _).mp hy) eq)
  support x := by
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      exact e.inTarget ((w.support _).mp ha)
    · intro hx
      let a := e.ord.symm ⟨x,hx⟩
      exact List.mem_map.mpr ⟨a.val,(w.support _).mpr a.property,
        (e.on_mem a.property).trans (congrArg Subtype.val (e.ord.apply_symm_apply _))⟩
  respects := by
    apply List.pairwise_map.mpr
    apply w.respects.imp_of_mem
    intro a b ha hb hn hp
    have aa := (w.support _).mp ha
    have bb := (w.support _).mp hb
    rw [e.on_mem aa, e.on_mem bb] at hp
    exact hn ((e.rel ⟨b,bb⟩ ⟨a,aa⟩).mp hp)

theorem move_trans (e : Relabel P S T) (d : Relabel P T U) (w : Word P S) :
    d.move (e.move w) = (e.trans d).move w := by
  apply Word.ext
  change (w.letters.map e.onLetters).map d.onLetters = w.letters.map (e.trans d).onLetters
  rw [List.map_map]
  apply List.map_inj_left.mpr
  intro x hx
  have h := (w.support _).mp hx
  exact (d.on_mem (e.inTarget h)).trans (by simp [on_mem, h, trans])

theorem move_refl (w : Word P S) : (refl P S).move w = w := by
  apply Word.ext
  change w.letters.map (refl P S).onLetters = w.letters
  conv_rhs => rw [← List.map_id w.letters]
  exact List.map_inj_left.mpr (fun a ha => (refl P S).on_mem ((w.support _).mp ha))

def wordEquiv (e : Relabel P S T) : Word P S ≃ Word P T where
  toFun := e.move
  invFun := e.symm.move
  left_inv := fun w => (e.move_trans e.symm w).trans (Subsingleton.elim (e.trans e.symm) (refl P S) ▸ move_refl w)
  right_inv := fun w => (e.symm.move_trans e w).trans (Subsingleton.elim (e.symm.trans e) (refl P T) ▸ move_refl w)

def eraseIso (e : Relabel P S T) (i : S) : (S.erase i.val : Finset A) ≃o T.erase (e.ord i).val := by
  let f := fun x : (S.erase i.val : Finset A) =>
    e.ord ⟨x.val,(Finset.mem_erase.mp x.property).2⟩
  let g := fun y : (T.erase (e.ord i).val : Finset A) =>
    e.ord.symm ⟨y.val,(Finset.mem_erase.mp y.property).2⟩
  refine {
    toFun x := ⟨(f x).val,Finset.mem_erase.mpr ⟨?_,(f x).property⟩⟩
    invFun y := ⟨(g y).val,Finset.mem_erase.mpr ⟨?_,(g y).property⟩⟩
    left_inv x := Subtype.ext (congrArg (fun z : S => z.val) (e.ord.symm_apply_apply ⟨x.val,(Finset.mem_erase.mp x.property).2⟩))
    right_inv y := Subtype.ext (congrArg (fun z : T => z.val) (e.ord.apply_symm_apply ⟨y.val,(Finset.mem_erase.mp y.property).2⟩))
    map_rel_iff' := e.ord.le_iff_le }
  · exact fun h => (Finset.mem_erase.mp x.property).1 (congrArg Subtype.val (e.ord.injective (Subtype.ext h)))
  · intro h
    apply (Finset.mem_erase.mp y.property).1
    exact congrArg Subtype.val ((e.ord.apply_symm_apply _).symm.trans (congrArg e.ord (Subtype.ext h)))

def erase (e : Relabel P S T) (i : S) : Relabel P (S.erase i.val) (T.erase (e.ord i).val) :=
  ⟨e.eraseIso i, fun x y => e.rel ⟨x.val,(Finset.mem_erase.mp x.property).2⟩ ⟨y.val,(Finset.mem_erase.mp y.property).2⟩⟩

theorem move_drop (e : Relabel P S T) (i : S) (w : Word P S) :
    (e.erase i).move (w.drop i.val) = (e.move w).drop (e.ord i).val := by
  apply Word.ext
  change (w.letters.filter (· != i.val)).map (e.erase i).onLetters =
    (w.letters.map e.onLetters).filter (· != (e.ord i).val)
  rw [List.filter_map]
  have hc : w.letters.filter ((· != (e.ord i).val) ∘ e.onLetters) =
      w.letters.filter (· != i.val) := by
    apply List.filter_congr
    intro x hx
    have h := (w.support _).mp hx
    simp only [Function.comp_apply, e.on_mem h]
    by_cases hi : x = i.val
    · subst x
      simp
    · have ne : (e.ord ⟨x,h⟩).val ≠ (e.ord i).val :=
        fun hh => hi (congrArg Subtype.val (e.ord.injective (Subtype.ext hh)))
      change ((e.ord ⟨x,h⟩).val != (e.ord i).val) = (x != i.val)
      exact (bne_iff_ne.mpr ne).trans (bne_iff_ne.mpr hi).symm
  rw [hc]
  apply List.map_inj_left.mpr
  intro x hx
  have h := List.mem_filter.mp hx
  have hs := (w.support x).mp h.1
  have he : x ∈ S.erase i.val := Finset.mem_erase.mpr ⟨by simpa using h.2,hs⟩
  rw [(e.erase i).on_mem he, e.on_mem hs]
  rfl

end Relabel
end AffineCompact

namespace AffineCompact

theorem marginal_comp {X Y Z : Type*} [Fintype X] [Fintype Y]
    (f : X → Y) (g : Y → Z) (v : X → ℤ) (z : Z) :
    marginal (g ∘ f) v z = marginal g (marginal f v) z := by
  classical
  unfold marginal
  calc
    _ = ∑ x, ∑ y, if f x = y then (if g y = z then v x else 0) else 0 := by simp
    _ = ∑ y, ∑ x, if f x = y then (if g y = z then v x else 0) else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : g y = z <;> simp [h]

theorem mass_marginal {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y) (v : X → ℤ) :
    ∑ y, marginal f v y = ∑ x, v x := by
  classical
  simp [marginal, Finset.sum_comm (s := (Finset.univ : Finset Y)) (t := (Finset.univ : Finset X))]

private theorem change_coords {X Y X' Y' : Type*} [Fintype X] [Fintype X']
    (a : X ≃ X') (b : Y ≃ Y') (f : X → Y) (g : X' → Y')
    (comm : ∀ x, b (f x) = g (a x)) (v : X' → ℤ) (y : Y) :
    marginal f (fun x => v (a x)) y = marginal g v (b y) := by
  classical
  unfold marginal
  rw [← a.sum_comp]
  apply Finset.sum_congr rfl
  intro x _
  rw [← comm, b.apply_eq_iff_eq]

variable {A : Type u} [LinearOrder A] (P : A → A → Prop)
private abbrev Weights := (S : Finset A) → Word P S → ℤ

private def copies : Setoid (Finset A) where
  r S T := Nonempty (Relabel P S T)
  iseqv := ⟨fun S => ⟨Relabel.refl _ S⟩, fun ⟨e⟩ => ⟨e.symm⟩,
    fun ⟨e⟩ ⟨d⟩ => ⟨e.trans d⟩⟩

private noncomputable def representative (S : Finset A) : Finset A :=
  (Quotient.mk (copies P) S).out

private noncomputable def label (S : Finset A) : Relabel P S (representative P S) :=
  Classical.choice (show Nonempty (Relabel P S (representative P S)) from
    (Quotient.mk_out (s := copies P) S).elim fun e => ⟨e.symm⟩)

private theorem copy_card (S : Finset A) : (representative P S).card = S.card := by
  simpa using (Fintype.card_congr (label P S).ord.toEquiv).symm

/-- Choose on one representative of each finite ordered-poset type and
transport along its unique isomorphism. -/
private noncomputable def transport (v : Weights P) : Weights P :=
  fun S w => v (representative P S) ((label P S).move w)

private theorem transport_natural (v : Weights P) {S T : Finset A} (e : Relabel P S T)
    (w : Word P S) : transport P v T (e.move w) = transport P v S w := by
  have eq := congrArg Quotient.out (Quotient.sound (s := copies P) (show Nonempty (Relabel P S T) from ⟨e⟩))
  have aux {C D : Finset A} (eq : C = D) (a : Relabel P S C) (b : Relabel P T D) :
      v D (b.move (e.move w)) = v C (a.move w) := by
    subst D
    rw [Relabel.move_trans, Subsingleton.elim (e.trans b) a]
  exact aux eq (label P S) (label P T)

private def Fits (v : Weights P) (S : Finset A) (a : Word P S → ℤ) : Prop :=
  ∀ i : S, ∀ w : Word P (S.erase i.val),
    marginal (fun x => x.drop i.val) a w = v (S.erase i.val) w

private noncomputable def fill (v : Weights P) (S : Finset A) : Word P S → ℤ := by
  classical
  exact if h : ∃ c, Fits P v S c then h.choose else fun _ => 0

private theorem fill_fits {v : Weights P} {S : Finset A} (h : ∃ c, Fits P v S c) :
    Fits P v S (fill P v S) := by
  classical
  simpa [fill,h] using h.choose_spec

private noncomputable def stage : ℕ → Weights P
  | 0 => fun _ _ => 1
  | n + 1 => transport P (fill P (stage n))

private theorem stage_natural (n : ℕ) {S T : Finset A} (e : Relabel P S T)
    (w : Word P S) : stage P n T (e.move w) = stage P n S w := by
  cases n with
  | zero => rfl
  | succ _ => exact transport_natural P _ e w

private theorem fits_of_smaller (tr : ∀ {a b c}, P a b → P b c → P a c)
    (ir : ∀ a, ¬P a a) (v old : Weights P) {n : ℕ}
    (ih : ∀ T : Finset A, T.card = n → Fits P old T (v T))
    (S : Finset A) (card : S.card = n+1) : ∃ c, Fits P v S c := by
  classical
  apply lift_relation (P := P) tr ir S
  intro i j r
  by_cases same : i = j
  · subst j
    rfl
  have ji : j.val ≠ i.val := fun e => same (Subtype.ext e.symm)
  let j' : (S.erase i.val : Finset A) := ⟨j.val,Finset.mem_erase.mpr ⟨ji,j.property⟩⟩
  let i' : (S.erase j.val : Finset A) := ⟨i.val,Finset.mem_erase.mpr ⟨Ne.symm ji,i.property⟩⟩
  have hi := ih (S.erase i.val) (by rw [Finset.card_erase_of_mem i.property,card]; rfl)
  have hj := ih (S.erase j.val) (by rw [Finset.card_erase_of_mem j.property,card]; rfl)
  let L := (S.erase i.val).erase j.val
  let R := (S.erase j.val).erase i.val
  change marginal (Word.letters ∘ (fun x : Word P (S.erase i.val) => x.drop j.val)) (v _) r =
    marginal (Word.letters ∘ (fun x : Word P (S.erase j.val) => x.drop i.val)) (v _) r
  have hL : marginal (fun x : Word P (S.erase i.val) => x.drop j.val) (v _) = old L :=
    funext (hi j')
  have hR : marginal (fun x : Word P (S.erase j.val) => x.drop i.val) (v _) = old R :=
    funext (hj i')
  rw [marginal_comp, marginal_comp, hL, hR]
  exact congrArg (fun F : Finset A => marginal Word.letters (old F) r) (show L = R from Finset.erase_right_comm)

private theorem stage_fits (tr : ∀ {a b c}, P a b → P b c → P a c) (ir : ∀ a, ¬P a a)
    (n : ℕ) : ∀ S : Finset A, S.card = n → Fits P (stage P (n-1)) S (stage P n S) := by
  induction n with
  | zero =>
    intro S hc i
    have empty := Finset.card_eq_zero.mp hc
    obtain ⟨a,ha⟩ := i
    exact (Finset.notMem_empty a (empty ▸ ha)).elim
  | succ n ih =>
    intro S card
    let T := representative P S
    let e := label P S
    have tc : T.card = n+1 := (copy_card P S).trans card
    have ht := fill_fits P (fits_of_smaller P tr ir (stage P n) (stage P (n-1)) ih T tc)
    intro i w
    have ident := change_coords e.wordEquiv (e.erase i).wordEquiv
      (fun z : Word P S => z.drop i.val) (fun z : Word P T => z.drop (e.ord i).val)
      (e.move_drop i) (fill P (stage P n) T) w
    exact ident.trans ((ht (e.ord i) ((e.erase i).move w)).trans (stage_natural P n (e.erase i) w))

/-- For any poset with an independent auxiliary linear order there are normalized
integer weights on the linear extensions of all of its finite induced subposets.
They respect every one-point deletion and every isomorphism of finite ordered
posets, whether or not that finite isomorphism extends to a global automorphism. -/
theorem natural_integral_weights (tr : ∀ {a b c}, P a b → P b c → P a c) (ir : ∀ a, ¬ P a a) :
    ∃ c : (S : Finset A) → Word P S → ℤ,
      (∀ S, ∑ w, c S w = 1) ∧
      (∀ (S : Finset A) (i : S) w, marginal (fun z => z.drop i.val) (c S) w = c (S.erase i.val) w) ∧
      ∀ {S T : Finset A} (e : Relabel P S T) w, c T (e.move w) = c S w := by
  classical
  let c := fun S => stage P S.card S
  have drop (S : Finset A) (i : S) (w : Word P (S.erase i.val)) :
      marginal (fun z => z.drop i.val) (c S) w = c (S.erase i.val) w := by
    simpa only [c,Finset.card_erase_of_mem i.property] using stage_fits P tr ir S.card S rfl i w
  refine ⟨c, ?_, drop, ?_⟩
  · intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      obtain empty | ne := S.eq_empty_or_nonempty
      · subst S
        let w : Word P ∅ := ⟨[],.nil,fun _ => by simp,.nil⟩
        have only : ∀ v : Word P ∅, v = w := by
          intro v
          apply Word.ext
          exact List.eq_nil_iff_forall_not_mem.mpr (fun x h => Finset.notMem_empty _ ((v.support _).mp h))
        rw [Finset.sum_eq_single w]
        · rfl
        · exact fun v _ hn => (hn (only v)).elim
        · simp
      · obtain ⟨a,ha⟩ := ne
        let i : S := ⟨a,ha⟩
        rw [← mass_marginal (fun v : Word P S => v.drop a) (c S)]
        simpa only [show marginal (fun z => z.drop a) (c S) = c (S.erase a) from funext (drop S i)] using
          ih (S.erase a) (Finset.erase_ssubset ha)
  · intro S T e w
    have eq : T.card = S.card := by simpa using (Fintype.card_congr e.ord.toEquiv).symm
    exact (congrArg (fun n => stage P n T (e.move w)) eq).trans (stage_natural P S.card e w)

end AffineCompact

namespace AffineCompact
variable {A : Type u} [DecidableEq A] {P : A → A → Prop} {S T U : Finset A}

namespace Word

/-- The induced order on any smaller support, obtained by retaining its letters. -/
def restrict (w : Word P S) (h : T ⊆ S) : Word P T where
  letters := w.letters.filter (fun x => decide (x ∈ T))
  nodup := w.nodup.filter _
  support x := ⟨fun hx => of_decide_eq_true (List.mem_filter.mp hx).2,
    fun hx => List.mem_filter.mpr ⟨(w.support x).mpr (h hx), decide_eq_true hx⟩⟩
  respects := w.respects.sublist (List.filter_sublist ..)

@[simp] theorem restrict_self (w : Word P S) : w.restrict (Finset.Subset.refl S) = w := by
  apply Word.ext
  exact List.filter_eq_self.mpr (fun x h => decide_eq_true ((w.support x).mp h))

theorem restrict_restrict (w : Word P S) (h : T ⊆ S) (g : U ⊆ T) :
    (w.restrict h).restrict g = w.restrict (g.trans h) := by
  apply Word.ext
  simp only [restrict, List.filter_filter]
  apply List.filter_congr
  intro x _
  by_cases hx : x ∈ U <;> simp [hx, fun h' : x ∈ U => g h']

theorem drop_restrict (w : Word P S) (a : A) : w.drop a = w.restrict (Finset.erase_subset a S) := by
  apply Word.ext
  apply List.filter_congr
  intro x hx
  have hs := (w.support x).mp hx
  by_cases ne : x = a <;> simp [ne,hs]

end Word

/-- The integer weights are natural under every finite ordered-poset
isomorphism and project to the prescribed vector under every induced restriction. -/
theorem coherent_integral_weights {A : Type u} [LinearOrder A] (P : A → A → Prop)
    (tr : ∀ {a b c}, P a b → P b c → P a c) (ir : ∀ a, ¬ P a a) :
    ∃ c : (S : Finset A) → Word P S → ℤ,
      (∀ S, ∑ w, c S w = 1) ∧
      (∀ {S T : Finset A} (h : T ⊆ S) w, marginal (fun z => z.restrict h) (c S) w = c T w) ∧
      ∀ {S T : Finset A} (e : Relabel P S T) w, c T (e.move w) = c S w := by
  classical
  obtain ⟨c, mass, drop, iso⟩ := natural_integral_weights P tr ir
  refine ⟨c, mass, ?_, iso⟩
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro T h w
    by_cases eq : S = T
    · subst T
      simp [Word.restrict_self, marginal]
    obtain ⟨a,ha,hT⟩ : ∃ a ∈ S, a ∉ T := by
      by_contra! hs
      exact eq (Finset.Subset.antisymm hs h)
    have tail : T ⊆ S.erase a := fun x hx => Finset.mem_erase.mpr ⟨fun e => hT (e ▸ hx),h hx⟩
    have compose : (fun z : Word P S => z.restrict h) =
        (fun z : Word P (S.erase a) => z.restrict tail) ∘ (fun z => z.drop a) := by
      funext z
      exact (Word.drop_restrict z a ▸ Word.restrict_restrict z (Finset.erase_subset a S) tail).symm
    rw [compose, marginal_comp, show marginal (fun z => z.drop a) (c S) = c (S.erase a) from
      funext (drop S ⟨a,ha⟩)]
    exact ih _ (Finset.erase_ssubset ha) tail w

end AffineCompact

namespace AffineCompact

variable {A : Type u} [DecidableEq A] {P : A → A → Prop}

theorem Word.restrict_surjective (tr : ∀ {a b c}, P a b → P b c → P a c)
    (ir : ∀ a, ¬ P a a) (S : Finset A) : ∀ {T} (h : T ⊆ S),
    Function.Surjective (fun z : Word P S => z.restrict h) := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    intro T h w
    by_cases eq : S = T
    · subst T
      exact ⟨w, w.restrict_self⟩
    obtain ⟨a,ha,hT⟩ : ∃ a ∈ S, a ∉ T := by
      by_contra! hs
      exact eq (Finset.Subset.antisymm hs h)
    have tail : T ⊆ S.erase a := fun x hx => Finset.mem_erase.mpr ⟨fun e => hT (e ▸ hx),h hx⟩
    obtain ⟨v,hv⟩ := ih _ (Finset.erase_ssubset ha) tail w
    obtain ⟨z,hz⟩ := Word.extend_drop (P := P) tr ir ha v
    refine ⟨z, ?_⟩
    have eqv : z.restrict (Finset.erase_subset a S) = v := (z.drop_restrict a).symm.trans (Word.ext hz)
    exact (z.restrict_restrict (Finset.erase_subset a S) tail).symm.trans
      ((congrArg (fun t => t.restrict tail) eqv).trans hv)

private theorem word_nonempty (tr : ∀ {a b c}, P a b → P b c → P a c) (ir : ∀ a, ¬ P a a)
    (S : Finset A) : Nonempty (Word P S) := by
  let w : Word P ∅ := ⟨[],.nil,fun _ => by simp,.nil⟩
  obtain ⟨v,_⟩ := Word.restrict_surjective (P := P) tr ir S (Finset.empty_subset S) w
  exact ⟨v⟩

instance (S : Finset A) : TopologicalSpace (Word P S) := ⊥

instance (S : Finset A) : DiscreteTopology (Word P S) := ⟨rfl⟩

/-- A linear extension, given by its compatible induced linear orders on every
finite subset. The topology is agreement on finite restrictions. -/
def Extension (P : A → A → Prop) := {x : (S : Finset A) → Word P S //
  ∀ (S T : Finset A) (h : T ⊆ S), (x S).restrict h = x T}

instance : TopologicalSpace (Extension P) := instTopologicalSpaceSubtype

private theorem closed_all {X : Type*} [TopologicalSpace X] {I : Sort*} {p : X → I → Prop}
    (h : ∀ i, IsClosed {x | p x i}) : IsClosed {x | ∀ i, p x i} := by
  simpa only [Set.ofPred_forall] using isClosed_iInter h

private theorem closed_restriction (S T : Finset A) (h : T ⊆ S) :
    IsClosed {x : (F : Finset A) → Word P F | (x S).restrict h = x T} :=
  isClosed_eq ((continuous_of_discreteTopology (f := fun z : Word P S => z.restrict h)).comp
    (continuous_apply S)) (continuous_apply T)

instance : CompactSpace (Extension P) := by
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  exact closed_all fun S => closed_all fun T =>
    closed_all fun h => closed_restriction (P := P) S T h

/-- Every finite extension occurs as the restriction of a global extension.
For finitely many coherence conditions, a word on the union of their supports
is enough. Compactness then imposes all conditions simultaneously. -/
theorem Extension.project_surjective (tr : ∀ {a b c}, P a b → P b c → P a c)
    (ir : ∀ a, ¬ P a a) (S : Finset A) : Function.Surjective (fun x : Extension P => x.val S) := by
  classical
  intro w
  let X := (F : Finset A) → Word P F
  let test (F : Finset A) : Set X := {x | x S = w ∧
    ∀ (I J : Finset A) (h : J ⊆ I), I ⊆ F → (x I).restrict h = x J}
  have closed (F : Finset A) : IsClosed (test F) := by
    apply IsClosed.inter (isClosed_eq (continuous_apply S) continuous_const)
    exact closed_all fun I => closed_all fun J => closed_all fun h =>
      closed_all fun _ => closed_restriction (P := P) I J h
  have finite (D : Finset (Finset A)) : (⋂ F ∈ D, test F).Nonempty := by
    let U := S ∪ D.biUnion id
    have hs : S ⊆ U := Finset.subset_union_left
    obtain ⟨v,hv⟩ := Word.restrict_surjective (P := P) tr ir U hs w
    let x (F : Finset A) := if h : F ⊆ U then v.restrict h else (word_nonempty (P := P) tr ir F).some
    refine ⟨x, Set.mem_iInter.mpr (fun F => Set.mem_iInter.mpr fun hF => ?_)⟩
    constructor
    · simpa [x,hs] using hv
    · intro I J h hi
      have big : F ⊆ U := (Finset.subset_biUnion_of_mem id hF).trans Finset.subset_union_right
      have hI := hi.trans big
      have hJ := h.trans hI
      simpa [x,hI,hJ] using v.restrict_restrict hI h
  obtain ⟨x,hx⟩ := CompactSpace.iInter_nonempty closed finite
  have allF := Set.mem_iInter.mp hx
  exact ⟨⟨x, fun I J h => (allF I).2 I J h (Finset.Subset.refl I)⟩, (allF S).1⟩

end AffineCompact

namespace AffineCompact
open TopologicalSpace
variable {A : Type u} [DecidableEq A] {P : A → A → Prop}

theorem Extension.continuous_project (S : Finset A) : Continuous (fun x : Extension P => x.val S) :=
  (continuous_apply S).comp continuous_subtype_val

/-- Compactness shows that every clopen event is determined by its restriction
to one finite subposet. Otherwise compactness gives two different outcomes
for two extensions agreeing on every finite set. -/
theorem Extension.clopen_finite (C : Clopens (Extension P)) :
    ∃ (S : Finset A) (E : Set (Word P S)), ∀ x : Extension P, x ∈ C ↔ x.val S ∈ E := by
  classical
  have good : ∃ S : Finset A, ∀ x y : Extension P, x ∈ C → y ∉ C → x.val S ≠ y.val S := by
    by_contra! bad
    let K (S : Finset A) : Set (Extension P × Extension P) :=
      {p | (p.1 ∈ C ∧ p.2 ∉ C) ∧ p.1.val S = p.2.val S}
    have closed (S : Finset A) : IsClosed (K S) :=
      ((C.isClosed.preimage continuous_fst).inter (C.isOpen.isClosed_compl.preimage continuous_snd)).inter
        (isClosed_eq ((continuous_project S).comp continuous_fst) ((continuous_project S).comp continuous_snd))
    have finite (D : Finset (Finset A)) : (⋂ S ∈ D, K S).Nonempty := by
      let T := D.biUnion id
      obtain ⟨x,y,hx,hy,eq⟩ := bad T
      refine ⟨(x,y), Set.mem_iInter.mpr (fun S => Set.mem_iInter.mpr fun hS => ?_)⟩
      have incl : S ⊆ T := Finset.subset_biUnion_of_mem id hS
      exact ⟨⟨hx,hy⟩, (x.property T S incl).symm.trans
        ((congrArg (fun v => v.restrict incl) eq).trans (y.property T S incl))⟩
    obtain ⟨⟨x,y⟩,hp⟩ := CompactSpace.iInter_nonempty closed finite
    have both := Set.mem_iInter.mp hp ∅
    have eq : x = y := Subtype.ext (funext (fun S => (Set.mem_iInter.mp hp S).2))
    exact both.1.2 (eq ▸ both.1.1)
  obtain ⟨S,hs⟩ := good
  refine ⟨S, {w | ∃ x : Extension P, x ∈ C ∧ x.val S = w}, fun x => ⟨fun hx => ⟨x,hx,rfl⟩, ?_⟩⟩
  rintro ⟨y,hy,he⟩
  exact Classical.byContradiction (fun hx => hs y x hy hx he)

noncomputable def finite_mass {X : Type*} [Fintype X] (v : X → ℤ) (E : Set X) : ℤ := by
  classical
  exact ∑ x, if x ∈ E then v x else 0

private theorem finite_mass_push {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y)
    (v : X → ℤ) (E : Set Y) : finite_mass (marginal f v) E = finite_mass v (f ⁻¹' E) := by
  classical
  unfold finite_mass marginal
  calc
    _ = ∑ y, ∑ x, if f x = y then (if y ∈ E then v x else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : y ∈ E <;> simp [h]
    _ = ∑ x, ∑ y, if f x = y then (if y ∈ E then v x else 0) else 0 := Finset.sum_comm
    _ = _ := by simp

/-- The value assigned to a clopen by any finite cylinder presentation is
independent of the presentation. -/
theorem clopen_charge_of_weights (tr : ∀ {a b c}, P a b → P b c → P a c) (ir : ∀ a, ¬ P a a)
    (c : (S : Finset A) → Word P S → ℤ)
    (mass : ∀ S, ∑ w, c S w = 1)
    (restriction : ∀ {S T : Finset A} (h : T ⊆ S) w,
      marginal (fun z => z.restrict h) (c S) w = c T w) :
    ∃ μ : Clopens (Extension P) → ℤ, μ ⊤ = 1 ∧ μ ⊥ = 0 ∧
      (∀ C D, Disjoint C D → μ (C ⊔ D) = μ C + μ D) ∧
      ∀ (C : Clopens (Extension P)) (S : Finset A) (E : Set (Word P S)),
        (∀ x : Extension P, x ∈ C ↔ x.val S ∈ E) → μ C = finite_mass (c S) E := by
  classical
  choose supp ev rep using Extension.clopen_finite (P := P)
  let μ (C : Clopens (Extension P)) := finite_mass (c (supp C)) (ev C)
  have refine_to {S U : Finset A} (h : S ⊆ U) (E : Set (Word P S)) :
      finite_mass (c S) E = finite_mass (c U) ((fun z => z.restrict h) ⁻¹' E) := by
    rw [← funext (restriction h),finite_mass_push]
  have spec (C : Clopens (Extension P)) (S : Finset A) (E : Set (Word P S))
      (hE : ∀ x : Extension P, x ∈ C ↔ x.val S ∈ E) : μ C = finite_mass (c S) E := by
    let U := supp C ∪ S
    have L : supp C ⊆ U := Finset.subset_union_left
    have R : S ⊆ U := Finset.subset_union_right
    change finite_mass (c (supp C)) (ev C) = _
    rw [refine_to L,refine_to R]
    congr 1
    ext w
    obtain ⟨x,rfl⟩ := Extension.project_surjective (P := P) tr ir U w
    simpa only [Set.mem_preimage,x.property] using (rep C x).symm.trans (hE x)
  refine ⟨μ, ?_, ?_, ?_, spec⟩
  · simpa [finite_mass] using (spec ⊤ ∅ Set.univ (fun _ => Iff.rfl)).trans (by simpa [finite_mass] using mass ∅)
  · simpa [finite_mass] using spec ⊥ ∅ ∅ (fun _ => Iff.rfl)
  · intro C D disj
    let U := supp C ∪ supp D
    let E : Set (Word P U) := (fun z => z.restrict (show supp C ⊆ U from Finset.subset_union_left)) ⁻¹' ev C
    let F : Set (Word P U) := (fun z => z.restrict (show supp D ⊆ U from Finset.subset_union_right)) ⁻¹' ev D
    have hE (x : Extension P) : x ∈ C ↔ x.val U ∈ E := by simpa only [E,Set.mem_preimage,x.property] using rep C x
    have hF (x : Extension P) : x ∈ D ↔ x.val U ∈ F := by simpa only [F,Set.mem_preimage,x.property] using rep D x
    have hU (x : Extension P) : x ∈ C ⊔ D ↔ x.val U ∈ E ∪ F := (hE x).or (hF x)
    rw [spec _ _ _ hU, spec _ _ _ hE, spec _ _ _ hF]
    unfold finite_mass
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w _
    obtain ⟨x,rfl⟩ := Extension.project_surjective (P := P) tr ir U w
    by_cases he : x.val U ∈ E
    · have hf : x.val U ∉ F := fun hh =>
        (Set.disjoint_left.mp (Clopens.coe_disjoint.mpr disj)) ((hE x).mpr he) ((hF x).mpr hh)
      simp [he,hf]
    · simp [he]
end AffineCompact

namespace AffineCompact
open TopologicalSpace
variable {A : Type u} [LinearOrder A] {P : A → A → Prop}

/-- An automorphism of the poset equipped with its independent auxiliary order. -/
structure Aut (P : A → A → Prop) where
  ord : A ≃o A
  rel : ∀ x y, P (ord x) (ord y) ↔ P x y

namespace Aut

def image (g : Aut P) (S : Finset A) : Finset A := S.map g.ord.toEquiv.toEmbedding

noncomputable def localIso (g : Aut P) (S : Finset A) : Relabel P S (g.image S) where
  ord := { toEquiv := Finset.equivMap g.ord.toEquiv.toEmbedding S, map_rel_iff' := g.ord.le_iff_le }
  rel x y := g.rel x.val y.val

theorem pull_letters (g : Aut P) (S : Finset A) (w : Word P (g.image S)) :
    ((g.localIso S).symm.move w).letters = w.letters.map g.ord.symm := by
  apply List.map_inj_left.mpr
  intro x hx
  let e := g.localIso S
  let y : g.image S := ⟨x,(w.support x).mp hx⟩
  have hy := congrArg Subtype.val (e.ord.apply_symm_apply y)
  have eq : g.ord (e.ord.symm y).val = x := hy
  exact (e.symm.on_mem y.property).trans (g.ord.injective (eq.trans (g.ord.apply_symm_apply x).symm))

/-- Pull back a global linear extension along an automorphism. -/
noncomputable def pull (g : Aut P) (x : Extension P) : Extension P := by
  let y (S : Finset A) := (g.localIso S).symm.move (x.val (g.image S))
  refine ⟨y, fun S T h => ?_⟩
  have gh : g.image T ⊆ g.image S := Finset.map_subset_map.mpr h
  apply Word.ext
  change (y S).letters.filter (fun a => decide (a ∈ T)) = (y T).letters
  rw [show (y S).letters = _ from g.pull_letters S _,show (y T).letters = _ from g.pull_letters T _,
    List.filter_map]
  have proj := congrArg Word.letters (x.property _ _ gh)
  change (x.val (g.image S)).letters.filter (fun a => decide (a ∈ g.image T)) = _ at proj
  rw [← proj]
  congr 1
  apply List.filter_congr
  intro a _
  simp [Function.comp_apply, image]

theorem continuous_pull (g : Aut P) : Continuous g.pull := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro S
  exact (continuous_of_discreteTopology (f := fun w => (g.localIso S).symm.move w)).comp
    (Extension.continuous_project (g.image S))

noncomputable def pullClopen (g : Aut P) (C : Clopens (Extension P)) : Clopens (Extension P) :=
  ⟨g.pull ⁻¹' (C : Set (Extension P)), C.isClopen.preimage g.continuous_pull⟩

end Aut

/-- The clopen subsets of the space of linear extensions carry a normalized,
finitely additive integer charge invariant under all automorphisms preserving
the background partial order and the auxiliary linear order. -/
theorem invariant_clopen_charge (P : A → A → Prop) (tr : ∀ {a b c}, P a b → P b c → P a c)
    (ir : ∀ a, ¬ P a a) :
    ∃ μ : Clopens (Extension P) → ℤ, μ ⊤ = 1 ∧ μ ⊥ = 0 ∧
      (∀ C D, Disjoint C D → μ (C ⊔ D) = μ C + μ D) ∧
      ∀ (g : Aut P) C, μ (g.pullClopen C) = μ C := by
  classical
  obtain ⟨c,mass,res,natural⟩ := coherent_integral_weights P tr ir
  obtain ⟨μ,top,bot,add,spec⟩ := clopen_charge_of_weights (P := P) tr ir c mass res
  refine ⟨μ,top,bot,add,?_⟩
  intro g C
  obtain ⟨S,E,hE⟩ := Extension.clopen_finite C
  let e := (g.localIso S).symm
  let F := e.move ⁻¹' E
  have rep (x : Extension P) : x ∈ g.pullClopen C ↔ x.val (g.image S) ∈ F := hE (g.pull x)
  rw [spec _ _ _ rep,spec _ _ _ hE]
  unfold finite_mass
  rw [← e.wordEquiv.sum_comp]
  apply Finset.sum_congr rfl
  intro w _
  change (if e.move w ∈ E then c _ w else 0) = (if e.move w ∈ E then c _ (e.move w) else 0)
  rw [natural e w]

end AffineCompact

namespace AffineCompact
open TopologicalSpace

/-- A normalized finitely additive integer charge on clopen subsets. -/
structure SignedCharge (X : Type u) [TopologicalSpace X] where
  value : Clopens X → ℤ
  top : value ⊤ = 1
  bot : value ⊥ = 0
  add : ∀ C D, Disjoint C D → value (C ⊔ D) = value C + value D

namespace SignedCharge
variable {X : Type u} [TopologicalSpace X] (μ : SignedCharge X)

def fiber {T : Type*} (f : LocallyConstant X T) (t : T) : Clopens X :=
  ⟨{x | f x = t},f.isLocallyConstant.isClopen_fiber _⟩

private theorem fiber_disjoint {T : Type*} (f : LocallyConstant X T) {a b : T} (ne : a ≠ b) :
    Disjoint (fiber f a) (fiber f b) :=
  Clopens.coe_disjoint.mp (Set.disjoint_left.mpr (fun _ ha hb => ne (ha.symm.trans hb)))

private theorem finite_add {T : Type*} (f : LocallyConstant X T) (s : Finset T) :
    μ.value (s.sup (fiber f)) = ∑ t ∈ s, μ.value (fiber f t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using μ.bot
  | insert a s ha ih =>
    rw [Finset.sup_insert,Finset.sum_insert ha,μ.add _ _ (Finset.disjoint_sup_right.mpr ?_),ih]
    exact fun b hb => fiber_disjoint f (fun eq => ha (eq ▸ hb))

theorem fiber_mass {T : Type*} [Fintype T] (f : LocallyConstant X T) :
    ∑ t, μ.value (fiber f t) = 1 := by
  classical
  rw [← μ.finite_add]
  have top : Finset.univ.sup (fiber f) = ⊤ := by
    apply SetLike.coe_injective
    ext x
    simp only [Clopens.coe_finset_sup,Set.mem_iUnion,Finset.mem_univ,exists_true_left,Clopens.coe_top,Set.mem_univ,iff_true]
    exact ⟨f x,rfl⟩
  rw [top,μ.top]

/-- Integrate a locally constant function into a finite abelian group against
the signed charge. Negative and positive coefficients use integer multiples. -/
noncomputable def integral {B : Type*} [AddCommGroup B] [Fintype B] (f : LocallyConstant X B) : B :=
  ∑ b, μ.value (fiber f b) • b

private theorem fiber_map {T B : Type*} [Fintype T] [DecidableEq B] (f : LocallyConstant X T) (k : T → B) (b : B) :
    μ.value (fiber (f.map k) b) = ∑ t, if k t = b then μ.value (fiber f t) else 0 := by
  classical
  let s := Finset.univ.filter (fun t => k t = b)
  have eq : fiber (f.map k) b = s.sup (fiber f) := by
    apply SetLike.coe_injective
    ext x
    simp only [Clopens.coe_finset_sup,Set.mem_iUnion, s, Finset.mem_filter,Finset.mem_univ,true_and]
    change k (f x) = b ↔ ∃ t, ∃ _ : k t = b, f x = t
    exact ⟨fun h => ⟨_,h,rfl⟩, fun ⟨_,h,ht⟩ => ht ▸ h⟩
  rw [eq,μ.finite_add,Finset.sum_filter]

theorem integral_map {T B : Type*} [Fintype T] [AddCommGroup B] [Fintype B]
    (f : LocallyConstant X T) (k : T → B) :
    μ.integral (f.map k) = ∑ t, μ.value (fiber f t) • k t := by
  classical
  unfold integral
  simp_rw [μ.fiber_map f k,Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_eq_single (k t)]
  · simp
  · intro b _ h
    simp [Ne.symm h]
  · simp

/-- Integer averaging with total mass one preserves an arbitrary affine coset
of a subgroup of a finite product of finite abelian groups. -/
theorem integral_mem_coset {B I : Type*} [AddCommGroup B] [Fintype B] [Fintype I]
    (v : I → LocallyConstant X B) (H : AddSubgroup (I → B)) (b₀ : I → B)
    (h : ∀ x, (fun i => v i x) - b₀ ∈ H) : (fun i => μ.integral (v i)) - b₀ ∈ H := by
  classical
  let joint := LocallyConstant.unflip v
  let m (t : I → B) := μ.value (fiber joint t)
  have mean : (fun i => μ.integral (v i)) = ∑ t, m t • t := by
    funext i
    have coord : joint.map (fun t => t i) = v i := LocallyConstant.ext (fun _ => rfl)
    simpa [Finset.sum_apply,m,coord] using μ.integral_map joint (fun t => t i)
  have all (t : I → B) : m t • (t-b₀) ∈ H := by
    by_cases ht : ∃ x, joint x = t
    · obtain ⟨x,rfl⟩ := ht
      exact H.zsmul_mem (h x) _
    · have empty : fiber joint t = ⊥ := by
        apply SetLike.coe_injective
        exact Set.eq_empty_iff_forall_notMem.mpr (fun x hx => ht ⟨x,hx⟩)
      simp [m,empty,μ.bot]
  have add := H.sum_mem (t := Finset.univ) (fun t _ => all t)
  simp only [zsmul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,show ∑ t, m t = 1 from μ.fiber_mass joint,one_smul] at add
  rwa [mean]

end SignedCharge
end AffineCompact

namespace AffineCompact
open TopologicalSpace
variable {X : Type u} [TopologicalSpace X]

/-- Preimage of a clopen by a continuous transformation. -/
def clopenPreimage (g : X → X) (hg : Continuous g) (C : Clopens X) : Clopens X :=
  ⟨g ⁻¹' (C : Set X),C.isClopen.preimage hg⟩

namespace SignedCharge

theorem integral_invariant (μ : SignedCharge X) {B : Type*} [AddCommGroup B] [Fintype B]
    (g : X → X) (hg : Continuous g) (hμ : ∀ C, μ.value (clopenPreimage g hg C) = μ.value C)
    (f f' : LocallyConstant X B) (h : ∀ x, f' x = f (g x)) : μ.integral f' = μ.integral f := by
  unfold integral
  apply Finset.sum_congr rfl
  intro b _
  have eq : fiber f' b = clopenPreimage g hg (fiber f b) := by
    apply SetLike.coe_injective
    ext x
    exact congrArg (· = b) (h x) |> Iff.of_eq
  rw [eq,hμ]

/-- Given a locally constant equivariant family of solutions over a normalized
invariant integer charge, averaging gives a single invariant solution of all
constraints. The set of constraints and the set of variables are arbitrary.
Each relation is any affine coset in a finite power of a finite abelian group. -/
theorem fixed_affine_solution (μ : SignedCharge X) {G V C B : Type*} [AddCommGroup B] [Fintype B]
    (onX : G → X → X) (continuous : ∀ g, Continuous (onX g))
    (invariant : ∀ g U, μ.value (clopenPreimage (onX g) (continuous g) U) = μ.value U)
    (onV : G → V → V) (arity : C → ℕ) (varAt : (c : C) → Fin (arity c) → V)
    (base : (c : C) → Fin (arity c) → B) (subgroup : (c : C) → AddSubgroup (Fin (arity c) → B))
    (family : V → LocallyConstant X B)
    (equivariant : ∀ g v x, family (onV g v) x = family v (onX g x))
    (solutions : ∀ c x, (fun i => family (varAt c i) x) - base c ∈ subgroup c) :
    ∃ t : V → B, (∀ g v, t (onV g v) = t v) ∧
      ∀ c, (fun i => t (varAt c i)) - base c ∈ subgroup c := by
  refine ⟨fun v => μ.integral (family v), ?_, ?_⟩
  · exact fun g v => μ.integral_invariant (onX g) (continuous g) (invariant g) _ _ (equivariant g v)
  · exact fun c => μ.integral_mem_coset (fun i => family (varAt c i)) (subgroup c) (base c) (solutions c)

end SignedCharge
end AffineCompact

namespace AffineCompact
variable {A : Type u} [LinearOrder A] {P : A → A → Prop}

namespace Aut

@[ext] theorem ext {g h : Aut P} (eq : ∀ a, g.ord a = h.ord a) : g = h := by
  cases g
  cases h
  congr
  exact OrderIso.ext (funext eq)

instance : Group (Aut P) where
  mul g h := ⟨h.ord.trans g.ord, fun a b => (g.rel _ _).trans (h.rel a b)⟩
  one := ⟨OrderIso.refl _,fun _ _ => Iff.rfl⟩
  inv g := ⟨g.ord.symm,fun a b => by simpa using (g.rel (g.ord.symm a) (g.ord.symm b)).symm⟩
  mul_assoc _ _ _ := ext (fun _ => rfl)
  one_mul _ := ext (fun _ => rfl)
  mul_one _ := ext (fun _ => rfl)
  inv_mul_cancel g := ext (fun a => g.ord.symm_apply_apply a)

@[simp] theorem mul_ord (g h : Aut P) (a : A) : (g*h).ord a = g.ord (h.ord a) := rfl
@[simp] theorem inv_ord (g : Aut P) (a : A) : (g⁻¹).ord a = g.ord.symm a := rfl
@[simp] theorem one_ord (a : A) : (1 : Aut P).ord a = a := rfl

theorem image_mul (g h : Aut P) (S : Finset A) : (g*h).image S = g.image (h.image S) := by
  ext y
  simp only [image,Finset.mem_map_equiv]
  rfl

theorem pull_at {g : Aut P} {x y : Extension P} {S : Finset A}
    (h : x.val (g.image S) = y.val (g.image S)) : (g.pull x).val S = (g.pull y).val S :=
  congrArg (g.localIso S).symm.move h

theorem pull_word (g : Aut P) (x : Extension P) (S : Finset A) :
    ((g.pull x).val S).letters = (x.val (g.image S)).letters.map g.ord.symm := g.pull_letters _ _

@[simp] theorem pull_one (x : Extension P) : (1 : Aut P).pull x = x := by
  apply Subtype.ext
  funext S
  apply Word.ext
  rw [pull_word]
  change (x.val ((1 : Aut P).image S)).letters.map id = (x.val S).letters
  rw [List.map_id]
  exact congrArg (fun T => (x.val T).letters) (show (1 : Aut P).image S = S by ext a; simp only [image,Finset.mem_map_equiv]; rfl)

theorem pull_mul (g h : Aut P) (x : Extension P) : (g*h).pull x = h.pull (g.pull x) := by
  apply Subtype.ext
  funext S
  apply Word.ext
  rw [pull_word,pull_word,pull_word,List.map_map]
  rw [show (x.val ((g*h).image S)).letters = (x.val (g.image (h.image S))).letters from
    congrArg (fun T => (x.val T).letters) (image_mul g h S)]
  rfl

end Aut

/-- Richness of the orbit and ultrahomogeneity of the expanded poset. The
latter extends every finite isomorphism preserving the distinguished extension. -/
structure HomogeneousExpansion (L : Extension P) : Prop where
  orbit (S : Finset A) (w : Word P S) : ∃ g : Aut P, (g.pull L).val S = w
  extend {S T : Finset A} (e : Relabel P S T) (h : e.move (L.val S) = L.val T) :
    ∃ k : Aut P, k.pull L = L ∧ ∀ a : S, k.ord a.val = (e.ord a).val

/-- Two orbit orders agreeing on a finite subposet differ, on its copy, by
an automorphism of the distinguished expansion. -/
theorem HomogeneousExpansion.align {L : Extension P} (M : HomogeneousExpansion L)
    (g h : Aut P) (S : Finset A) (agree : (g.pull L).val S = (h.pull L).val S) :
    ∃ k : Aut P, k.pull L = L ∧ ∀ a ∈ S, k.ord (g.ord a) = h.ord a := by
  let e := g.localIso S
  let d := h.localIso S
  let t := e.symm.trans d
  have ab : e.symm.move (L.val (g.image S)) = d.symm.move (L.val (h.image S)) := agree
  have compatible : t.move (L.val (g.image S)) = L.val (h.image S) := by
    rw [← Relabel.move_trans,ab]
    exact d.wordEquiv.right_inv _
  obtain ⟨k,fix,hk⟩ := M.extend t compatible
  refine ⟨k,fix,fun a ha => ?_⟩
  have eq := hk (e.ord ⟨a,ha⟩)
  change k.ord (g.ord a) = (d.ord (e.ord.symm (e.ord ⟨a,ha⟩))).val at eq
  rw [e.ord.symm_apply_apply] at eq
  exact eq

end AffineCompact

namespace AffineCompact
variable {A : Type u} [LinearOrder A] {P : A → A → Prop} {V : Type v} [MulAction (Aut P) V]

/-- Every variable is fixed by the pointwise stabilizer of some finite set. -/
def Smooth (P : A → A → Prop) (V : Type v) [MulAction (Aut P) V] : Prop :=
  ∀ v : V, ∃ S : Finset A, ∀ g : Aut P, (∀ a ∈ S, g.ord a = a) → g • v = v

theorem Extension.agree_on {S T : Finset A} (h : T ⊆ S) {x y : Extension P} (e : x.val S = y.val S) :
    x.val T = y.val T :=
  (x.property S T h).symm.trans ((congrArg (fun w => w.restrict h) e).trans (y.property S T h))

/-- An assignment fixed by the stabilizer of the distinguished order gives a
locally constant family of assignments on the entire extension space. Each
finite list of values is realized by one translate of the original assignment. -/
theorem HomogeneousExpansion.orbit_family {L : Extension P} (M : HomogeneousExpansion L)
    (smooth : Smooth P V) {B : Type*} (s : V → B)
    (fixed : ∀ k : Aut P, k.pull L = L → ∀ v, s (k • v) = s v) :
    ∃ F : V → LocallyConstant (Extension P) B,
      (∀ (g : Aut P) v x, F (g • v) x = F v (g.pull x)) ∧
      ∀ (D : Finset V) (x : Extension P), ∃ h : Aut P, ∀ v ∈ D, F v x = s (h • v) := by
  classical
  choose supp hs using smooth
  choose witness hw using M.orbit
  have uniform (v : V) (g h : Aut P) (agree : (g.pull L).val (supp v) = (h.pull L).val (supp v)) :
      s (g • v) = s (h • v) := by
    obtain ⟨k,hk,align⟩ := M.align g h (supp v) agree
    have eq : (h⁻¹*k*g) • v = v := hs v _ (fun a ha => by simp [align a ha])
    have mov : k • (g • v) = h • v := by
      calc
        _ = h • ((h⁻¹*k*g) • v) := by simp [mul_smul]
        _ = _ := congrArg _ eq
    exact (fixed k hk _).symm.trans (congrArg s mov)
  let F (v : V) : LocallyConstant (Extension P) B := {
    toFun x := s (witness (supp v) (x.val (supp v)) • v)
    isLocallyConstant := ((IsLocallyConstant.iff_continuous _).mpr (Extension.continuous_project (supp v))).comp
      (fun w => s (witness (supp v) w • v)) }
  have eval (v : V) (x : Extension P) (g : Aut P) (h : (g.pull L).val (supp v) = x.val (supp v)) :
      F v x = s (g • v) := uniform v _ g ((hw _ _).trans h.symm)
  refine ⟨F, ?_, ?_⟩
  · intro g v x
    let S := supp (g • v) ∪ g.image (supp v)
    obtain ⟨h,agree⟩ := M.orbit S (x.val S)
    have left := Extension.agree_on (P := P) (show supp (g • v) ⊆ S from Finset.subset_union_left) agree
    have right := Extension.agree_on (P := P) (show g.image (supp v) ⊆ S from Finset.subset_union_right) agree
    have hr : ((h*g).pull L).val (supp v) = (g.pull x).val (supp v) := by
      rw [Aut.pull_mul]
      exact Aut.pull_at right
    rw [eval _ _ _ left, eval _ _ _ hr, mul_smul]
  · intro D x
    let S := D.biUnion supp
    obtain ⟨h,agree⟩ := M.orbit S (x.val S)
    exact ⟨h,fun v hv => eval _ _ _ (Extension.agree_on (Finset.subset_biUnion_of_mem supp hv) agree)⟩

end AffineCompact

namespace AffineCompact

/-- Each constraint applies a fixed relation to a finite tuple of variables.
The sets of variables and constraints may both be infinite. -/
structure Instance (C V B : Type*) where
  arity : C → ℕ
  varAt : (c : C) → Fin (arity c) → V
  relation : (c : C) → Set (Fin (arity c) → B)

namespace Instance
variable {C V B : Type*} (I : Instance C V B)

def holds (s : V → B) (c : C) : Prop := (fun i => s (I.varAt c i)) ∈ I.relation c

def solves (s : V → B) : Prop := ∀ c, I.holds s c

def FinSat : Prop := ∀ F : Finset C, ∃ s : V → B, ∀ c ∈ F, I.holds s c

def Invariant (G : Type*) [SMul G V] : Prop := ∀ (g : G) s, I.solves s → I.solves (fun v => s (g • v))

theorem closed_holds [TopologicalSpace B] [DiscreteTopology B] (c : C) :
    IsClosed {s : V → B | I.holds s c} :=
  (isClosed_discrete (I.relation c)).preimage (continuous_pi (fun i => continuous_apply (I.varAt c i)))

theorem closed_solutions [TopologicalSpace B] [DiscreteTopology B] :
    IsClosed {s : V → B | I.solves s} := by
  change IsClosed {s : V → B | ∀ c, I.holds s c}
  simpa only [Set.ofPred_forall] using isClosed_iInter I.closed_holds

/-- Compactness of a finite discrete product gives a ground solution of every
finitely satisfiable finitary instance. -/
theorem ground_solution [Finite B] (h : I.FinSat) : ∃ s, I.solves s := by
  let : TopologicalSpace B := ⊥
  let : DiscreteTopology B := ⟨rfl⟩
  have finite (F : Finset C) : (⋂ c ∈ F, {s : V → B | I.holds s c}).Nonempty := by
    obtain ⟨s,hs⟩ := h F
    exact ⟨s,Set.mem_iInter.mpr (fun c => Set.mem_iInter.mpr (hs c))⟩
  obtain ⟨s,hs⟩ := CompactSpace.iInter_nonempty I.closed_holds finite
  exact ⟨s, Set.mem_iInter.mp hs⟩

end Instance
end AffineCompact

namespace AffineCompact
variable {A : Type u} [LinearOrder A] {P : A → A → Prop} {V : Type v} [MulAction (Aut P) V]

/-- The embedding Ramsey property of the homogeneous expanded structure.
Any finite coloring of embeddings of S admits a copy of T on which all
expanded embeddings of S have the same color. On a homogeneous structure
finite embeddings are restrictions of expansion-preserving automorphisms. -/
def RamseyExpansion (L : Extension P) : Prop :=
  ∀ (S T : Finset A) (n : ℕ) (color : (S → A) → Fin n),
    ∃ k : Aut P, k.pull L = L ∧
      ∀ (g h : Aut P), g.pull L = L → h.pull L = L →
        (∀ a : S, g.ord a ∈ T) → (∀ a : S, h.ord a ∈ T) →
        color (fun a => k.ord (g.ord a)) = color (fun a => k.ord (h.ord a))

private theorem finite_fixed {L : Extension P} (ramsey : RamseyExpansion L)
    (smooth : Smooth P V) {B : Type*} [Fintype B] (f : V → B)
    (D : Finset ({g : Aut P // g.pull L = L} × V)) :
    ∃ k : Aut P, ∀ d ∈ D, f (k • (d.1.val • d.2)) = f (k • d.2) := by
  classical
  choose supp hs using smooth
  let U := D.image Prod.snd
  let S := U.biUnion supp
  let T := S ∪ D.biUnion (fun d => d.1.val.image S)
  let restrict (g : Aut P) (a : S) : A := g.ord a.val
  let palette := Fintype.equivFin (U → B)
  let color (a : S → A) := if h : ∃ g, restrict g = a then palette (fun v : U => f (h.choose • v.val))
    else palette (fun v : U => f v.val)
  have col (g : Aut P) : color (restrict g) = palette (fun v : U => f (g • v.val)) := by
    have hg : ∃ k, restrict k = restrict g := ⟨g,rfl⟩
    simp only [color,dite_eq_left hg]
    apply congrArg palette
    funext v
    have sv : supp v.val ⊆ S := Finset.subset_biUnion_of_mem supp v.property
    have eq : (g⁻¹*hg.choose) • v.val = v.val := hs _ _ (fun a ha => by
      have fix : hg.choose.ord a = g.ord a := congrFun hg.choose_spec ⟨a,sv ha⟩
      simp [fix])
    have moved : hg.choose • v.val = g • v.val := by
      calc _ = g • ((g⁻¹*hg.choose) • v.val) := by simp [mul_smul]
           _ = _ := congrArg _ eq
    exact congrArg f moved
  obtain ⟨k,_,mono⟩ := ramsey S T _ color
  refine ⟨k,fun d hd => ?_⟩
  have hId (a : S) : (1 : Aut P).ord a ∈ T := Finset.mem_union_left _ a.property
  have hh (a : S) : d.1.val.ord a ∈ T := Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨d,hd,Finset.mem_map_of_mem _ a.property⟩)
  have result := mono d.1.val 1 d.1.property (Aut.pull_one L) hh hId
  change color (restrict (k*d.1.val)) = color (restrict k) at result
  rw [col,col] at result
  have val := congrFun (palette.injective result) (⟨d.2,Finset.mem_image_of_mem _ hd⟩ : U)
  simpa only [mul_smul] using val

/-- The Ramsey property supplies a solution invariant under every automorphism
preserving the distinguished order. Compactness combines all finite sets of
requested fixed-point equalities. -/
theorem RamseyExpansion.fixed_solution {L : Extension P} (ramsey : RamseyExpansion L)
    (smooth : Smooth P V) {C B : Type*} [Fintype B] (I : Instance C V B)
    (invariant : I.Invariant (Aut P)) (fsat : I.FinSat) :
    ∃ f : V → B, I.solves f ∧ ∀ k : Aut P, k.pull L = L → ∀ v, f (k • v) = f v := by
  classical
  let : TopologicalSpace B := ⊥
  let : DiscreteTopology B := ⟨rfl⟩
  let H := {g : Aut P // g.pull L = L}
  let E (d : H × V) : Set (V → B) := {s | s (d.1.val • d.2) = s d.2}
  have closed (d : H × V) : IsClosed (E d) := isClosed_eq (continuous_apply _) (continuous_apply _)
  obtain ⟨f,hf⟩ := I.ground_solution fsat
  have finite (D : Finset (H × V)) : ({s : V → B | I.solves s} ∩ ⋂ d ∈ D, E d).Nonempty := by
    obtain ⟨k,hk⟩ := finite_fixed ramsey smooth f D
    exact ⟨fun v => f (k • v),invariant k f hf, Set.mem_iInter.mpr (fun d => Set.mem_iInter.mpr (hk d))⟩
  obtain ⟨s,sol,eq⟩ := I.closed_solutions.isCompact.inter_iInter_nonempty E closed finite
  exact ⟨s,sol,fun k hk v => Set.mem_iInter.mp eq (⟨k,hk⟩,v)⟩

end AffineCompact

namespace AffineCompact
open TopologicalSpace
variable {A : Type u} [LinearOrder A] {P : A → A → Prop} {V : Type v} [MulAction (Aut P) V]
variable {C B : Type*} [AddCommGroup B] [Fintype B]

/-- Relations can be arbitrary affine cosets, with the arity allowed to vary
from one constraint to another. -/
def Instance.Affine (I : Instance C V B) : Prop :=
  ∀ c, ∃ (H : AddSubgroup (Fin (I.arity c) → B)) (b : Fin (I.arity c) → B),
    ∀ t, t ∈ I.relation c ↔ t-b ∈ H

/-- Over the homogeneous Ramsey expansion, an invariant normalized clopen
charge converts every finitely satisfiable affine instance on a smooth set
into an automorphism-invariant solution. -/
theorem affine_fixed_of_charge {L : Extension P} (expanded : HomogeneousExpansion L)
    (ramsey : RamseyExpansion L) (smooth : Smooth P V) (I : Instance C V B)
    (affine : I.Affine) (inv : I.Invariant (Aut P)) (fin : I.FinSat)
    (μ : SignedCharge (Extension P))
    (invariant : ∀ (g : Aut P) C, μ.value (g.pullClopen C) = μ.value C) :
    ∃ t : V → B, (∀ (g : Aut P) v, t (g • v) = t v) ∧ I.solves t := by
  classical
  obtain ⟨s,sol,fixed⟩ := ramsey.fixed_solution smooth I inv fin
  obtain ⟨F,equiv,finite⟩ := expanded.orbit_family smooth s fixed
  choose H base rel using affine
  have joint (c : C) (x : Extension P) : (fun i => F (I.varAt c i) x) - base c ∈ H c := by
    let D := Finset.univ.image (I.varAt c)
    obtain ⟨h,hh⟩ := finite D x
    have eq : (fun i => F (I.varAt c i) x) = (fun i => s (h • I.varAt c i)) :=
      funext (fun i => hh _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    rw [eq]
    exact (rel c _).mp (inv h s sol c)
  obtain ⟨t,ht,hsol⟩ := μ.fixed_affine_solution Aut.pull Aut.continuous_pull invariant
    (fun g v => g • v) I.arity I.varAt base H F equiv joint
  exact ⟨t,ht,fun c => (rel c _).mpr (hsol c)⟩

/-- The ground-universe fixed-solution property used in the paper holds
whenever the ordered poset has a homogeneous expansion by a linear extension
with its embedding Ramsey property. The normalized charge is constructed. -/
theorem affine_fixed_solution (tr : ∀ {a b c}, P a b → P b c → P a c) (ir : ∀ a, ¬P a a)
    {L : Extension P} (expanded : HomogeneousExpansion L) (ramsey : RamseyExpansion L)
    (smooth : Smooth P V) (I : Instance C V B) (affine : I.Affine)
    (inv : I.Invariant (Aut P)) (fin : I.FinSat) :
    ∃ t : V → B, (∀ (g : Aut P) v, t (g • v) = t v) ∧ I.solves t := by
  obtain ⟨m,h1,h0,ha,hg⟩ := invariant_clopen_charge P tr ir
  exact affine_fixed_of_charge expanded ramsey smooth I affine inv fin ⟨m,h1,h0,ha⟩ hg

end AffineCompact
