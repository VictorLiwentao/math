module

public import Mathlib.Data.List.Permutation
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Subadditive
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.ModelTheory.Semantics

@[expose] public section

section
open List

namespace AtomicGrowth

abbrev Word := List ℕ

/-- Rank within a finite word, using zero-based permutation values. -/
def rankIn (w : Word) (x : ℕ) : ℕ := (w.filter (fun y => decide (y<x))).length
def standard (w : Word) : Word := w.map (rankIn w)

def IsPerm (w : Word) : Prop := w.Perm (List.range w.length)
def Contains (u v : Word) : Prop := ∃ z, z.Sublist v ∧ standard z = u

theorem rank_lt {w : Word} {x y : ℕ} (hx : x ∈ w) (hxy : x<y) : rankIn w x < rankIn w y := by
  have h := (List.length_filter_lt_length_iff_exists (l:=w.filter (fun z => decide (z<y))) (p:=fun z => decide (z<x))).mpr
    ⟨x,by simp [hx,hxy],by simp⟩
  rw [List.filter_filter] at h
  have he : w.filter (fun z => decide (z<x) && decide (z<y)) = w.filter (fun z => decide (z<x)) := by
    apply List.filter_congr
    intro z _
    by_cases hh : z<x
    · simp [hh,hh.trans hxy]
    · simp [hh]
  rwa [he] at h

theorem rank_on {w : Word} {x y : ℕ} (hx : x ∈ w) (hy : y ∈ w) :
    rankIn w x < rankIn w y ↔ x<y := by
  constructor
  · intro h
    rcases lt_trichotomy x y with hh|rfl|hh
    · exact hh
    · exact False.elim (h.false)
    · exact False.elim ((rank_lt hy hh).not_gt h)
  · exact rank_lt hx

@[simp] theorem length_standard (w : Word) : (standard w).length = w.length := by simp [standard]

theorem perm_of_bounded {w : Word} (hd : w.Nodup) (hb : ∀ x ∈ w, x<w.length) : IsPerm w := by
  have hs : w.toFinset ⊆ Finset.range w.length := fun x hx => Finset.mem_range.mpr (hb x (List.mem_toFinset.mp hx))
  have he : w.toFinset = Finset.range w.length := Finset.eq_of_subset_of_card_le hs (by simp [List.toFinset_card_of_nodup hd])
  apply (List.perm_ext_iff_of_nodup hd List.nodup_range).mpr
  intro x
  simpa using (Finset.ext_iff.mp he x)

theorem standard_perm {w : Word} (hd : w.Nodup) : IsPerm (standard w) := by
  apply perm_of_bounded
  · apply hd.map_on
    intro x hx y hy e
    rcases lt_trichotomy x y with hl|hl|hl
    · exact False.elim ((rank_lt hx hl).ne e)
    · exact hl
    · exact False.elim ((rank_lt hy hl).ne e.symm)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    rw [length_standard]
    apply List.length_filter_lt_length_iff_exists.mpr
    exact ⟨x,hx,by simp⟩

theorem standard_of_perm {w : Word} (hp : IsPerm w) : standard w = w := by
  change w.map _ = w
  conv_rhs => rw [←List.map_id w]
  apply List.map_congr_left
  intro x hx
  have hx' : x < w.length := List.mem_range.mp (hp.mem_iff.mp hx)
  have eqr : ((List.range w.length).filter (fun z => decide (z<x))) = List.range x := by
    have ha : (List.range x).filter (fun z => decide (z<x)) = List.range x :=
      List.filter_eq_self.mpr fun z hz => decide_eq_true (List.mem_range.mp hz)
    have hb : ((List.range (w.length-x)).map (x+·)).filter (fun z => decide (z<x)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro z hz
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hz
      simp
    conv_lhs => rw [←Nat.add_sub_of_le hx'.le,List.range_add,List.filter_append,ha,hb,List.append_nil]
  exact (hp.filter (fun z => decide (z<x))).length_eq.trans (eqr ▸ List.length_range)

theorem standard_map {w : Word} (f : ℕ → ℕ)
    (hf : ∀ x ∈ w, ∀ y ∈ w, f x < f y ↔ x<y) : standard (w.map f) = standard w := by
  unfold standard
  rw [List.map_map]
  apply List.map_congr_left
  intro x hx
  simp only [Function.comp_apply,rankIn,List.filter_map,List.length_map]
  congr 1
  apply List.filter_congr
  intro y hy
  simp [hf y hy x hx]

theorem standard_shift (w : Word) (a : ℕ) : standard (w.map (a+·)) = standard w :=
  standard_map _ (by simp)

theorem Contains.trans {u v w : Word} (h : Contains u v) (k : Contains v w) : Contains u w := by
  obtain ⟨a,ha,rfl⟩ := k
  obtain ⟨b,hb,rfl⟩ := h
  obtain ⟨c,hc,rfl⟩ := List.sublist_map_iff.mp hb
  exact ⟨c,hc.trans ha,(standard_map _ (fun x hx y hy => rank_on (hc.subset hx) (hc.subset hy))).symm⟩

theorem Contains.refl {w : Word} (hw : IsPerm w) : Contains w w :=
  ⟨w,List.Sublist.refl _,standard_of_perm hw⟩

def direct (u v : Word) : Word := u ++ v.map (u.length+·)

theorem direct_perm {u v : Word} (hu : IsPerm u) (hv : IsPerm v) : IsPerm (direct u v) := by
  change (u ++ v.map (u.length+·)).Perm (List.range (direct u v).length)
  rw [show (direct u v).length = u.length+v.length by simp [direct],List.range_add]
  simpa [Nat.add_comm] using hu.append (hv.map (u.length+·))

/-- The pattern of separated blocks is the direct sum of their individual patterns. -/
theorem standard_append (u v : Word) (h : ∀ x ∈ u, ∀ y ∈ v, x<y) :
    standard (u++v) = direct (standard u) (standard v) := by
  simp only [standard,direct,List.map_append,List.map_map,List.length_map]
  congr 1
  · apply List.map_congr_left
    intro x hx
    simp only [rankIn,List.filter_append,List.length_append]
    have he : v.filter (fun y => decide (y<x)) = [] := List.filter_eq_nil_iff.mpr fun y hy => by simp [(h x hx y hy).not_gt]
    simp [he]
  · apply List.map_congr_left
    intro y hy
    simp only [rankIn,List.filter_append,List.length_append,Function.comp_apply]
    rw [List.filter_eq_self.mpr (fun x hx => by simp [h x hx y hy])]

end AtomicGrowth
end

section
open List

namespace AtomicGrowth

abbrev Class := Set Word

noncomputable def level (A : Class) (n : ℕ) : Finset Word := by
  classical
  exact (List.range n).permutations.toFinset.filter (· ∈ A)

theorem mem_level {A : Class} {n : ℕ} {w : Word} :
    w ∈ level A n ↔ IsPerm w ∧ w.length = n ∧ w ∈ A := by
  classical
  rw [level,Finset.mem_filter,List.mem_toFinset,List.mem_permutations]
  constructor
  · rintro ⟨hp,hA⟩
    have hn : w.length=n := by simpa using hp.length_eq
    exact ⟨by simpa [IsPerm,hn] using hp,hn,hA⟩
  · rintro ⟨hp,hn,hA⟩
    exact ⟨by simpa [IsPerm,hn] using hp,hA⟩

def Hereditary (A : Class) : Prop := ∀ v ∈ A, ∀ u, Contains u v → u ∈ A

def Atomic (A : Class) : Prop := ∀ u ∈ A, ∀ v ∈ A, ∃ t ∈ A, Contains u t ∧ Contains v t

def blocks : List Word → Word
  | [] => []
  | w::ws => direct w (blocks ws)

@[simp] theorem direct_length (u v : Word) : (direct u v).length = u.length+v.length := by simp [direct]

@[simp] theorem direct_nil (w : Word) : direct w [] = w := by simp [direct]
@[simp] theorem nil_direct (w : Word) : direct [] w = w := by simp [direct]

theorem direct_assoc (u v w : Word) : direct (direct u v) w = direct u (direct v w) := by
  simp [direct,List.map_map,Function.comp_def,Nat.add_assoc]

theorem blocks_append (xs ys : List Word) : blocks (xs++ys) = direct (blocks xs) (blocks ys) := by
  induction xs with
  | nil => simp [blocks]
  | cons x xs ih => simp [blocks,ih,direct_assoc]

theorem blocks_perm (xs : List Word) (h : ∀ x ∈ xs, IsPerm x) : IsPerm (blocks xs) := by
  induction xs with
  | nil => exact List.Perm.refl []
  | cons x xs ih => exact direct_perm (h x (by simp)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem block_contains {xs : List Word} {x : Word} (h : x ∈ xs) (hp : IsPerm x) : Contains x (blocks xs) := by
  induction xs with
  | nil => simp at h
  | cons a as ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨x,List.sublist_append_left ..,standard_of_perm hp⟩
    · obtain ⟨y,hy,he⟩ := ih h
      exact ⟨y.map (a.length+·),(hy.map _).trans (List.sublist_append_right ..),(standard_shift _ _).trans he⟩

theorem prefix_contains {xs ys : List Word} {x : Word} (h : Contains x (blocks xs)) : Contains x (blocks (xs++ys)) := by
  obtain ⟨y,hy,he⟩ := h
  rw [blocks_append]
  exact ⟨y,hy.trans (List.sublist_append_left ..),he⟩

/-- An explicit finite set containing all direct sums of nonempty Q-blocks
at each size. A repeated representation costs only one element. -/
noncomputable def products (Q : ℕ → Finset Word) : (n : ℕ) → Finset Word
  | 0 => {[]}
  | n+1 => Finset.univ.biUnion (fun k : Fin (n+1) => ((Q (k.val+1)) ×ˢ products Q (n-k.val)).image (fun t => direct t.1 t.2))
termination_by n => n

theorem products_prepend {Q : ℕ → Finset Word} {r k : ℕ} (hr : 0<r) {u v : Word} (hu : u ∈ Q r) (hv : v ∈ products Q k) :
    direct u v ∈ products Q (r+k) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [show r+1+k=(r+k)+1 by omega,products]
  let i : Fin (r+k+1) := ⟨r,by omega⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨(u,v),Finset.mem_product.mpr ⟨hu,?_⟩,rfl⟩⟩
  simpa [i] using hv

theorem products_suffix {Q : ℕ → Finset Word} {m : ℕ} (bs : List Word)
    (hp : ∀ b ∈ bs, IsPerm b)
    (hq : ∀ b ∈ bs, ∀ z, z.Sublist b → z.length ≤ m → z ≠ [] → standard z ∈ Q z.length)
    (z : Word) (hz : z.Sublist (blocks bs)) (hlen : z.length≤m) : standard z ∈ products Q z.length := by
  induction bs generalizing z with
  | nil =>
    have : z=[] := by simpa [blocks] using hz
    simp [this,standard,products]
  | cons b bs ih =>
    obtain ⟨u,v,rfl,hu,hv⟩ := List.sublist_append_iff.mp hz
    obtain ⟨v,hv',rfl⟩ := (List.sublist_map_iff (f:=(b.length+·)) (l₂:=blocks bs)).mp hv
    have hm : u.length+v.length≤m := by simpa using hlen
    have sep : ∀ x ∈ u, ∀ y ∈ v.map (b.length+·), x<y := by
      intro x hx y hy
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hy
      have hlt := List.mem_range.mp ((hp b (by simp)).mem_iff.mp (hu.subset hx))
      omega
    rw [standard_append _ _ sep,standard_shift,List.length_append,List.length_map]
    have hvs := ih (fun t ht => hp t (by simp [ht])) (fun t ht => hq t (by simp [ht])) v hv' (by omega)
    by_cases he : u = []
    · simpa [he,standard] using hvs
    · have h₁ : 0<u.length := List.length_pos_iff.mpr he
      exact products_prepend h₁ (hq b (by simp) u hu (by omega) he) hvs

end AtomicGrowth
end

section
open Filter
open scoped Topology

namespace AtomicGrowth

noncomputable def growth (C : Class) (n : ℕ) : ℝ :=
  ((level C n).card : ℝ)^((n:ℝ)⁻¹)

/-- The grid-class facts from the cited work are explicit hypotheses. -/
structure GridFacts (w : ℕ) (D : ℕ → Class) (Q : Class) : Prop where
  hereditary : ∀ h ≥ 4, Hereditary (D h)
  peak : ∀ h ≥ 4, Tendsto (growth (D h)) atTop (𝓝 (9*(w:ℝ)))
  recurrent : ∀ v, v ∈ Q ↔ ∃ᶠ h in atTop, v ∈ D h
  count : ∀ n, 0<n → (level Q n).card ≤ 512*8^n*n^2*(n+2).choose 2*(w+513)^(n-1)

theorem grid_small {w D Q} (g : GridFacts w D Q) (m : ℕ) :
    ∃ h ≥ 4, ∀ b ∈ D h, IsPerm b → ∀ z, z.Sublist b → z.length ≤ m → standard z ∈ level Q z.length := by
  classical
  let candidates := (Finset.range (m+1)).biUnion (level Set.univ)
  have ev (u : Word) : ∀ᶠ h in atTop, u ∈ D h → u ∈ Q := by
    by_cases hu : u ∈ Q
    · exact Eventually.of_forall fun _ _ => hu
    · have hn := mt (g.recurrent u).mpr hu
      filter_upwards [not_frequently.mp hn] with h hh hmem
      exact (hh hmem).elim
  have he : ∀ᶠ h in atTop, ∀ u ∈ candidates, u ∈ D h → u ∈ Q :=
    (eventually_all_finset candidates).mpr fun u _ => ev u
  obtain ⟨h,hh,huni⟩ := ((eventually_ge_atTop 4).and he).exists
  refine ⟨h,hh,?_⟩
  intro b hb hp z hz hm
  have hzp : IsPerm (standard z) := standard_perm (hz.nodup (hp.nodup_iff.mpr List.nodup_range))
  have hin : standard z ∈ candidates := Finset.mem_biUnion.mpr ⟨z.length,Finset.mem_range.mpr (by omega),
    mem_level.mpr ⟨hzp,length_standard _,Set.mem_univ _⟩⟩
  exact mem_level.mpr ⟨hzp,length_standard _,huni _ hin (g.hereditary h hh b hb _ ⟨z,hz,rfl⟩)⟩


end AtomicGrowth
end

section
open Filter
open scoped Topology

namespace AtomicGrowth

theorem full_level {C : Class} (hc : ∀ w, IsPerm w → w ∈ C) (n : ℕ) :
    (level C n).card = n.factorial := by
  classical
  unfold level
  rw [Finset.filter_eq_self.mpr (fun x hx => hc _ (by
    have h := List.mem_permutations.mp (List.mem_toFinset.mp hx)
    have he : x.length=n := by simpa using h.length_eq
    simpa [IsPerm,he] using h)),List.toFinset_card_of_nodup (List.nodup_permutations _ List.nodup_range),
    List.length_permutations,List.length_range]


end AtomicGrowth
end

section
namespace AtomicGrowth
open Filter
open scoped Topology

/-- The recurrent class is determined by the grid classes themselves. -/
def recurrentClass (D : ℕ → Class) : Class := {u | ∃ᶠ h in atTop,u∈D h}

theorem recurrentClass_hereditary {D : ℕ → Class} (her : ∀ h≥4,Hereditary (D h)) :
    Hereditary (recurrentClass D) := by
  intro v hv u h
  exact (hv.and_eventually (eventually_ge_atTop 4)).mono (fun i hi => her i hi.2 _ hi.1 _ h)


end AtomicGrowth
end

section
namespace AtomicGrowth
open Filter
open scoped Topology

/-- A generalized gridding matrix has a hereditary permutation class in
each cell. A forced empty cell is represented by the singleton empty word. -/
structure GridMatrix where
  rows : ℕ
  cols : ℕ
  cell : Fin rows → Fin cols → Class
  hereditary : ∀ r c,Hereditary (cell r c)

/-- Points are listed in positional order. Their values determine the
second order, independently of the row and column chosen by the gridding. -/
structure GridPoint (M : GridMatrix) where
  val : ℕ
  row : Fin M.rows
  col : Fin M.cols

namespace GridMatrix
variable (M : GridMatrix)

def cellWord (p : List (GridPoint M)) (r : Fin M.rows) (c : Fin M.cols) : Word :=
  (p.filter (fun x => decide (x.row=r ∧ x.col=c))).map GridPoint.val

def Valid (p : List (GridPoint M)) : Prop :=
  (p.map GridPoint.val).Nodup ∧ p.Pairwise (fun a b => a.col≤b.col) ∧
    (∀ a∈p,∀ b∈p,a.val<b.val → a.row≤b.row) ∧
    ∀ r c, standard (M.cellWord p r c) ∈ M.cell r c

/-- An ordinary permutation belongs when its diagram admits vertical and
horizontal cuts such that every cell induces a member of its declared class. -/
def permutations : Class := {w | ∃ p,M.Valid p ∧ standard (p.map GridPoint.val)=w}

private theorem std_sub {v u : Word} (h : u.Sublist v) : Contains (standard u) (standard v) := by
  refine ⟨u.map (rankIn v),h.map _,standard_map _ ?_⟩
  exact fun _ hx _ hy => rank_on (h.subset hx) (h.subset hy)

theorem valid_sublist {p q : List (GridPoint M)} (hq : q.Sublist p) (hp : M.Valid p) : M.Valid q := by
  refine ⟨(hq.map _).nodup hp.1,hp.2.1.sublist hq,
    fun a ha b hb => hp.2.2.1 a (hq.subset ha) b (hq.subset hb),fun r c => ?_⟩
  exact M.hereditary r c _ (hp.2.2.2 r c) _ (std_sub ((hq.filter _).map _))

theorem permutations_hereditary : Hereditary M.permutations := by
  rintro v ⟨p,hp,rfl⟩ u ⟨z,hz,rfl⟩
  obtain ⟨w,hw,rfl⟩ := List.sublist_map_iff.mp hz
  obtain ⟨q,hq,rfl⟩ := List.sublist_map_iff.mp hw
  refine ⟨q,M.valid_sublist hq hp,(standard_map _ ?_).symm⟩
  exact fun _ hx _ hy => rank_on ((hq.map _).subset hx) ((hq.map _).subset hy)

end GridMatrix


end AtomicGrowth
end

section
open AtomicGrowth Finset

namespace PermutationLimit

noncomputable def weight (L : ℝ) (n : ℕ) : ℝ := L^n/(n:ℝ)^2

theorem weight_pos {L : ℝ} (hL : 0<L) {n : ℕ} (hn : 0<n) : 0<weight L n := by
  unfold weight; positivity

theorem reciprocal_sum (n : ℕ) : (∑ i : Fin (n+1), 1/((i.val:ℝ)+1)^2) ≤ 2-1/((n:ℝ)+1) := by
  induction n with
  | zero => norm_num [Fin.sum_univ_one]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,Nat.cast_succ]
    have ha : 0<(k:ℝ)+1 := by positivity
    have hb : 0<(k:ℝ)+1+1 := by positivity
    have adv : 1/((k:ℝ)+1+1)^2 ≤ 1/((k:ℝ)+1)-1/((k:ℝ)+1+1) := by
      field_simp
      nlinarith
    linarith

theorem sum_square (n : ℕ) : (∑ i : Fin n, 1/((i.val:ℝ)+1)^2) ≤ 2 := by
  cases n with
  | zero => norm_num
  | succ k => exact (reciprocal_sum k).trans (sub_le_self _ (by positivity))

theorem weight_convolution {L : ℝ} (hL : 0<L) (n : ℕ) :
    (∑ i : Fin n, weight L (i.val+1)*weight L (n-i.val)) ≤ 16*weight L (n+1) := by
  let u (i : Fin n) := 1/((i.val:ℝ)+1)^2
  have wt := (weight_pos hL (Nat.zero_lt_succ n)).le
  have single (i : Fin n) : weight L (i.val+1)*weight L (n-i.val) ≤
      (2*weight L (n+1))*(u i + u (Fin.rev i)) := by
    let a := i.val+1
    let b := n-i.val
    have ha : 0<(a:ℝ) := by dsimp [a]; positivity
    have bpos : 0<b := Nat.sub_pos_of_lt i.isLt
    have hb : 0<(b:ℝ) := by exact_mod_cast bpos
    have ab : a+b=n+1 := by dsimp [a,b]; have := i.isLt; omega
    have rev : (Fin.rev i).val+1 = b := by
      simp only [Fin.val_rev]; dsimp [b]; have := i.isLt; omega
    have ur : u (Fin.rev i) = 1/(b:ℝ)^2 := by change 1/(((Fin.rev i).val:ℝ)+1)^2 = _; rw [←Nat.cast_succ]; exact congrArg (fun z : ℕ => 1/(z:ℝ)^2) rev
    have ui : u i = 1/(a:ℝ)^2 := by simp [u,a]
    rw [ur,ui,←ab]
    change (L^a/(a:ℝ)^2)*(L^b/(b:ℝ)^2) ≤
      (2*(L^(a+b)/((a+b:ℕ):ℝ)^2))*(1/(a:ℝ)^2+1/(b:ℝ)^2)
    rw [pow_add L a b,Nat.cast_add a b]
    have hab : 0<(a:ℝ)+b := by positivity
    have e1 : 1/(a:ℝ)^2*(1/(b:ℝ)^2) ≤ (2/((a:ℝ)+b)^2)*(1/(a:ℝ)^2+1/(b:ℝ)^2) := by
      field_simp
      nlinarith [sq_nonneg ((a:ℝ)-b)]
    have := mul_le_mul_of_nonneg_left e1 (pow_nonneg hL.le a)
    exact (show (L^a/(a:ℝ)^2)*(L^b/(b:ℝ)^2) = L^b*(L^a*(1/(a:ℝ)^2*(1/(b:ℝ)^2))) by ring).trans_le
      ((mul_le_mul_of_nonneg_left this (pow_nonneg hL.le b)).trans_eq (by ring))
  calc _ ≤ ∑ i : Fin n, (2*weight L (n+1))*(u i+u (Fin.rev i)) := sum_le_sum fun i _ => single i
       _ = (2*weight L (n+1))*((∑ i : Fin n,u i)+(∑ i : Fin n,u i)) := by
          rw [←mul_sum,Finset.sum_add_distrib]
          have he : (∑ i : Fin n, u i.rev) = ∑ i : Fin n, u i := Equiv.sum_comp Fin.revPerm u
          rw [he]
       _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left (sum_square n) wt,wt]

end PermutationLimit
end

section
open Filter Finset
open scoped Topology

namespace PermutationLimit

/-- The polynomial part of the cited grid bound can be absorbed uniformly
in a sufficiently large integer width, with two powers of n to spare. -/
theorem choose_weight_scale :
    ∃ w : ℕ, 4105 ≤ w ∧
      ∀ q : ℕ → ℕ, (∀ n, 0<n → q n ≤ 512*8^n*n^2*(n+2).choose 2*(w+513)^(n-1)) →
        ∀ n, 0<n → (q n:ℝ) ≤ weight (17*(w:ℝ)/2) n /16384 := by
  let t : ℝ := 97/100
  obtain ⟨M,hM⟩ := (tendsto_pow_const_mul_const_pow_of_lt_one 6 (by norm_num [t] : 0≤t)
    (by norm_num [t] : t<1)).bddAbove_range
  obtain ⟨w,hw⟩ := exists_nat_gt (max 30000 (4608*16384*M))
  have wbig : (30000:ℝ)<w := (le_max_left ..).trans_lt hw
  have coeff : 4608*16384*M < (w:ℝ) := (le_max_right ..).trans_lt hw
  refine ⟨w,by exact_mod_cast (show (4105:ℝ)≤w by linarith),?_⟩
  intro q hq n pos
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  let n := k+1
  let L := 17*(w:ℝ)/2
  have hL : 0<L := by dsimp [L]; positivity
  have hbase : 8*((w:ℝ)+513) ≤ t*L := by dsimp [t,L]; linarith
  have hn : 1≤(n:ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  have hcast : (q n:ℝ) ≤ 512*(8:ℝ)^n*(n:ℝ)^2*((n+2).choose 2:ℕ)*((w:ℝ)+513)^k := by
    have hh := hq n (by dsimp [n]; omega)
    have hk : n-1=k := by simp [n]
    rw [hk] at hh
    exact_mod_cast hh
  have hbin : (((n+2).choose 2:ℕ):ℝ) ≤ 9*(n:ℝ)^2 := by
    have hc : (((n+2).choose 2:ℕ):ℝ) ≤ ((n:ℝ)+2)^2 := by exact_mod_cast Nat.choose_le_pow (n+2) 2
    nlinarith only [hc,hn,sq_nonneg ((n:ℝ)-1)]
  have hmajor : (q n:ℝ)*((w:ℝ)+513) ≤ 4608*(n:ℝ)^4*(8*((w:ℝ)+513))^n := by
    have hx := mul_le_mul_of_nonneg_right hcast (by positivity : 0≤(w:ℝ)+513)
    have hy := mul_le_mul_of_nonneg_left hbin (by positivity : 0≤512*(8:ℝ)^n*(n:ℝ)^2*((w:ℝ)+513)^n)
    rw [mul_pow]
    rw [show ((w:ℝ)+513)^n = ((w:ℝ)+513)^k*((w:ℝ)+513) from pow_succ ..] at hy ⊢
    nlinarith only [hx,hy]
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 8*((w:ℝ)+513)) hbase n
  have hbd : (n:ℝ)^6*t^n ≤ M := hM ⟨n,rfl⟩
  have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : 0≤4608*(n:ℝ)^4)
  have h1 := mul_le_mul_of_nonneg_right (hmajor.trans hmul) (by positivity : 0≤(n:ℝ)^2)
  rw [mul_pow] at h1
  have hm' := mul_le_mul_of_nonneg_right hbd (pow_nonneg hL.le n)
  have hc' := mul_le_mul_of_nonneg_right (show 4608*M ≤ ((w:ℝ)+513)/16384 by linarith) (pow_nonneg hL.le n)
  change (q n:ℝ) ≤ (L^n/(n:ℝ)^2)/16384
  apply (le_div_iff₀ (by norm_num)).mpr
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right (a:=(w:ℝ)+513) _ (by positivity)
  nlinarith only [h1,hm',hc']

end PermutationLimit
end

section
open AtomicGrowth Filter Finset
open scoped Topology

namespace PermutationLimit

structure Retained where
  valley : ℕ
  peak : ℕ
  members : Class

structure RetainedSpec (Q : Class) (L : ℝ) (last : ℕ) (s : Retained) : Prop where
  after : last+1<s.valley
  gap : s.valley<s.peak
  hereditary : Hereditary s.members
  perms : ∀ w ∈ s.members, IsPerm w
  cutoff : ∀ w ∈ s.members, w.length ≤ s.peak
  small : ∀ n ≤ s.valley, level s.members n ⊆ level Q n
  control : ∀ n, s.valley<n → ((level s.members n).card:ℝ) ≤ weight L n /1024
  many : weight L s.peak /2048 ≤ (level s.members s.peak).card

theorem retained_stage {w D Q} (g : GridFacts w D Q) {L : ℝ} (large : 1<L)
    (gap : L<9*(w:ℝ)) (last : ℕ) : ∃ s, RetainedSpec Q L last s := by
  classical
  have dinv := tendsto_pow_const_mul_const_pow_of_lt_one 2 (inv_nonneg.mpr (by linarith : 0≤L))
    (inv_lt_one_of_one_lt₀ large)
  have fl := dinv.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2048))
  obtain ⟨v,hv⟩ := eventually_atTop.mp fl
  let m := max (last+2) v
  obtain ⟨h,hh,hs⟩ := grid_small g m
  let P (n : ℕ) := m<n ∧ weight L n/1024 ≤ (level (D h) n).card
  have ex : ∃ n, P n := by
    have he := (g.peak h hh).eventually (eventually_gt_nhds gap)
    obtain ⟨n,hn,mg⟩ := ((eventually_gt_atTop m).and he).exists
    have np : 0<n := (Nat.zero_le _).trans_lt hn
    have hh' := pow_le_pow_left₀ (by linarith : 0≤L) mg.le n
    unfold growth at hh'
    rw [Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) np.ne'] at hh'
    have nr : (1:ℝ)≤n := by exact_mod_cast np
    have h1 : weight L n≤L^n := by
      unfold weight
      apply div_le_self (by positivity : 0≤L^n)
      nlinarith [sq_nonneg ((n:ℝ)-1)]
    exact ⟨n,hn,(show weight L n/1024 ≤ weight L n by linarith [(weight_pos (by linarith : 0<L) np).le]).trans (h1.trans hh')⟩
  let p := Nat.find ex
  obtain ⟨mp,ge⟩ := Nat.find_spec ex
  change m<p at mp
  change weight L p/1024 ≤ (level (D h) p).card at ge
  let c := weight L p/1024
  obtain ⟨F,hsub,card⟩ := Finset.exists_subset_card_eq (s:=level (D h) p) (Nat.floor_le_of_le ge)
  let A : Class := {u | IsPerm u ∧ u ∈ D h ∧ (u.length<p ∨ u∈F)}
  have bound (u) (hu : u ∈ A) : u.length≤p := hu.2.2.elim (·.le) (fun hb => (mem_level.mp (hsub hb)).2.1.le)
  have big : 2 ≤ c := by
    have ep := hv p ((le_max_right (last+2) v).trans mp.le)
    change (p:ℝ)^2*(L⁻¹)^p < 1/2048 at ep
    rw [inv_pow,← div_eq_mul_inv] at ep
    have hL : 0<L := by linarith
    have h' := (div_lt_iff₀ (pow_pos hL _)).mp ep
    change 2 ≤ (L^p/(p:ℝ)^2)/1024
    apply (le_div_iff₀ (by norm_num)).mpr
    apply (le_div_iff₀ (by have pp : 0<p := (Nat.zero_le _).trans_lt mp; positivity)).mpr
    linarith
  have top : level A p=F := by
    ext u; constructor
    · intro hu
      obtain ⟨_,hn,_,_,lt|f⟩ := mem_level.mp hu
      · omega
      · exact f
    · intro f
      obtain ⟨hp,len,hd⟩ := mem_level.mp (hsub f)
      exact mem_level.mpr ⟨hp,len,hp,hd,Or.inr f⟩
  refine ⟨⟨m,p,A⟩,(show last+1<m from (by have := le_max_left (last+2) v; omega)),
    mp,?_,fun _ hu => hu.1,bound,?_,?_,?_⟩
  · rintro u hu _ ⟨z,hz,rfl⟩
    have hp := standard_perm (hz.nodup (hu.1.nodup_iff.mpr List.nodup_range))
    refine ⟨hp,g.hereditary h hh _ hu.2.1 _ ⟨z,hz,rfl⟩,?_⟩
    by_cases lt : z.length<p
    · exact Or.inl (by simpa using lt)
    · have e := hz.eq_of_length_le ((bound _ hu).trans (by omega))
      rw [e,standard_of_perm hu.1]
      exact hu.2.2
  · intro n hn u hu
    obtain ⟨hp,el,hm⟩ := mem_level.mp hu
    have hit := hs _ hm.2.1 hp _ (List.Sublist.refl _) (el.trans_le hn)
    simpa [standard_of_perm hp,el] using hit
  · intro n mn
    rcases lt_trichotomy n p with np|rfl|pn
    · have notp := Nat.find_min ex np
      have small : ((level (D h) n).card:ℝ) < weight L n/1024 := by
        by_contra! no
        exact notp ⟨mn,no⟩
      apply le_trans _ small.le
      exact_mod_cast card_le_card (show level A n ⊆ level (D h) n from fun u hu => by
        obtain ⟨up,len,hm⟩ := mem_level.mp hu
        exact mem_level.mpr ⟨up,len,hm.2.1⟩)
    · rw [top,card]
      exact Nat.floor_le (by linarith : 0≤c)
    · have empty : level A n=∅ := eq_empty_iff_forall_notMem.mpr (fun u hu => by
        obtain ⟨_,len,hm⟩ := mem_level.mp hu
        exact pn.not_ge (len ▸ bound _ hm))
      rw [empty]; simp only [card_empty,Nat.cast_zero]
      exact div_nonneg (weight_pos (by linarith) ((Nat.zero_le _).trans_lt mn)).le (by norm_num)
  · rw [top,card]
    have hb := Nat.lt_floor_add_one c
    change weight L p/2048 ≤ (⌊c⌋₊:ℝ)
    dsimp [c] at big hb
    linarith

end PermutationLimit
end

section
open AtomicGrowth Finset Filter
open scoped Topology

namespace PermutationLimit

def retainSchedule (make : ℕ → Retained) : ℕ → Retained
  | 0 => make 0
  | i+1 => make (retainSchedule make i).peak


end PermutationLimit
end

section
open Filter Finset AtomicGrowth
open scoped Topology

namespace PermutationLimit

/-- The two orders on a word are position order and the order of its values.
This is the satisfaction relation for the sentence with prefix ∃ x ∀ y. -/
def firstMinimum (w : Word) : Prop :=
  ∃ x : Fin w.length, ∀ y : Fin w.length, ¬y<x ∧ ¬w.get y < w.get x

def prepend (w : Word) : Word := direct [0] w

@[simp] theorem prepend_eq (w : Word) : prepend w = 0 :: w.map (1+·) := rfl

theorem prepend_injective : Function.Injective prepend := by
  intro u v h
  have hm : u.map (1+·) = v.map (1+·) := (List.cons.inj h).2
  exact List.map_injective_iff.mpr (fun _ _ => Nat.add_left_cancel) hm

theorem singleton_perm : IsPerm [0] := List.Perm.refl _

theorem prepend_min (w : Word) : firstMinimum (prepend w) := by
  refine ⟨⟨0,by simp⟩,fun y => ⟨by change ¬y.val<0; omega,?_⟩⟩
  simp

theorem prepend_tail (w : Word) (hp : IsPerm w) : Contains w (prepend w) :=
  ⟨w.map (1+·),List.Sublist.cons _ (List.Sublist.refl _),(standard_shift w 1).trans (standard_of_perm hp)⟩

theorem of_firstMinimum {w : Word} (hp : IsPerm w) (hm : firstMinimum w) :
    ∃ u, IsPerm u ∧ w = prepend u := by
  cases w with
  | nil => obtain ⟨x,_⟩ := hm; exact Fin.elim0 x
  | cons a as =>
    obtain ⟨x,hx⟩ := hm
    let z : Fin (a::as).length := ⟨0,by simp⟩
    have ex : x=z := Fin.ext (by change x.val=0; have := (hx z).1; change ¬0<x.val at this; omega)
    subst x
    have mem : 0∈a::as := hp.mem_iff.mpr (by simp)
    obtain ⟨i,hb,hi⟩ := List.getElem_of_mem mem
    have ha : a=0 := by
      have hs := (hx ⟨i,hb⟩).2
      change ¬ (a::as)[i] < a at hs
      rw [hi] at hs
      omega
    subst a
    have perm : as.Perm ((List.range as.length).map (1+·)) := by
      have e : List.range (0::as).length = 0::(List.range as.length).map (1+·) := by
        rw [List.length_cons,List.range_succ_eq_map]
        simp [Nat.add_comm]
      exact (List.perm_cons 0).mp (e ▸ hp)
    let u := as.map (·-1)
    have hu : IsPerm u := by
      have eqf : (fun x : ℕ => 1+x-1) = id := funext (fun x => by change 1+x-1=x; omega)
      have h := perm.map (·-1)
      rw [List.map_map] at h
      change u.Perm ((List.range as.length).map fun x => 1+x-1) at h
      rw [eqf,List.map_id] at h
      simpa [IsPerm,u] using h
    refine ⟨u,hu,?_⟩
    simp only [prepend_eq,List.cons.injEq,true_and,u,List.map_map]
    symm
    calc
      _ = as.map id := by
        apply List.map_congr_left
        intro x hx
        obtain ⟨q,_,rfl⟩ := List.mem_map.mp (perm.mem_iff.mp hx)
        simp [Function.comp_def,Nat.add_comm 1]
      _ = _ := List.map_id _

noncomputable def witnesses (A : Class) (n : ℕ) : Finset Word := by
  classical
  exact (level A n).filter firstMinimum

@[simp] theorem mem_witnesses {w : Word} {A n} :
    w ∈ witnesses A n ↔ w ∈ level A n ∧ firstMinimum w := by classical simp [witnesses]

noncomputable def probability (A : Class) (n : ℕ) : ℝ :=
  ((witnesses A n).card : ℝ)/(level A n).card

def SumClosed (A : Class) : Prop := ∀ u ∈ A, ∀ v ∈ A, direct u v ∈ A

/-- Deletion and insertion of the first minimum are inverse on a hereditary
sum-closed class containing the singleton. -/
theorem sumClosed_witnesses {A : Class} (ha : Hereditary A) (hs : SumClosed A)
    (one : [0] ∈ A) (n : ℕ) :
    witnesses A (n+1) = (level A n).image prepend := by
  classical
  ext w
  constructor
  · rintro hw
    obtain ⟨hl,hm⟩ := mem_witnesses.mp hw
    obtain ⟨hp,hn,hwA⟩ := mem_level.mp hl
    obtain ⟨u,hu,rfl⟩ := of_firstMinimum hp hm
    exact mem_image.mpr ⟨u,mem_level.mpr ⟨hu,by simpa using hn,ha _ hwA _ (prepend_tail _ hu)⟩,rfl⟩
  · intro hw
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
    obtain ⟨hp,hn,hA⟩ := mem_level.mp hu
    exact mem_witnesses.mpr ⟨mem_level.mpr ⟨direct_perm singleton_perm hp,by simp [hn],hs _ one _ hA⟩,prepend_min _⟩

theorem sumClosed_probability {A : Class} (ha : Hereditary A) (hs : SumClosed A)
    (one : [0] ∈ A) (n : ℕ) :
    probability A (n+1) = ((level A n).card : ℝ)/(level A (n+1)).card := by
  rw [probability,sumClosed_witnesses ha hs one,Finset.card_image_of_injective _ prepend_injective]

end PermutationLimit
end

section
open AtomicGrowth Finset

namespace PermutationLimit

/-- Patterns of finite direct sums of members of B. -/
def sumHull (B : Class) : Class :=
  {u | ∃ bs : List Word, (∀ b ∈ bs, b∈B) ∧ Contains u (blocks bs)}

theorem sumHull_hereditary (B : Class) : Hereditary (sumHull B) := by
  rintro w ⟨bs,hb,hw⟩ u hu
  exact ⟨bs,hb,hu.trans hw⟩

theorem sumHull_perms {B : Class} (hp : ∀ w∈B, IsPerm w) : ∀ w ∈ sumHull B, IsPerm w := by
  rintro _ ⟨bs,hb,z,hz,rfl⟩
  exact standard_perm (hz.nodup ((blocks_perm _ (fun a ha => hp _ (hb _ ha))).nodup_iff.mpr List.nodup_range))

theorem sumHull_closed {B : Class} (hp : ∀ w∈B, IsPerm w) : SumClosed (sumHull B) := by
  rintro _ ⟨xs,hx,u,hu,rfl⟩ _ ⟨ys,hy,v,hv,rfl⟩
  refine ⟨xs++ys,fun b hb => (List.mem_append.mp hb).elim (hx b) (hy b),?_⟩
  rw [blocks_append]
  let x := blocks xs
  refine ⟨u++v.map (x.length+·),hu.append (hv.map _),?_⟩
  have per := blocks_perm xs (fun b hb => hp _ (hx _ hb))
  have sep : ∀ a∈u, ∀ b∈v.map (x.length+·), a<b := by
    intro a ha b hb
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hb
    exact lt_of_lt_of_le (List.mem_range.mp (per.mem_iff.mp (hu.subset ha))) (Nat.le_add_right ..)
  rw [standard_append _ _ sep,standard_shift]

theorem in_sumHull {B : Class} {w : Word} (hp : IsPerm w) (hw : w∈B) : w ∈ sumHull B :=
  ⟨[w],by simpa using (show w∈B from hw),block_contains (xs:=[w]) (by simp) hp⟩

theorem hull_products {B : Class} (hb : Hereditary B) (hp : ∀ w∈B, IsPerm w) (n : ℕ) :
    level (sumHull B) n ⊆ products (level B) n := by
  intro u hu
  obtain ⟨_,len,bs,hm,z,hz,rfl⟩ := mem_level.mp hu
  have hs (b) (h : b∈bs) (q : Word) (hq : q.Sublist b) (_ : q.length≤n) (_ : q≠[]) :
      standard q ∈ level B q.length := by
    have bmem := hm _ h
    exact mem_level.mpr ⟨standard_perm (hq.nodup ((hp _ bmem).nodup_iff.mpr List.nodup_range)),
      length_standard _,hb _ bmem _ ⟨q,hq,rfl⟩⟩
  have lz : z.length=n := by simpa using len
  simpa [lz] using products_suffix bs (fun b h => hp _ (hm _ h)) hs z hz lz.le

theorem products_recurrence (Q : ℕ → Finset Word) (n : ℕ) :
    (products Q (n+1)).card ≤ (Q (n+1)).card +
      ∑ i : Fin n, (Q (i.val+1)).card*(products Q (n-i.val)).card := by
  classical
  let T (i : Fin (n+1)) := ((Q (i.val+1)) ×ˢ products Q (n-i.val)).image (fun v => direct v.1 v.2)
  have h : (products Q (n+1)).card ≤ ∑ i : Fin (n+1), (Q (i.val+1)).card*(products Q (n-i.val)).card := by
    rw [products]
    exact (card_biUnion_le (s:=univ) (t:=T)).trans (sum_le_sum (fun i _ => card_image_le.trans (card_product _ _).le))
  rw [Fin.sum_univ_castSucc] at h
  simpa [products,Nat.add_comm] using h

theorem products_weight_bound {L : ℝ} (pos : 0<L) {Q : ℕ → Finset Word}
    (small : ∀ n, 0<n → ((Q n).card:ℝ) ≤ weight L n/512) (n : ℕ) (hn : 0<n) :
    ((products Q n).card:ℝ) ≤ (Q n).card + weight L n/8192 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have term (i : Fin n) : (Q (i.val+1)).card*(↑(products Q (n-i.val)).card:ℝ) ≤
        (1/512*(1/512+1/8192))*(weight L (i.val+1)*weight L (n-i.val)) := by
      have jp := Nat.sub_pos_of_lt i.isLt
      have bound := ih (n-i.val) (by omega) jp
      have right : ((products Q (n-i.val)).card:ℝ) ≤ weight L (n-i.val)*(1/512+1/8192) := by
        linarith [small _ jp]
      exact (mul_le_mul (small _ (Nat.zero_lt_succ _)) right (Nat.cast_nonneg _)
        (div_nonneg (weight_pos pos (Nat.zero_lt_succ _)).le (by norm_num))).trans_eq (by ring)
    have hrec : ((products Q (n+1)).card:ℝ) ≤ (Q (n+1)).card +
        ∑ i : Fin n, (Q (i.val+1)).card*(↑(products Q (n-i.val)).card:ℝ) := by
      exact_mod_cast products_recurrence Q n
    have hsum := sum_le_sum (s:=univ) (fun i _ => term i)
    rw [←mul_sum] at hsum
    have hconv := mul_le_mul_of_nonneg_left (weight_convolution pos n)
      (by norm_num : (0:ℝ)≤1/512*(1/512+1/8192))
    linarith only [hrec,hsum,hconv,(weight_pos pos (Nat.zero_lt_succ n)).le]

end PermutationLimit
end

section
open Filter
open scoped Topology

namespace PermutationLimit

/-- Adjacent troughs force the consecutive ratios above 2/L, while peaks of
order L^n/n² preclude an eventual geometric upper bound of ratio 2L/3. -/
theorem ratios_no_limit {L : ℝ} (pos : 0<L) {a : ℕ → ℝ} (ap : ∀ n, 0<a n)
    {t : ℕ → ℕ} (ht : Tendsto t atTop atTop)
    (high : ∀ i, weight L (t i)/2048 ≤ a (t i))
    (low : ∀ i, a (t i+1) ≤ 3*weight L (t i+1)/16384) :
    ¬ ∃ x : ℝ, Tendsto (fun n => a n/a (n+1)) atTop (𝓝 x) := by
  rintro ⟨x,hx⟩
  have spike : ∀ᶠ i in atTop, 2/L ≤ a (t i)/a (t i+1) := by
    filter_upwards [ht.eventually_ge_atTop 1] with i ip
    let n := t i
    have pp : 0<(n:ℝ) := by exact_mod_cast ip
    have sh : weight L (n+1) ≤ L*weight L n := by
      unfold weight
      push_cast; rw [pow_succ]
      have hh : (n:ℝ)^2 ≤ ((n:ℝ)+1)^2 := by nlinarith
      calc _ ≤ (L^n*L)/(n:ℝ)^2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hh
           _ = _ := by ring
    have psh := mul_le_mul_of_nonneg_left (high i) pos.le
    have wp := mul_nonneg pos.le (weight_pos pos (show 0<n by omega)).le
    apply (div_le_div_iff₀ pos (ap _)).mpr
    change 2*a (n+1) ≤ a n*L
    have lower := low i
    change a (n+1) ≤ 3*weight L (n+1)/16384 at lower
    change L*(weight L n/2048) ≤ L*a n at psh
    linarith only [psh,lower,sh,wp]
  have xmin := ge_of_tendsto_of_frequently (hx.comp ht) spike.frequently
  let R := L*(2/3)
  have rp : 0<R := by dsimp [R]; positivity
  have below : 1/R < x := by
    apply lt_of_lt_of_le _ xmin
    dsimp [R]
    field_simp; linarith
  have ev := hx.eventually (eventually_gt_nhds below)
  obtain ⟨N,next⟩ := eventually_atTop.mp ev
  have step (n) (hn : N≤n) : a (n+1) ≤ a n*R := by
    have h := (div_lt_div_iff₀ rp (ap (n+1))).mp (next n hn)
    linarith
  have bnd (d) : a (N+d) ≤ a N*R^d := by
    induction d with
    | zero => simp
    | succ d ih =>
      exact (step (N+d) (by omega)).trans ((mul_le_mul_of_nonneg_right ih rp.le).trans_eq (by rw [pow_succ]; ring))
  let M := a N/R^N
  have mp : 0<M := div_pos (ap N) (pow_pos rp N)
  have global (n) (hn : N≤n) : a n ≤ M*R^n := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
    apply (bnd d).trans_eq
    dsimp [M]
    rw [pow_add]; field_simp
  have decay := ((tendsto_pow_const_mul_const_pow_of_lt_one 2 (by norm_num : (0:ℝ)≤2/3)
    (by norm_num : (2:ℝ)/3<1)).comp ht).const_mul (2048*M)
  rw [mul_zero] at decay
  obtain ⟨i,small,hn,ip⟩ := ((decay.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1))).and
    ((ht.eventually_ge_atTop N).and (ht.eventually_ge_atTop 1))).exists
  let n := t i
  have pp : 0<(n:ℝ) := by exact_mod_cast ip
  have hh := (high i).trans (global (t i) hn)
  change (L^n/(n:ℝ)^2)/2048 ≤ M*(L*(2/3))^n at hh
  rw [mul_pow] at hh
  have hg := (div_le_iff₀ (sq_pos_of_pos pp)).mp ((div_le_iff₀ (by norm_num)).mp hh)
  have gr : 1*L^n ≤ (2048*M*((n:ℝ)^2*(2/3)^n))*L^n := by linarith only [hg]
  exact (not_lt_of_ge ((mul_le_mul_iff_left₀ (pow_pos pos n)).mp gr)) small

end PermutationLimit
end

section
open AtomicGrowth Finset Filter
open scoped Topology

namespace PermutationLimit

theorem sum_supermultiplicative {A : Class} (hs : SumClosed A) (m n : ℕ) :
    (level A m).card*(level A n).card ≤ (level A (m+n)).card := by
  classical
  let f (z : Word × Word) := direct z.1 z.2
  let S := level A m ×ˢ level A n
  have incl : S.image f ⊆ level A (m+n) := by
    intro w hw
    obtain ⟨⟨u,v⟩,h,rfl⟩ := mem_image.mp hw
    obtain ⟨hu,hv⟩ := mem_product.mp h
    obtain ⟨up,ul,um⟩ := mem_level.mp hu
    obtain ⟨vp,vl,vm⟩ := mem_level.mp hv
    exact mem_level.mpr ⟨direct_perm up vp,by simp [f,ul,vl],hs _ um _ vm⟩
  have inj : Set.InjOn f S := by
    rintro ⟨u,v⟩ h ⟨u',v'⟩ h' eq
    have ul := (mem_level.mp (mem_product.mp h).1).2.1
    have ul' := (mem_level.mp (mem_product.mp h').1).2.1
    change u ++ v.map (u.length+·) = u' ++ v'.map (u'.length+·) at eq
    have hu : u=u' := by
      have := congrArg (List.take m) eq
      simpa [List.take_append,ul,ul'] using this
    subst u'
    have vm := List.append_cancel_left eq
    exact Prod.ext rfl (List.map_injective_iff.mpr (fun _ _ => Nat.add_left_cancel) vm)
  have h := card_le_card incl
  rwa [card_image_of_injOn inj,card_product] at h

/-- Supermultiplicativity supplies a genuine growth rate. Polynomially
attenuated peaks force its value to equal the global exponential upper bound. -/
theorem growth_from_peaks {A : Class} (hs : SumClosed A) (all : ∀ n, (level A n).Nonempty)
    {L : ℝ} (pos : 0<L) (upper : ∀ n, 0<n → ((level A n).card:ℝ)≤L^n)
    {t : ℕ → ℕ} (ht : Tendsto t atTop atTop)
    (peak : ∀ i, weight L (t i)/2048 ≤ (level A (t i)).card) :
    Tendsto (growth A) atTop (𝓝 L) := by
  let a (n) := ((level A n).card:ℝ)
  have ap (n) : 0<a n := by dsimp [a]; exact_mod_cast card_pos.mpr (all n)
  have sub : Submultiplicative (fun n => (a n)⁻¹) := by
    intro m n
    rw [←mul_inv_rev,mul_comm]
    apply inv_anti₀ (mul_pos (ap _) (ap _))
    dsimp [a]; exact_mod_cast sum_supermultiplicative hs m n
  have lim := sub.tendsto_lim (fun n => (inv_pos.mpr (ap n)).le)
  have low : ∀ᶠ n : ℕ in atTop, L⁻¹ ≤ ((a n)⁻¹)^((n:ℝ)⁻¹) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have up := inv_anti₀ (ap n) (upper n hn)
    have hh := Real.rpow_le_rpow (inv_nonneg.mpr (pow_nonneg pos.le _)) up (by positivity : 0≤(n:ℝ)⁻¹)
    rwa [Real.inv_rpow (pow_nonneg pos.le _),Real.pow_rpow_inv_natCast pos.le hn.ne'] at hh
  have limpos := (inv_pos.mpr pos).trans_le (ge_of_tendsto lim low)
  have ag : Tendsto (growth A) atTop (𝓝 sub.lim⁻¹) := (lim.inv₀ limpos.ne').congr (fun n => by
    simp only [Function.comp_apply,Real.inv_rpow (ap n).le,inv_inv]; rfl)
  have mg := inv_anti₀ (inv_pos.mpr pos) (ge_of_tendsto lim low)
  rw [inv_inv] at mg
  suffices eq : sub.lim⁻¹=L by rwa [eq] at ag
  by_contra ne
  obtain ⟨r,lr,rl⟩ := exists_between (lt_of_le_of_ne mg ne)
  have rp := (inv_pos.mpr limpos).trans lr
  have hi := (ag.comp ht).eventually (eventually_lt_nhds lr)
  have decay := ((tendsto_pow_const_mul_const_pow_of_lt_one 2 (div_nonneg rp.le pos.le)
    ((div_lt_one pos).mpr rl)).comp ht).const_mul 2048
  rw [mul_zero] at decay
  obtain ⟨i,cut,bd,ip⟩ := (hi.and ((decay.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1))).and
    (ht.eventually_ge_atTop 1))).exists
  let n := t i
  have np : 0<n := ip
  have pp : 0<(n:ℝ) := by exact_mod_cast np
  change a n ^ ((n:ℝ)⁻¹) < r at cut
  have hu := pow_le_pow_left₀ (Real.rpow_nonneg (ap n).le _) cut.le n
  rw [Real.rpow_inv_natCast_pow (ap n).le np.ne'] at hu
  have h := (peak i).trans hu
  change (L^n/(n:ℝ)^2)/2048 ≤ r^n at h
  have h1 := (div_le_iff₀ (sq_pos_of_pos pp)).mp ((div_le_iff₀ (by norm_num)).mp h)
  change 2048*((n:ℝ)^2*(r/L)^n)<1 at bd
  rw [div_pow] at bd
  have e : 2048*((n:ℝ)^2*(r^n/L^n)) = (r^n*2048*(n:ℝ)^2)/L^n := by ring
  rw [e] at bd
  have h2 := (div_lt_iff₀ (pow_pos pos _)).mp bd
  linarith only [h1,h2]

end PermutationLimit
end

section
open AtomicGrowth Finset Filter
open scoped Topology

namespace PermutationLimit

/-- The exact manuscript union keeps all recurrent permutations from the
outset. Its levels just after a peak coincide with the recurrent levels. -/
theorem retained_with_recurrent {Q : Class} {L : ℝ} (pos : 0<L)
    (herQ : Hereditary Q) (realQ : ∀ w∈Q,IsPerm w)
    (small : ∀ n, 0<n → ((level Q n).card:ℝ) ≤ weight L n /16384)
    (make : ℕ → Retained) (good : ∀ n, RetainedSpec Q L n (make n)) :
    ∃ (B : Class) (t : ℕ → ℕ), Hereditary B ∧ (∀ w ∈ B, IsPerm w) ∧
      [0] ∈ B ∧ StrictMono t ∧
      (∀ n, 0<n → ((level B n).card:ℝ) ≤ weight L n /512) ∧
      (∀ i, weight L (t i)/2048 ≤ (level B (t i)).card) ∧
      Q ⊆ B ∧ (∀ i, level B (t i+1)=level Q (t i+1)) := by
  classical
  let s := retainSchedule make
  let B : Class := {w | w∈Q ∨ ∃ i,w∈(s i).members}
  have spec (i) : ∃ l, RetainedSpec Q L l (s i) := by
    cases i with
    | zero => exact ⟨_,good 0⟩
    | succ k => exact ⟨_,good (s k).peak⟩
  have step (i) : (s i).peak+1 < (s (i+1)).valley := (good (s i).peak).after
  have pm : StrictMono fun i => (s i).peak := strictMono_nat_of_lt_succ fun i => by
    obtain ⟨l,h⟩ := spec (i+1)
    exact (Nat.lt_succ_self _).trans ((step i).trans h.gap)
  have vm : StrictMono fun i => (s i).valley := strictMono_nat_of_lt_succ fun i => by
    obtain ⟨l,h⟩ := spec i
    exact h.gap.trans ((Nat.lt_succ_self _).trans (step i))
  have idle (n) (i) (h : ¬((s i).valley<n ∧ n≤(s i).peak)) :
      level (s i).members n ⊆ level Q n := by
    obtain ⟨_,g⟩ := spec i
    by_cases low : n≤(s i).valley
    · exact g.small n low
    · intro w hw
      obtain ⟨_,len,mem⟩ := mem_level.mp hw
      exact (h ⟨by omega,len ▸ g.cutoff w mem⟩).elim
  have disj (n i j) (hi : (s i).valley<n ∧ n≤(s i).peak)
      (hj : (s j).valley<n ∧ n≤(s j).peak) : i=j := by
    wlog he : i≤j generalizing i j
    · exact (this j i hj hi (by omega)).symm
    by_contra neq
    have reach := vm.monotone (show i+1≤j by omega)
    have := step i; omega
  have subB (i n) : level (s i).members n ⊆ level B n := by
    intro w hw
    obtain ⟨hp,len,h⟩ := mem_level.mp hw
    exact mem_level.mpr ⟨hp,len,Or.inr ⟨i,h⟩⟩
  have hered : Hereditary B := by
    rintro v (hv|⟨i,hv⟩) u hu
    · exact Or.inl (herQ _ hv _ hu)
    · obtain ⟨_,g⟩ := spec i
      exact Or.inr ⟨i,g.hereditary _ hv _ hu⟩
  have high (i) : weight L (s i).peak/2048 ≤ (level B (s i).peak).card := by
    obtain ⟨_,g⟩ := spec i
    exact g.many.trans (by exact_mod_cast card_le_card (subB i _))
  refine ⟨B,fun i => (s i).peak,hered,?_,?_,pm,?_,high,fun _ h => Or.inl h,?_⟩
  · rintro w (hw|⟨i,hw⟩)
    · exact realQ _ hw
    · obtain ⟨_,g⟩ := spec i
      exact g.perms _ hw
  · obtain ⟨_,g⟩ := spec 0
    have pp := (Nat.zero_le _).trans_lt g.gap
    have wn := (div_pos (weight_pos pos pp) (by norm_num : (0:ℝ)<2048)).trans_le (high 0)
    have non : 0<(level B (s 0).peak).card := by exact_mod_cast wn
    obtain ⟨w,hw⟩ := card_pos.mp non
    obtain ⟨hp,len,hm⟩ := mem_level.mp hw
    have mem : 0∈w := hp.mem_iff.mpr (List.mem_range.mpr (len ▸ pp))
    exact hered _ hm _ ⟨[0],List.singleton_sublist.mpr mem,rfl⟩
  · intro n hn
    by_cases ex : ∃ i, (s i).valley<n ∧ n≤(s i).peak
    · obtain ⟨i,hi⟩ := ex
      have subs : level B n ⊆ level Q n ∪ level (s i).members n := by
        intro w hw
        obtain ⟨hp,len,(hq|⟨j,hm⟩)⟩ := mem_level.mp hw
        · exact mem_union_left _ (mem_level.mpr ⟨hp,len,hq⟩)
        have hit := mem_level.mpr ⟨hp,len,hm⟩
        by_cases e : j=i
        · subst j; exact mem_union_right _ hit
        · exact mem_union_left _ (idle n j (fun hj => e (disj n j i hj hi)) hit)
      obtain ⟨_,g⟩ := spec i
      have count : ((level B n).card:ℝ) ≤ ((level Q n).card:ℝ)+(level (s i).members n).card := by
        exact_mod_cast (card_le_card subs).trans (card_union_le _ _)
      linarith [small n hn,g.control n hi.1,(weight_pos pos hn).le]
    · have incl : level B n ⊆ level Q n := by
        rintro w hw
        obtain ⟨hp,len,(hq|⟨i,hm⟩)⟩ := mem_level.mp hw
        · exact mem_level.mpr ⟨hp,len,hq⟩
        exact idle n i (fun hi => ex ⟨i,hi⟩) (mem_level.mpr ⟨hp,len,hm⟩)
      exact (show ((level B n).card:ℝ) ≤ (level Q n).card by exact_mod_cast card_le_card incl).trans
        (by linarith [small n hn,(weight_pos pos hn).le])
  · intro i
    have incl : level B ((s i).peak+1) ⊆ level Q ((s i).peak+1) := by
      intro w hw
      obtain ⟨hp,len,(hq|⟨j,hm⟩)⟩ := mem_level.mp hw
      · exact mem_level.mpr ⟨hp,len,hq⟩
      apply idle _ j _ (mem_level.mpr ⟨hp,len,hm⟩)
      rintro ⟨hj,hk⟩
      by_cases e : j ≤ i
      · have := pm.monotone e; omega
      · have := vm.monotone (show i+1≤j by omega)
        have := step i; omega
    apply Finset.Subset.antisymm incl
    intro w hw
    obtain ⟨hp,hlen,hq⟩ := mem_level.mp hw
    exact mem_level.mpr ⟨hp,hlen,Or.inl hq⟩

end PermutationLimit
end

section
namespace PermutationLimit.TwoOrders
open FirstOrder FirstOrder.Language AtomicGrowth Filter
open scoped Topology

inductive Symbol : ℕ → Type
  | position : Symbol 2
  | value : Symbol 2

def language : FirstOrder.Language := ⟨fun _ => Empty,Symbol⟩

/-- Both orders are interpreted on the positions of the same word. -/
@[instance_reducible] def structureOf (w : Word) : language.Structure (Fin w.length) where
  funMap := fun f => nomatch f
  RelMap := fun {k} r =>
    match k,r with
    | _,Symbol.position => fun args => args 0 < args 1
    | _,Symbol.value => fun args => w.get (args 0) < w.get (args 1)

def models (w : Word) (φ : language.Sentence) : Prop :=
  letI := structureOf w
  Sentence.Realize (Fin w.length) φ

def bound (i : Fin 2) : language.Term (Empty ⊕ Fin 2) := .var (.inr i)

def noEarlier (r : language.Relations 2) : language.BoundedFormula Empty 2 :=
  (r.boundedFormula₂ (bound 1) (bound 0)).not

/-- The sentence ∃x ∀y (¬(y <pos x) ∧ ¬(y <val x)). -/
def firstSentence : language.Sentence :=
  ((noEarlier Symbol.position ⊓ noEarlier Symbol.value).all).ex

theorem firstSentence_models (w : Word) : models w firstSentence ↔ firstMinimum w := by
  letI := structureOf w
  change (BoundedFormula.Realize firstSentence (default : Empty → Fin w.length) (default : Fin 0 → Fin w.length)) ↔ _
  simp only [firstSentence,BoundedFormula.realize_ex,BoundedFormula.realize_all,
    BoundedFormula.realize_inf,noEarlier,BoundedFormula.realize_not,BoundedFormula.realize_rel₂,
    bound,Term.realize_var,Sum.elim_inr]
  rfl

/-- This probability uses Mathlib's standard satisfaction relation, uniformly
over all distinct length-n permutations in the class. -/
noncomputable def sentenceProbability (A : Class) (φ : language.Sentence) (n : ℕ) : ℝ := by
  classical
  exact (((level A n).filter (fun w => models w φ)).card : ℝ) / (level A n).card

def LimitLaw (A : Class) : Prop :=
  ∀ φ : language.Sentence, ∃ p : ℝ,Tendsto (sentenceProbability A φ) atTop (𝓝 p)

theorem firstSentence_probability (A : Class) : sentenceProbability A firstSentence = probability A := by
  classical
  funext n
  unfold sentenceProbability probability witnesses
  simp only [firstSentence_models]

/-- Quantifier depth of native Mathlib two-order formulas. -/
def depth : ∀ {n}, language.BoundedFormula Empty n → ℕ
  | _,.falsum | _,.equal .. | _,.rel .. => 0
  | _,.imp p q => max (depth p) (depth q)
  | _,.all p => depth p + 1

theorem firstSentence_rank : depth firstSentence=2 := rfl

private theorem term_var {n} (t : language.Term (Empty ⊕ Fin n)) :
    ∃ i : Fin n,t=.var (.inr i) := by
  cases t with
  | var x => cases x with
    | inl a => exact a.elim
    | inr i => exact ⟨i,rfl⟩
  | func f _ => exact nomatch f

private def evalTerm (w : Word) {n} (a : Fin n → Fin w.length)
    (t : language.Term (Empty ⊕ Fin n)) : Fin w.length :=
  letI := structureOf w
  t.realize (Sum.elim Empty.elim a)

private theorem transfer {u w : Word} (hu : 0<u.length) (hw : 0<w.length) {n}
    (p : language.BoundedFormula Empty n) (h : depth p + n ≤ 1)
    (a : Fin n → Fin u.length) (b : Fin n → Fin w.length) :
    @BoundedFormula.Realize _ _ (structureOf u) _ _ p Empty.elim a ↔
    @BoundedFormula.Realize _ _ (structureOf w) _ _ p Empty.elim b := by
  induction p with
  | falsum => rfl
  | equal t s =>
    obtain ⟨i,rfl⟩ := term_var t
    obtain ⟨j,rfl⟩ := term_var s
    have e : i=j := Fin.ext (by have := i.isLt; have := j.isLt; simp [depth] at h; omega)
    subst j
    exact ⟨fun _ => rfl,fun _ => rfl⟩
  | rel r ts =>
    cases r with
    | position =>
      obtain ⟨i,hi⟩ := term_var (ts 0)
      obtain ⟨j,hj⟩ := term_var (ts 1)
      have e : i=j := Fin.ext (by have := i.isLt; have := j.isLt; simp [depth] at h; omega)
      subst j
      change (evalTerm u a (ts 0) < evalTerm u a (ts 1)) ↔ (evalTerm w b (ts 0) < evalTerm w b (ts 1))
      simp [hi,hj]
    | value =>
      obtain ⟨i,hi⟩ := term_var (ts 0)
      obtain ⟨j,hj⟩ := term_var (ts 1)
      have e : i=j := Fin.ext (by have := i.isLt; have := j.isLt; simp [depth] at h; omega)
      subst j
      change (u.get (evalTerm u a (ts 0)) < u.get (evalTerm u a (ts 1))) ↔ (w.get (evalTerm w b (ts 0)) < w.get (evalTerm w b (ts 1)))
      simp [hi,hj]
  | imp p q ip iq =>
    simp only [depth] at h
    exact imp_congr (ip (by omega) a b) (iq (by omega) a b)
  | all p ih =>
    simp only [depth] at h
    constructor
    · intro hp y
      exact (ih (by omega) (Fin.snoc a ⟨0,hu⟩) (Fin.snoc b y)).mp (hp _)
    · intro hp x
      exact (ih (by omega) (Fin.snoc a x) (Fin.snoc b ⟨0,hw⟩)).mpr (hp _)

private theorem models_eq (w : Word) (φ : language.Sentence) : models w φ ↔
    @BoundedFormula.Realize _ _ (structureOf w) _ _ φ Empty.elim default := by
  unfold models Sentence.Realize Formula.Realize
  rw [Subsingleton.elim (default : Empty → Fin w.length) Empty.elim]

theorem rank_one_uniform {A : Class} (all : ∀ n,(level A n).Nonempty) (φ : language.Sentence)
    (h : depth φ ≤ 1) : ∃ b : Bool,∀ n, 0<n → sentenceProbability A φ n = if b then 1 else 0 := by
  classical
  have same (n) (hn : 0<n) (w) (hw : w∈level A n) : models w φ ↔ models [0] φ := by
    obtain ⟨_,len,_⟩ := mem_level.mp hw
    rw [models_eq,models_eq]
    apply transfer (u:=w) (w:=[0]) (len ▸ hn) (by decide) φ (by simpa using h)
  by_cases yes : models [0] φ
  · refine ⟨true,fun n hn => ?_⟩
    have e := Finset.filter_eq_self.mpr (fun w hw => (same n hn w hw).mpr yes)
    simp [sentenceProbability,e,(Finset.card_pos.mpr (all n)).ne']
  · refine ⟨false,fun n hn => ?_⟩
    have e := Finset.filter_eq_empty_iff.mpr (fun w hw hy => yes ((same n hn w hw).mp hy))
    simp [sentenceProbability,e]

end PermutationLimit.TwoOrders
end

section
open AtomicGrowth Finset Filter
open scoped Topology

namespace PermutationLimit

/-- Starting with every recurrent permutation, the actual augmented base
has exactly the recurrent level after every peak. Its sum closure has
the paper's growth rate, yet fails Mathlib's first-order limit law.
Quantifier depth two is optimal even on this one class. -/
theorem sumClosed_logical_gap (M : ℕ → ℕ → GridMatrix)
    (peaks : ∀ w : ℕ,4105≤w → ∀ h≥4,Tendsto (growth (M w h).permutations) atTop (𝓝 (9*(w:ℝ))))
    (counts : ∀ w : ℕ,4105≤w → ∀ n,0<n →
      (level (recurrentClass (fun h => (M w h).permutations)) n).card ≤
        512*8^n*n^2*(n+2).choose 2*(w+513)^(n-1)) :
    ∃ (w : ℕ) (B A : Class) (t : ℕ → ℕ), 4105≤w ∧
      recurrentClass (fun h => (M w h).permutations) ⊆ B ∧ Hereditary B ∧
      StrictMono t ∧ (∀ i,level B (t i+1)=level (recurrentClass (fun h => (M w h).permutations)) (t i+1)) ∧
      A=sumHull B ∧ (∀ u∈A,IsPerm u) ∧ Hereditary A ∧ SumClosed A ∧
      (∃ u,IsPerm u ∧ u∉A) ∧ (∀ n,(level A n).Nonempty) ∧
      Tendsto (growth A) atTop (𝓝 (17*(w:ℝ)/2)) ∧ ¬ TwoOrders.LimitLaw A ∧
      (¬ ∃ p : ℝ,Tendsto (TwoOrders.sentenceProbability A TwoOrders.firstSentence) atTop (𝓝 p)) ∧
      (∀ φ,TwoOrders.depth φ≤1 → ∃ b : Bool,∀ n,0<n →
          TwoOrders.sentenceProbability A φ n = if b then 1 else 0) := by
  classical
  obtain ⟨w,wb,scale⟩ := choose_weight_scale
  let D (h) := (M w h).permutations
  let Q := recurrentClass D
  have herD (h) : Hereditary (D h) := GridMatrix.permutations_hereditary _
  have g : GridFacts w D Q := ⟨fun h _ => herD h,peaks w wb,fun _ => Iff.rfl,counts w wb⟩
  have herQ : Hereditary Q := recurrentClass_hereditary (fun h _ => herD h)
  have realQ : ∀ u∈Q,IsPerm u := by
    intro u hu
    obtain ⟨i,p,hp,rfl⟩ := (show ∃ᶠ i in atTop,u∈D i from hu).exists
    exact standard_perm hp.1
  let L := 17*(w:ℝ)/2
  have wbig : (4105:ℝ)≤w := by exact_mod_cast wb
  have lp : 1<L := by dsimp [L]; linarith
  have lg : L<9*(w:ℝ) := by dsimp [L]; linarith
  have pos : 0<L := by linarith
  choose make good using retained_stage g lp lg
  obtain ⟨B,t,her,per,one,ht,small,high,subQ,afterPeak⟩ :=
    retained_with_recurrent pos herQ realQ (scale (fun n => (level Q n).card) g.count) make good
  let A := sumHull B
  have hper : ∀ u∈A, IsPerm u := sumHull_perms per
  have hher : Hereditary A := sumHull_hereditary _
  have closed : SumClosed A := sumHull_closed per
  have h1 : [0] ∈ A := in_sumHull singleton_perm one
  have an (n) : (level A n).Nonempty := by
    induction n with
    | zero =>
      exact ⟨[],mem_level.mpr ⟨List.Perm.refl _,rfl,[],by simp,Contains.refl (List.Perm.refl [])⟩⟩
    | succ n ih =>
      obtain ⟨u,hu⟩ := ih
      obtain ⟨hp,len,hA⟩ := mem_level.mp hu
      exact ⟨prepend u,mem_level.mpr ⟨direct_perm singleton_perm hp,by simp [len],closed _ h1 _ hA⟩⟩
  let a (n) := ((level A n).card:ℝ)
  have ap (n) : 0<a n := by dsimp [a]; exact_mod_cast card_pos.mpr (an n)
  have max_count (n) (hn : 0<n) : a n ≤ (level B n).card+weight L n/8192 :=
    (show a n ≤ (products (level B) n).card by dsimp [a,A]; exact_mod_cast card_le_card (hull_products her per n)).trans
      (products_weight_bound pos small n hn)
  have hi (i) : weight L (t i)/2048 ≤ a (t i) := by
    apply (high i).trans
    dsimp [a]
    exact_mod_cast card_le_card (show level B (t i) ⊆ level A (t i) from fun u hu => by
      obtain ⟨hp,len,hm⟩ := mem_level.mp hu
      exact mem_level.mpr ⟨hp,len,in_sumHull hp hm⟩)
  have lo (i) : a (t i+1) ≤ 3*weight L (t i+1)/16384 := by
    have low := scale (fun n => (level Q n).card) g.count (t i+1) (Nat.zero_lt_succ _)
    rw [←afterPeak i] at low
    linarith only [max_count (t i+1) (Nat.zero_lt_succ _),low]
  have no := ratios_no_limit pos ap ht.tendsto_atTop hi lo
  have upper (n) (hn : 0<n) : ((level A n).card:ℝ) ≤ L^n := by
    have nr : (1:ℝ) ≤ n := by exact_mod_cast hn
    have wbd : weight L n ≤ L^n := by
      unfold weight
      apply div_le_self (pow_nonneg pos.le _)
      nlinarith only [nr,sq_nonneg ((n:ℝ)-1)]
    change a n ≤ _
    linarith only [max_count n hn,small n hn,wbd,(weight_pos pos hn).le]
  have nonconv : ¬ ∃ x : ℝ,Tendsto (TwoOrders.sentenceProbability A TwoOrders.firstSentence) atTop (𝓝 x) := by
    rw [TwoOrders.firstSentence_probability]
    rintro ⟨x,hx⟩
    exact no ⟨x,(hx.comp (strictMono_nat_of_lt_succ (f:=fun n : ℕ => n+1) (fun i => by simp)).tendsto_atTop).congr
      (fun n => sumClosed_probability hher closed h1 n)⟩
  refine ⟨w,B,A,t,wb,subQ,her,ht,afterPeak,rfl,hper,hher,closed,?_,an,
    growth_from_peaks closed an pos upper ht.tendsto_atTop hi,fun h => nonconv (h _),nonconv,
    TwoOrders.rank_one_uniform an⟩
  · by_contra all
    push Not at all
    have te : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    apply no
    refine ⟨0,(tendsto_inv_atTop_zero.comp te).congr ?_⟩
    intro n
    change ((n:ℝ)+1)⁻¹ = ((level A n).card:ℝ)/(level A (n+1)).card
    rw [full_level all,full_level all,Nat.factorial_succ]
    push_cast
    field_simp [Nat.factorial_ne_zero]

end PermutationLimit
end
