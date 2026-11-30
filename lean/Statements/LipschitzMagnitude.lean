module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section
noncomputable section

section
namespace LineMagnitude
open scoped List

/-- The contribution of a gap of length s, equivalently tanh (s/2). -/
def gap (s : ℝ) := (1 - Real.exp (-s)) / (1 + Real.exp (-s))

theorem gap_pos {s : ℝ} (h : 0 < s) : 0 < gap s := by
  apply div_pos _ (by positivity)
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))

theorem gap_lt_one (s : ℝ) : gap s < 1 := by
  apply (div_lt_iff₀ (by positivity : 0 < 1+Real.exp (-s))).2
  linarith [Real.exp_pos (-s)]

theorem gap_mono : Monotone gap := by
  intro a b hab
  unfold gap
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith [Real.exp_le_exp.mpr (neg_le_neg hab)]

theorem gap_split (a b : ℝ) : gap a + gap b - gap (a+b) = gap a * gap b * gap (a+b) := by
  simp only [gap,neg_add,Real.exp_add]
  field_simp
  ring

def gaps : List ℝ → ℝ
  | [] | [_] => 0
  | a :: b :: xs => gap (b-a) + gaps (b :: xs)

/-- Magnitude by the ordered gap formula; the weighting theorem identifies it
with the total weight for the exponential similarity matrix. -/
def magnitude (s : Finset ℝ) := if s = ∅ then 0 else 1 + gaps s.sort

def Separated (T : Set ℝ) (δ : ℝ) := ∀ x∈T, ∀ y∈T, x≠y → δ ≤ |x-y|

theorem magnitude_list {l : List ℝ} (hl : l.Pairwise (· < ·)) (hn : l ≠ []) :
    magnitude l.toFinset = 1+gaps l := by
  have nod := hl.imp (fun h => ne_of_lt h)
  rw [magnitude, if_neg (by simpa using hn), (List.toFinset_sort _ nod).mpr (hl.imp le_of_lt)]

theorem gap_bounds {δ t : ℝ} (d : 0 < δ) (h : δ ≤ t) :
    (gap δ)^3 ≤ gap t ∧ gap t ≤ 1 := by
  have p := gap_pos d
  have q := gap_lt_one δ
  have m := gap_mono h
  constructor
  · have hq : gap δ * gap δ ≤ 1 := mul_le_one₀ q.le p.le q.le
    have H := mul_le_mul_of_nonneg_right hq p.le
    rw [one_mul] at H
    simpa [pow_succ] using H.trans m
  · exact (gap_lt_one t).le

theorem inner_bounds {δ a b : ℝ} (d : 0 < δ) (ha : δ ≤ a) (hb : δ ≤ b) :
    gap δ ^ 3 ≤ gap a + gap b - gap (a+b) ∧ gap a + gap b - gap (a+b) ≤ 1 := by
  rw [gap_split, pow_succ, pow_two]
  have p := (gap_pos d).le
  have A := gap_mono ha
  have B := gap_mono hb
  have C := gap_mono (show δ ≤ a+b by linarith)
  constructor
  · have hA := p.trans A
    have hB := p.trans B
    gcongr <;> positivity
  · exact (mul_le_mul_of_nonneg_right
      (mul_le_one₀ (gap_lt_one _).le (p.trans B) (gap_lt_one _).le) (p.trans C)).trans
        (by simpa using (gap_lt_one (a+b)).le)

theorem gap_insert_list {δ : ℝ} (d : 0 < δ) (p q : List ℝ) (x : ℝ)
    (hs : (p ++ x :: q).Pairwise (fun a b => δ ≤ b-a)) (hne : p ++ q ≠ []) :
    gap δ ^ 3 ≤ gaps (p ++ x :: q) - gaps (p ++ q) ∧
      gaps (p ++ x :: q) - gaps (p ++ q) ≤ 1 := by
  induction p with
  | nil =>
    cases q with
    | nil => simp at hne
    | cons b q =>
      have hb := (List.pairwise_cons.mp hs).1 b (by simp)
      simpa [gaps] using gap_bounds d hb
  | cons a p ih =>
    cases p with
    | nil =>
      have ha := (List.pairwise_cons.mp hs).1 x (by simp)
      cases q with
      | nil => simpa [gaps] using gap_bounds d ha
      | cons b q =>
        have hb := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 b (by simp)
        have h := inner_bounds d ha hb
        dsimp [gaps] at *
        rw [show x-a+(b-x)=b-a by ring] at h
        constructor <;> linarith [h.1,h.2]
    | cons b t =>
      have h := ih (List.pairwise_cons.mp hs).2 (by simp)
      simpa [gaps, add_sub_add_left_eq_sub] using h

theorem insertion {T : Set ℝ} {δ : ℝ} (d : 0<δ) (sep : Separated T δ)
    {s : Finset ℝ} (ss : ↑s ⊆ T) (sn : s.Nonempty) {x : ℝ} (xt : x∈T) (xs : x∉s) :
    gap δ ^ 3 ≤ magnitude (insert x s) - magnitude s ∧ magnitude (insert x s) - magnitude s ≤ 1 := by
  let l := (insert x s).sort
  have lx : x∈l := by simp [l]
  obtain ⟨p,q,h⟩ := List.append_of_mem lx
  have prod : (p++x::q).toFinset = insert x s := by rw [←h]; simp [l]
  have sorted : (p++x::q).Pairwise (· < ·) := by rw [←h]; exact (insert x s).sortedLT_sort.pairwise
  have sub : p++q <+ p++x::q := (List.Sublist.cons x (List.Sublist.refl q)).append_left p
  have old : (p++q).toFinset = s := by
    ext z
    have neq : x ∉ p++q := by
      have nod := sorted.imp (fun h => ne_of_lt h)
      intro hm
      rcases List.mem_append.mp hm with hp|hq
      · exact (List.nodup_append.mp nod).2.2 x hp x (by simp) rfl
      · exact (List.nodup_cons.mp (List.nodup_append.mp nod).2.1).1 hq
    have all : z∈p++x::q ↔ z=x ∨ z∈s := by
      rw [←List.mem_toFinset,prod]; simp
    by_cases e : z=x
    · subst z; exact iff_of_false (fun h => neq (List.mem_toFinset.mp h)) xs
    · simpa [List.mem_append, e, or_assoc] using all
  have verts : ∀ z∈p++x::q, z∈T := by
    intro z hz
    have hz' : z∈insert x s := by rw [←prod]; exact List.mem_toFinset.mpr hz
    rcases Finset.mem_insert.mp hz' with rfl|h
    · exact xt
    · exact ss h
  have sep' : (p++x::q).Pairwise (fun a b => δ ≤ b-a) := by
    apply sorted.imp_of_mem
    intro a b ha hb hab
    simpa [abs_of_nonneg (sub_nonneg.mpr hab.le)] using sep b (verts _ hb) a (verts _ ha) hab.ne'
  have ne : p++q ≠ [] := by
    intro z
    rw [z] at old
    exact sn.ne_empty old.symm
  rw [←prod,←old,magnitude_list sorted (by simp),magnitude_list (sorted.sublist sub) ne]
  simpa only [add_sub_add_left_eq_sub] using gap_insert_list d p q x sep' ne

end LineMagnitude
end

section
namespace LineMagnitude

def kernel (x y : ℝ) := Real.exp (-|x-y|)

theorem kernel_swap (x y : ℝ) : kernel x y = kernel y x := by simp [kernel,abs_sub_comm]

@[simp] theorem kernel_self (x : ℝ) : kernel x x = 1 := by simp [kernel]

theorem kernel_chain {a b x : ℝ} (ab : a ≤ b) (bx : b ≤ x) :
    kernel a x = Real.exp (-(b-a)) * kernel b x := by
  rw [kernel,kernel,abs_of_nonpos (by linarith : a-x ≤ 0),abs_of_nonpos (by linarith : b-x ≤ 0),
    ←Real.exp_add]
  congr 1
  ring

def atoms : List ℝ → List (ℝ × ℝ)
  | [] => []
  | [x] => [(x,1)]
  | a::b::l =>
    let q := Real.exp (-(b-a))
    (a,(1+q)⁻¹)::(b,-q*(1+q)⁻¹)::atoms (b::l)

def mass : List (ℝ × ℝ) → ℝ
  | [] => 0
  | p::ps => p.2 + mass ps

def potential (x : ℝ) : List (ℝ × ℝ) → ℝ
  | [] => 0
  | p::ps => kernel x p.1 * p.2 + potential x ps

theorem atoms_mem : ∀ (l : List ℝ) (z : ℝ × ℝ), z ∈ atoms l → z.1∈l
  | [], _, h => by simp [atoms] at h
  | [a], z, h => by simpa [atoms] using congrArg Prod.fst (List.mem_singleton.mp h)
  | a::b::l, z, h => by
    rcases List.mem_cons.mp h with rfl|h
    · simp
    rcases List.mem_cons.mp h with rfl|h
    · simp
    exact List.mem_cons_of_mem a (atoms_mem _ _ h)

theorem mass_atoms : ∀ a (l : List ℝ), mass (atoms (a::l)) = 1+gaps (a::l)
  | a, [] => by simp [atoms,mass,gaps]
  | a, b::l => by
    simp only [atoms,mass,gaps,mass_atoms b l,gap,div_eq_mul_inv]
    ring

theorem potential_left {a b : ℝ} (ab : a ≤ b) (w : List (ℝ × ℝ)) (hs : ∀ z∈w,b ≤ z.1) :
    potential a w = Real.exp (-(b-a)) * potential b w := by
  induction w with
  | nil => simp [potential]
  | cons z w ih =>
    simp only [potential,kernel_chain ab (hs z (by simp)),ih (fun t h => hs t (by simp [h]))]
    ring

theorem unit_potential : ∀ a (l : List ℝ), (a::l).Pairwise (· < ·) →
    ∀ x∈a::l, potential x (atoms (a::l)) = 1
  | a, [], _, x, hx => by simpa [List.mem_singleton.mp hx,atoms,potential]
  | a, b::l, sorted, x, hx => by
    have ab := (List.pairwise_cons.mp sorted).1 b (by simp)
    have tail := (List.pairwise_cons.mp sorted).2
    have ge (z : ℝ) (hz : z∈b::l) : b ≤ z := by
      rcases List.mem_cons.mp hz with rfl|h
      · rfl
      · exact ((List.pairwise_cons.mp tail).1 z h).le
    let q := Real.exp (-(b-a))
    have pos : 0 < 1+q := by dsimp [q]; positivity
    rcases List.mem_cons.mp hx with rfl|hx
    · have prev := potential_left ab.le (atoms (b::l)) (fun z h => ge _ (atoms_mem _ _ h))
      rw [unit_potential b l tail b (by simp)] at prev
      have edge : kernel x b = q := by simpa [q] using (kernel_chain ab.le (le_refl b))
      change kernel x x * (1+q)⁻¹ + (kernel x b * (-q*(1+q)⁻¹) + potential x (atoms (b::l)))=1
      rw [kernel_self,edge,prev]
      change 1 * (1+q)⁻¹ + (q * (-q*(1+q)⁻¹) + q*1)=1
      field_simp
      ring
    · have factor : kernel x a = q * kernel x b := by
        rw [kernel_swap x a,kernel_swap x b]
        exact kernel_chain ab.le (ge x hx)
      change kernel x a * (1+q)⁻¹ + (kernel x b * (-q*(1+q)⁻¹) + potential x (atoms (b::l)))=1
      rw [unit_potential _ _ tail _ hx,factor]
      ring

/-- Weights carried at a site, adding together repeated contributions. -/
def weightAt (x : ℝ) : List (ℝ × ℝ) → ℝ
  | [] => 0
  | p::ps => (if x=p.1 then p.2 else 0) + weightAt x ps

theorem sum_atoms (s : Finset ℝ) (v : ℝ → ℝ) (l : List (ℝ × ℝ)) (hs : ∀ z∈l,z.1∈s) :
    ∑ x∈s,v x * weightAt x l = (l.map fun p => v p.1 * p.2).sum := by
  induction l with
  | nil => simp [weightAt]
  | cons p l ih =>
    simp only [weightAt,mul_add,Finset.sum_add_distrib,List.map_cons,List.sum_cons]
    rw [ih (fun z h => hs z (by simp [h]))]
    congr 1
    simp_rw [mul_ite,mul_zero]
    simp [hs p (by simp)]

theorem mass_map (l : List (ℝ × ℝ)) : (l.map Prod.snd).sum=mass l := by
  induction l <;> simp_all [mass]

theorem potential_map (x : ℝ) (l : List (ℝ × ℝ)) :
    (l.map fun p => kernel x p.1 * p.2).sum=potential x l := by
  induction l <;> simp_all [potential]

def Weighting (s : Finset ℝ) (w : ℝ → ℝ) := ∀ y∈s, ∑ x∈s, kernel y x*w x=1

theorem weighting_exists (s : Finset ℝ) (sn : s.Nonempty) :
    ∃ w, Weighting s w ∧ ∑ x∈s,w x = magnitude s := by
  let l := s.sort
  have mem (z : ℝ × ℝ) (h : z∈atoms l) : z.1 ∈ s := by simpa [l] using atoms_mem l z h
  obtain ⟨a,t,eq⟩ : ∃ a t,l=a::t := by cases h : l with
    | nil => have := congrArg List.toFinset h; simp [l] at this; exact (sn.ne_empty this).elim
    | cons a t => exact ⟨a,t,rfl⟩
  refine ⟨fun x => weightAt x (atoms l), ?_, ?_⟩
  · intro y ys
    rw [sum_atoms _ _ _ mem,potential_map,eq]
    apply unit_potential
    · rw [←eq]; exact s.sortedLT_sort.pairwise
    · rw [←eq]; simpa [l] using ys
  · have h := sum_atoms s (fun _ => 1) (atoms l) mem
    simp only [one_mul] at h
    rw [h,mass_map,eq,mass_atoms,magnitude,if_neg sn.ne_empty]
    rw [←eq]

theorem magnitude_weighting {s : Finset ℝ} (sn : s.Nonempty) {w : ℝ → ℝ} (h : Weighting s w) :
    ∑ x∈s,w x = magnitude s := by
  obtain ⟨v,hv,ht⟩ := weighting_exists s sn
  rw [←ht]
  calc
    _ = ∑ x∈s, ∑ y∈s, (kernel x y*v y)*w x := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [←Finset.sum_mul,hv x hx,one_mul]
    _ = ∑ y∈s, ∑ x∈s, (kernel y x*w x)*v y := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro x _
      rw [kernel_swap]
      ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [←Finset.sum_mul,h y hy,one_mul]

end LineMagnitude
end

section
namespace LineMagnitude
open Finset Metric

/-- All compact subsets of a uniformly separated line set are finite.
The estimate here uses the usual Hausdorff metric on these finite subsets. -/
def GlobalLipschitz (T : Set ℝ) := ∃ L : ℝ, 0 ≤ L ∧
  ∀ s t : Finset ℝ, ↑s ⊆ T → ↑t ⊆ T → s.Nonempty → t.Nonempty →
    |magnitude s - magnitude t| ≤ L * hausdorffDist (s : Set ℝ) t

def Neighbor (T : Set ℝ) (r x : ℝ) :=
  x∈T ∧ ∃ y∈T, y ≠ x ∧ dist x y ≤ r

/-- A linear bound on the number of nonisolated sites, including the
possibility of infinitely many such sites via their finite subsets. -/
def LinearNeighborCount (T : Set ℝ) := ∃ C : ℝ, 0 ≤ C ∧
    ∀ r : ℝ, 0 < r → ∀ s : Finset ℝ, (∀ x∈s, Neighbor T r x) → (s.card:ℝ) ≤ C*r

theorem union_growth {T : Set ℝ} {δ : ℝ} (d : 0 < δ) (sep : Separated T δ)
    (s : Finset ℝ) (sn : s.Nonempty) (st : ↑s ⊆ T) (h : Finset ℝ) (ht : ↑h ⊆ T) (hd : Disjoint h s) :
    gap δ ^ 3 * h.card ≤ magnitude (h∪s) - magnitude s ∧
    magnitude (h∪s) - magnitude s ≤ h.card := by
  induction h using Finset.induction_on with
  | empty => simp
  | @insert x h xh ih =>
    have xs := Finset.disjoint_left.mp hd (Finset.mem_insert_self x h)
    have ht' : (↑h : Set ℝ) ⊆ T := fun y hy => ht (Finset.mem_insert_of_mem hy)
    have prev := ih ht' (hd.mono_left (Finset.subset_insert _ _))
    have step := insertion d sep (s:=h∪s) (fun y hy => (Finset.mem_union.mp hy).elim (@ht' y) (@st y))
      (sn.mono Finset.subset_union_right) (ht (Finset.mem_insert_self ..)) (by simp [xh,xs])
    rw [Finset.insert_union,Finset.card_insert_of_notMem xh,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
    constructor <;> linarith [prev.1,prev.2,step.1,step.2]

theorem growth {T : Set ℝ} {δ : ℝ} (d : 0<δ) (sep : Separated T δ)
    {s t : Finset ℝ} (sn : s.Nonempty) (sub : s ⊆ t) (ht : ↑t ⊆ T) :
    gap δ ^ 3 * (t \ s).card ≤ magnitude t - magnitude s ∧ magnitude t - magnitude s ≤ (t \ s).card := by
  have h := union_growth d sep s sn (fun _ hx => ht (sub hx)) (t \ s)
    (fun _ hx => ht (Finset.mem_sdiff.mp hx).1) (Finset.disjoint_left.mpr (fun _ h => (Finset.mem_sdiff.mp h).2))
  simpa [Finset.sdiff_union_of_subset sub] using h

theorem cover_by_dist (s t : Finset ℝ) (sn : s.Nonempty) (tn : t.Nonempty) (x : ℝ) (xs : x∈s) :
    ∃ y∈t, dist x y ≤ hausdorffDist (s : Set ℝ) t := by
  obtain ⟨y,hy,e⟩ := t.finite_toSet.isCompact.exists_infDist_eq_dist tn x
  exact ⟨y,hy,e ▸ infDist_le_hausdorffDist_of_mem (s := (s : Set ℝ)) xs
    (hausdorffEDist_ne_top_of_nonempty_of_bounded sn tn s.finite_toSet.isBounded t.finite_toSet.isBounded)⟩

theorem lipschitz_of_count {T : Set ℝ} {δ : ℝ} (d : 0<δ) (sep : Separated T δ)
    (count : LinearNeighborCount T) : GlobalLipschitz T := by
  obtain ⟨C,cp,bound⟩ := count
  refine ⟨C,cp,?_⟩
  have side (s t : Finset ℝ) (st : ↑s ⊆ T) (tt : ↑t ⊆ T) (sn : s.Nonempty) (tn : t.Nonempty) :
      magnitude s - magnitude t ≤ C * hausdorffDist (s : Set ℝ) t := by
    let r := hausdorffDist (s : Set ℝ) t
    have ut : (↑(s∪t : Finset ℝ) : Set ℝ) ⊆ T := fun _ h => (Finset.mem_union.mp h).elim (fun h => st h) (fun h => tt h)
    have a := growth d sep sn (Finset.subset_union_left (s₂:=t)) ut
    have b := growth d sep tn (Finset.subset_union_right (s₁:=s)) ut
    have az : 0 ≤ gap δ ^ 3 * (((s∪t) \ s).card : ℝ) := by have := gap_pos d; positivity
    have nbr (x : ℝ) (hx : x∈(s∪t) \ t) : Neighbor T r x := by
      obtain ⟨hs,nt⟩ := Finset.mem_sdiff.mp hx
      have xs := (Finset.mem_union.mp hs).resolve_right nt
      obtain ⟨y,yt,yd⟩ := cover_by_dist s t sn tn x xs
      exact ⟨st xs,y,tt yt,fun e => nt (e ▸ yt),yd⟩
    have z : 0 ≤ r := hausdorffDist_nonneg
    have ub : (((s∪t) \ t).card:ℝ) ≤ C*r := by
      by_cases pos : 0<r
      · exact bound r pos _ nbr
      · have zr := le_antisymm (le_of_not_gt pos) z
        have empty : (s∪t) \ t = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro x hx
          obtain ⟨_,y,_,hne,hd⟩ := nbr x hx
          exact hne (dist_le_zero.mp (hd.trans zr.le)).symm
        simp [empty,zr]
    change magnitude s - magnitude t ≤ C*r
    linarith [a.1,b.2]
  intro s t st tt sn tn
  refine abs_le.mpr ⟨?_,side _ _ st tt sn tn⟩
  have rev := side _ _ tt st tn sn
  rw [hausdorffDist_comm] at rev
  linarith

def Covers (a u : Finset ℝ) (r : ℝ) := ∀ x ∈ u, ∃ y∈a, dist x y ≤ r

theorem cover_subset {a u : Finset ℝ} {r : ℝ} (ar : 0≤r) (sub : a⊆u) (cover : Covers a u r) :
    hausdorffDist (a : Set ℝ) u ≤ r :=
  hausdorffDist_le_of_mem_dist ar (fun x hx => ⟨x,sub hx, by simpa using ar⟩) cover

/-- The two sides of a maximal independent set both dominate all vertices
of the finite proximity graph when that graph has no isolated vertices. -/
theorem two_covers {u : Finset ℝ} {r : ℝ} (hr : 0≤r)
    (neighbors : ∀ x ∈ u, ∃ y∈u, y ≠ x ∧ dist x y ≤ r) :
    ∃ a ⊆ u, Covers a u r ∧ Covers (u \ a) u r := by
  classical
  let independent (a : Finset ℝ) := ∀ x∈a, ∀ y∈a, x≠y → r < dist x y
  let choices := u.powerset.filter independent
  have init : ∅∈choices := by simp [choices,independent]
  obtain ⟨a,ha,max⟩ := choices.exists_max_image Finset.card ⟨_,init⟩
  obtain ⟨as,ai⟩ := Finset.mem_filter.mp ha
  have au := Finset.mem_powerset.mp as
  refine ⟨a,au,?_,?_⟩
  · intro x hx
    by_cases xa : x∈a
    · exact ⟨x,xa,by simpa using hr⟩
    by_contra! bad
    have ind : independent (insert x a) := by
      intro v hv w hw vw
      rcases Finset.mem_insert.mp hv with e|hv2 <;> rcases Finset.mem_insert.mp hw with f|hw2
      · exact (vw (e.trans f.symm)).elim
      · simpa [e] using bad _ hw2
      · simpa [f,dist_comm] using bad _ hv2
      · exact ai _ hv2 _ hw2 vw
    have big := max _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx au),ind⟩)
    rw [Finset.card_insert_of_notMem xa] at big
    omega
  · intro x hx
    by_cases xa : x∈a
    · obtain ⟨y,yu,ne,yy⟩ := neighbors x hx
      exact ⟨y,Finset.mem_sdiff.mpr ⟨yu,fun ya => (ai _ xa _ ya ne.symm).not_ge yy⟩,yy⟩
    · exact ⟨x,Finset.mem_sdiff.mpr ⟨hx,xa⟩,by simpa using hr⟩

theorem count_of_lipschitz {T : Set ℝ} {δ : ℝ} (d : 0<δ) (sep : Separated T δ)
    (lip : GlobalLipschitz T) : LinearNeighborCount T := by
  classical
  obtain ⟨L,lp,hL⟩ := lip
  let c := gap δ ^ 3
  have cp : 0 < c := pow_pos (gap_pos d) _
  refine ⟨2*L/c,by positivity,?_⟩
  intro r rp s hs
  by_cases n : s.Nonempty
  · choose f hf using fun x : s => (hs _ x.property).2
    let extra := s.attach.image f
    let u := s ∪ extra
    have su : s ⊆ u := Finset.subset_union_left
    have un := n.mono su
    have ue (x : ℝ) (hx : x∈extra) : ∃ i : s, f i = x := by
      simpa [extra] using hx
    have ut : ↑u ⊆ T := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx|hx
      · exact (hs _ hx).1
      · obtain ⟨i,rfl⟩ := ue _ hx
        exact (hf i).1
    have fi (i : s) : f i ∈ u := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_attach ..,rfl⟩)
    have sites (x : ℝ) (hx : x∈u) : ∃ y∈u,y≠x ∧ dist x y ≤ r := by
      rcases Finset.mem_union.mp hx with hx|hx
      · let i : s := ⟨x,hx⟩
        exact ⟨f i,fi i,(hf i).2⟩
      · obtain ⟨i,rfl⟩ := ue _ hx
        exact ⟨i,su i.property,(hf i).2.1.symm,by simpa [dist_comm] using (hf i).2.2⟩
    obtain ⟨a,au,first,second⟩ := two_covers rp.le sites
    have each (v : Finset ℝ) (vu : v⊆u) (vc : Covers v u r) : c*((u \ v).card:ℝ) ≤ L*r := by
      obtain ⟨x,hx⟩ := un
      obtain ⟨y,hy,_⟩ := vc x hx
      have vn : v.Nonempty := ⟨y,hy⟩
      have h := hL v u (fun x hx => ut (vu hx)) ut vn ⟨x,hx⟩
      have ub := mul_le_mul_of_nonneg_left (cover_subset rp.le vu vc) lp
      have low := (growth d sep vn vu ut).1
      have abs := (abs_le.mp (h.trans ub)).1
      change gap δ ^ 3 * _ ≤ _
      linarith
    have one := each a au first
    have two := each (u \ a) Finset.sdiff_subset second
    rw [Finset.sdiff_sdiff_eq_self au] at two
    have card : ((u \ a).card : ℝ) + a.card = u.card := by exact_mod_cast Finset.card_sdiff_add_card_eq_card au
    have su' : (s.card:ℝ) ≤ u.card := by exact_mod_cast Finset.card_le_card su
    rw [div_mul_eq_mul_div,le_div_iff₀ cp]
    nlinarith [mul_le_mul_of_nonneg_left su' cp.le,congrArg (c*·) card]
  · simp [Finset.not_nonempty_iff_eq_empty.mp n,show 0≤2*L/c*r by positivity]

theorem neighbor_criterion {T : Set ℝ} {δ : ℝ} (d : 0 < δ) (sep : Separated T δ) :
    GlobalLipschitz T ↔ LinearNeighborCount T :=
  ⟨count_of_lipschitz d sep,lipschitz_of_count d sep⟩

end LineMagnitude
end

section
namespace LineMagnitude

def linearSum (w : ℝ → ℝ) (l : List ℝ) (f : ℝ → ℝ) : ℝ := (l.map (fun x => w x * f x)).sum

theorem sum_add_scaled (w f g : ℝ → ℝ) (l : List ℝ) (a : ℝ) :
    linearSum w l (fun x => a * f x + g x) = a*linearSum w l f + linearSum w l g := by
  induction l with
  | nil => simp [linearSum]
  | cons x l ih =>
    change w x * (a*f x+g x) + linearSum w l _ = a*(w x*f x+linearSum w l f)+(w x*g x+linearSum w l g)
    rw [ih]
    ring

def rowSum (w : ℝ → ℝ) (l : List ℝ) (x : ℝ) := linearSum w l (kernel x)
def energy (w : ℝ → ℝ) (l : List ℝ) := linearSum w l (rowSum w l)

theorem row_cons (w : ℝ → ℝ) (x a : ℝ) (l : List ℝ) :
    rowSum w (a::l) x = w a * kernel a x + rowSum w l x := by
  change w a * kernel x a + rowSum w l x = _
  rw [kernel_swap x a]

theorem energy_cons (w : ℝ → ℝ) (a : ℝ) (l : List ℝ) :
    energy w (a::l) = (w a)^2 + 2*w a*rowSum w l a + energy w l := by
  change w a * rowSum w (a::l) a + linearSum w l (rowSum w (a::l)) = _
  rw [show rowSum w (a::l) = fun x => w a * kernel a x + rowSum w l x from funext (fun x => row_cons w x a l)]
  simp only [kernel_self,mul_one,sum_add_scaled]
  change w a * (w a + rowSum w l a) + (w a * rowSum w l a + energy w l) = _
  ring

theorem row_left {a b : ℝ} (ab : a ≤ b) (l : List ℝ) (w : ℝ → ℝ) (ge : ∀ y∈l,b ≤ y) :
    rowSum w l a = Real.exp (-(b-a))*rowSum w l b := by
  induction l with
  | nil => simp [rowSum,linearSum]
  | cons x l ih =>
    change w x * kernel a x + rowSum w l a = _ * (w x * kernel b x + rowSum w l b)
    rw [kernel_chain ab (ge x (by simp)),ih (fun y hy => ge _ (by simp [hy]))]
    ring

theorem energy_bound (w : ℝ → ℝ) : ∀ a l, (a::l).Pairwise (· < ·) →
    (rowSum w (a::l) a)^2 ≤ energy w (a::l) ∧
    (energy w (a::l)=0 → ∀ x∈a::l,w x=0)
  | a, [], _ => by
    simp [energy,rowSum,linearSum,kernel_self,pow_two]
  | a, b::l, h => by
    have ab := (List.pairwise_cons.mp h).1 b (by simp)
    have tail := (List.pairwise_cons.mp h).2
    have ih := energy_bound w b l tail
    let q := Real.exp (-(b-a))
    let u := rowSum w (b::l) b
    have qp : 0<q := Real.exp_pos _
    have q1 : q<1 := Real.exp_lt_one_iff.mpr (by linarith)
    have rel : rowSum w (b::l) a = q*u := by
      apply row_left ab.le
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · rfl
      · exact ((List.pairwise_cons.mp tail).1 _ hy).le
    have formula : energy w (a::b::l) = (w a+q*u)^2 + (1-q^2)*u^2 + (energy w (b::l) - u^2) := by
      rw [energy_cons,rel]
      ring
    have p : 0<1-q^2 := by nlinarith [mul_pos (sub_pos.mpr q1) (show 0<1+q by positivity)]
    have z := mul_nonneg p.le (sq_nonneg u)
    have old : u^2 ≤ energy w (b::l) := ih.1
    have eq : rowSum w (a::b::l) a=w a+q*u := by rw [row_cons,kernel_self,mul_one,rel]
    constructor
    · rw [formula,eq]; linarith
    · intro e
      rw [formula] at e
      have h1 : (w a+q*u)^2=0 := by linarith [sq_nonneg (w a+q*u)]
      have h2 : (1-q^2)*u^2=0 := by linarith [sq_nonneg (w a+q*u)]
      have hu : u=0 := by simpa [p.ne'] using h2
      have ha : w a = 0 := by simpa [hu] using h1
      have hz : energy w (b::l)=0 := by simpa [hu,ha] using e
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ha
      · exact ih.2 hz x hx

/-- Strict positive definiteness of the similarity kernel on every finite subset of the line. -/
theorem kernel_positive (s : Finset ℝ) (w : ℝ → ℝ) (nz : ∃ x∈s,w x≠0) :
    0 < ∑ x∈s,w x * ∑ y∈s, kernel x y * w y := by
  have reindex (f : ℝ → ℝ) : (s.sort.map f).sum = ∑ x∈s,f x := by
    simpa only [Finset.sort_toFinset] using (List.sum_toFinset f (s.sort_nodup (· ≤ ·))).symm
  have row (x : ℝ) : rowSum w s.sort x = ∑ y∈s,kernel x y*w y := by
    simpa [rowSum,linearSum,mul_comm] using reindex (fun y => w y * kernel x y)
  have big : energy w s.sort = ∑ x∈s,w x * ∑ y∈s,kernel x y*w y := by
    unfold energy linearSum
    rw [reindex]
    simp_rw [row]
  obtain ⟨x,hx,nx⟩ := nz
  rw [←big]
  cases e : s.sort with
  | nil => have hmem : x∈s.sort := by simpa using hx
           simp [e] at hmem
  | cons a l =>
    have h := energy_bound w a l (e ▸ s.sortedLT_sort.pairwise)
    have nn := (sq_nonneg _).trans h.1
    apply lt_of_le_of_ne nn
    intro z
    have mem : x∈a::l := by rw [←e]; simpa using hx
    exact nx (h.2 z.symm _ mem)

end LineMagnitude
end

section
namespace LineMagnitude
open Metric

theorem compact_finite {T K : Set ℝ} {δ : ℝ} (d : 0<δ) (sep : Separated T δ)
    (kt : K ⊆ T) (kc : IsCompact K) : K.Finite := by
  obtain ⟨s,sk,sf,net⟩ := finite_approx_of_totallyBounded kc.totallyBounded δ d
  apply sf.subset
  intro x hx
  have h := net hx
  simp only [Set.mem_iUnion] at h
  obtain ⟨y,hy,hd⟩ := h
  have eq : x=y := by
    by_contra ne
    exact (not_lt.mpr (sep x (kt hx) y (kt (sk hy)) ne)) (by simpa [Metric.mem_ball,Real.dist_eq] using hd)
  exact eq ▸ hy

/-- The compact-set statement, with the value of the kernel magnitude on K
specified by a finite presentation of precisely the same point set. -/
theorem compact_criterion {T : Set ℝ} {δ : ℝ} (d : 0<δ) (sep : Separated T δ) :
    (∃ L : ℝ, 0≤L ∧ ∀ K H : Set ℝ, K ⊆ T → H ⊆ T → IsCompact K → IsCompact H →
      K.Nonempty → H.Nonempty → ∃ s t : Finset ℝ, ↑s=K ∧ ↑t=H ∧
      |magnitude s - magnitude t| ≤ L * hausdorffDist K H) ↔ LinearNeighborCount T := by
  rw [←neighbor_criterion d sep]
  constructor
  · rintro ⟨L,hL,h⟩
    refine ⟨L,hL,?_⟩
    intro s t st tt sn tn
    obtain ⟨a,b,ha,hb,ab⟩ := h s t st tt s.finite_toSet.isCompact t.finite_toSet.isCompact sn tn
    simpa only [Finset.coe_injective ha,Finset.coe_injective hb] using ab
  · rintro ⟨L,hL,h⟩
    refine ⟨L,hL,?_⟩
    intro K H KT HT KC HC KN HN
    let s := (compact_finite d sep KT KC).toFinset
    let t := (compact_finite d sep HT HC).toFinset
    have es : (s : Set ℝ) = K := Set.Finite.coe_toFinset _
    have et : (t : Set ℝ) = H := Set.Finite.coe_toFinset _
    refine ⟨s,t,es,et,?_⟩
    have hs : (s: Set ℝ).Nonempty := es ▸ KN
    have ht : (t: Set ℝ).Nonempty := et ▸ HN
    simpa [es,et] using h s t (es ▸ KT) (et ▸ HT) hs ht

def powers : Set ℝ := Set.range (fun n : ℕ => (2:ℝ)^n)

theorem dyadic_step {n m : ℕ} (nm : n<m) : 2*(2:ℝ)^n ≤ 2^m := by
  simpa [pow_succ,mul_comm] using (pow_le_pow_right₀ (show 1≤(2:ℝ) by norm_num) (Nat.succ_le_of_lt nm))

theorem powers_separated : Separated powers 1 := by
  rintro _ ⟨n,rfl⟩ _ ⟨m,rfl⟩ ne
  rcases lt_trichotomy n m with lt|eq|gt
  · have a := dyadic_step lt
    have b := one_le_pow₀ (show 1≤(2:ℝ) by norm_num) (n:=n)
    exact le_trans (by linarith : (1:ℝ) ≤ -((2:ℝ)^n-2^m)) (neg_le_abs _)
  · exact (ne (congrArg ((2:ℝ)^·) eq)).elim
  · have a := dyadic_step gt
    have b := one_le_pow₀ (show 1≤(2:ℝ) by norm_num) (n:=m)
    exact le_trans (by linarith : (1:ℝ) ≤ (2:ℝ)^n-2^m) (le_abs_self _)

theorem index_le_pow (n : ℕ) : (n:ℝ)+1 ≤ (2:ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ]
    linarith [one_le_pow₀ (show 1≤(2:ℝ) by norm_num) (n:=n)]

theorem powers_count : LinearNeighborCount powers := by
  refine ⟨2,by norm_num,?_⟩
  intro r hr s hs
  let f (i : ℕ) := (2:ℝ)^i
  have small : s ⊆ (Finset.range ⌊2*r⌋₊).image f := by
    intro x hx
    obtain ⟨⟨n,rfl⟩,y,⟨m,rfl⟩,ne,hd⟩ := hs x hx
    rw [Real.dist_eq] at hd
    have bound : (2:ℝ)^n ≤ 2*r := by
      rcases lt_trichotomy n m with lt|eq|gt
      · have := dyadic_step lt
        linarith [(neg_le_abs ((2:ℝ)^n-2^m)).trans hd]
      · exact (ne (congrArg ((2:ℝ)^·) eq.symm)).elim
      · have := dyadic_step gt
        linarith [(le_abs_self ((2:ℝ)^n-2^m)).trans hd]
    have index : n+1 ≤ ⌊2*r⌋₊ := Nat.le_floor (by simpa using (index_le_pow n).trans bound)
    exact Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr index,rfl⟩
  have card := (Finset.card_le_card small).trans Finset.card_image_le
  rw [Finset.card_range] at card
  exact (Nat.cast_le.mpr card).trans (Nat.floor_le (by positivity))

theorem powers_unbounded : ¬ BddAbove powers := by
  rintro ⟨z,hz⟩
  obtain ⟨n,hn⟩ := exists_nat_gt z
  have upper := hz (show (2:ℝ)^n∈powers from ⟨n,rfl⟩)
  linarith [index_le_pow n]

/-- Every bounded-above part of the dyadic example is finite; in particular
its closed metric balls are compact. -/
theorem powers_bounded_finite {K : Set ℝ} (kt : K ⊆ powers) (hb : BddAbove K) : K.Finite := by
  obtain ⟨z,hz⟩ := hb
  let f (n : ℕ) := (2:ℝ)^n
  apply ((Finset.range ⌊z⌋₊).image f).finite_toSet.subset
  intro x hx
  obtain ⟨n,rfl⟩ := kt hx
  have index : n+1 ≤ ⌊z⌋₊ := Nat.le_floor (by simpa using (index_le_pow n).trans (hz hx))
  exact Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr index,rfl⟩

theorem powers_closed_balls (x r : ℝ) : IsCompact (powers ∩ Metric.closedBall x r) := by
  apply Set.Finite.isCompact
  apply powers_bounded_finite Set.inter_subset_left
  refine ⟨x+r,?_⟩
  intro y hy
  have h := hy.2
  rw [Metric.mem_closedBall,Real.dist_eq] at h
  linarith [(le_abs_self (y-x)).trans h]

/-- The original necessity implication fails on the unbounded powers of two.
Every nonempty compact subset is finite and has a kernel weighting,
and their magnitudes have one global Hausdorff Lipschitz constant. -/
theorem unbounded_counterexample :
    ¬BddAbove powers ∧ Separated powers 1 ∧ GlobalLipschitz powers ∧
    (∀ x r : ℝ, IsCompact (powers ∩ Metric.closedBall x r)) ∧
    (∀ K ⊆ powers, IsCompact K → K.Finite) ∧
    (∀ s : Finset ℝ, ↑s ⊆ powers → s.Nonempty →
      ∃ w, Weighting s w ∧ ∑ x∈s,w x=magnitude s) :=
  ⟨powers_unbounded,powers_separated,lipschitz_of_count zero_lt_one powers_separated powers_count,
    powers_closed_balls,fun _ kt kc => compact_finite zero_lt_one powers_separated kt kc,fun s _ sn => weighting_exists s sn⟩

end LineMagnitude
end
