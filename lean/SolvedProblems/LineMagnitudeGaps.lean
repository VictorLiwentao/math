module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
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
