module
public import SolvedProblems.WitsenhausenTrees
public import SolvedProblems.WitsenhausenExact

/-! Exhaustive rational search, from positive rational inputs to certified controllers. -/
@[expose] public section
namespace Witsenhausen.Score.Exact
open Polynomial
open Grid Set

variable {B n : ℕ} {l s : ℚ}

def retained (B n : ℕ) : List Pieces :=
  ((vectors B n (D B n + 1)).flatMap fun P =>
    (List.range (M B n + 1)).flatMap fun k =>
      trees B n P k k 0 (-1) 1).filter (Pieces.validQ B n)

theorem retained_complete (hr : 0 < radius B n) : Complete B n (retained B n) := by
  constructor
  · intro p hp
    obtain ⟨hp,hv⟩ := List.mem_filter.mp hp
    obtain ⟨P,hP,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨k,hk,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨a,ha,he⟩ := vectors_sound hP
    have hx := cut_grid (mesh B n) (-1)
    have hy := cut_grid (mesh B n) 1
    rw [(endpoints B n).1] at hx
    rw [(endpoints B n).2] at hy
    obtain ⟨ho,A,hw,ea⟩ := trees_sound hr (by simpa using hx) (by simpa using hy) hp
    simp only [Rat.cast_neg,Rat.cast_one,mul_neg_one,mul_one] at ho hw
    rw [he] at hw
    exact ⟨ho,a,ha,k,Nat.le_of_lt_succ (List.mem_range.mp hk),A,hw,ea,
      (Pieces.validQ_iff B n ho).mp hv⟩
  intro A h
  obtain ⟨a,ha,k,hk,U,hw,rfl,hm,hb⟩ := h
  obtain ⟨P,hP,he⟩ := vectors_complete ha (D B n + 1)
  rw [←he] at hw
  obtain ⟨p,hp,ep⟩ := trees_complete (x := -1) (y := 1) hr hw le_rfl le_rfl
    (le_refl k) (by simp) (by simp)
  have hx := (shape hw).2.1
  have hy := (shape hw).2.2.1
  have ho := (trees_sound hr (by simpa using hx) (by simpa using hy) hp).1
  simp only [Rat.cast_neg,Rat.cast_one,mul_neg_one,mul_one] at ho
  refine ⟨p,List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨P,hP,List.mem_flatMap.mpr
    ⟨k,List.mem_range.mpr (Nat.lt_succ_of_le hk),hp⟩⟩,?_⟩,ep⟩
  rw [Pieces.validQ_iff B n ho,ep]
  exact ⟨hm,hb⟩

theorem retained_nonempty {lam σ : ℝ} (box : ParameterBox lam σ B) (n : ℕ) :
    retained B n ≠ [] := by
  have hr : 0 < radius B n := by linarith [(radius_large box (radius_bounds box n).1).1]
  obtain ⟨d⟩ := catalogue_exists B
  obtain ⟨i,hi,_⟩ := d.cover box n
  obtain ⟨q,hq,_⟩ := (retained_complete hr).2 _ ((d.exact_list n _).mpr ⟨i,hi,rfl⟩)
  exact List.ne_nil_of_mem hq

def solve (B n : ℕ) (l s : ℚ) : Pieces × ℚ :=
  match retained B n with
  | [] => (.leaf [],0)
  | a::bs => searchQ B n l s a bs

theorem solve_correct (box : ParameterBox (l:ℝ) (s:ℝ) B) {p : ℕ} (hp : p ≤ (n+1)^2) :
    let y := solve B n l s
    let c := normalization B n
    Certified l s B n p y.2 c y.1.read ∧
    (∀ t : ℚ, ∀ k : ℕ, |(encoderQ B n y.1 t k:ℝ) - encode (radius B n) y.1.read t| ≤
      radius B n*(1/2:ℝ)^k) ∧
    (∀ z : ℚ, (decoderQ B n c y.1 z:ℝ) = finiteDecoder B n c y.1.read z) := by
  have hr : 0 < radius B n := by linarith [(radius_large box (radius_bounds box n).1).1]
  unfold solve
  cases e : retained B n with
  | nil => exact (retained_nonempty box n e).elim
  | cons a bs => exact (rational_output box hp).2 a bs (e ▸ retained_complete hr)

def boxQ (l s : ℚ) : ℕ :=
  ⌈max 2 (max (max l l⁻¹) (max s s⁻¹))⌉₊

theorem boxQ_spec (hl : 0 < l) (hs : 0 < s) :
    ParameterBox (l:ℝ) (s:ℝ) (boxQ l s) := by
  have h : max 2 (max (max l l⁻¹) (max s s⁻¹)) ≤ (boxQ l s : ℚ) := Nat.le_ceil _
  simp only [max_le_iff] at h
  obtain ⟨hb,⟨h₁,h₂⟩,h₃,h₄⟩ := h
  have hb' : 0 < (boxQ l s:ℚ) := by linarith
  have el := inv_le_inv₀ hb' (inv_pos.mpr hl) |>.mpr h₂
  have es := inv_le_inv₀ hb' (inv_pos.mpr hs) |>.mpr h₄
  rw [inv_inv] at el es
  exact ⟨by exact_mod_cast hb,by simpa using (Rat.cast_le (K := ℝ)).mpr el,by exact_mod_cast h₁,
    by simpa using (Rat.cast_le (K := ℝ)).mpr es,by exact_mod_cast h₃⟩

/-- Lean counts from zero. For positive precision the paper's level is ⌈√p⌉. -/
def levelQ (p : ℕ) := Nat.sqrt (p-1)

theorem levelQ_upper (p : ℕ) : p ≤ (levelQ p+1)^2 := by
  rw [levelQ,pow_two]
  have : p-1 < ((p-1).sqrt+1)*((p-1).sqrt+1) := Nat.lt_succ_sqrt (p-1)
  omega

theorem levelQ_lower {p : ℕ} (hp : 0 < p) : levelQ p ^ 2 < p := by
  rw [levelQ,pow_two]
  have := Nat.sqrt_le (p-1)
  omega

/-- Only the two rational parameters and the requested precision are inputs. -/
def optimize (l s : ℚ) (p : ℕ) := solve (boxQ l s) (levelQ p) l s

theorem optimize_correct (hl : 0 < l) (hs : 0 < s) (p : ℕ) :
    let B := boxQ l s
    let n := levelQ p
    let y := optimize l s p
    let c := normalization B n
    Certified l s B n p y.2 c y.1.read ∧
    (∀ t : ℚ, ∀ k : ℕ, |(encoderQ B n y.1 t k:ℝ) - encode (radius B n) y.1.read t| ≤
      radius B n*(1/2:ℝ)^k) ∧
    (∀ z : ℚ, (decoderQ B n c y.1 z:ℝ) = finiteDecoder B n c y.1.read z) := by
  exact solve_correct (boxQ_spec hl hs) (levelQ_upper p)

end Witsenhausen.Score.Exact
