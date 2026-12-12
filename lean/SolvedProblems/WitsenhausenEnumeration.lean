module
public import SolvedProblems.WitsenhausenValidity
public import SolvedProblems.WitsenhausenRegisters

/-! Finite enumeration of signed grid fields and all shared polynomials. -/
@[expose] public section
namespace Witsenhausen.Score.Exact
open Polynomial
open Grid Set
set_option warning.simp.varHead false in
attribute [local simp] Sound.literal Sound.sum Sound.prod val_sub val_div val_power val_total val_subst

variable {B n : ℕ} {u x : ℚ} {y : ℝ}

def unpackQ (B n i : ℕ) : ℚ := tauQ B n ^ 256 * ((i:ℚ) - 2^shiftBits B n)

def gridQ (B n : ℕ) (u : ℚ) : List ℚ :=
  ((List.range (2^bits B n)).map (unpackQ B n)).filter fun t => decide (|t| ≤ u)

theorem gridQ_sound (hx : x ∈ gridQ B n u) :
    OnGrid (mesh B n) (x:ℝ) ∧ |(x:ℝ)| ≤ (u:ℝ) := by
  obtain ⟨h,e⟩ := List.mem_filter.mp hx
  refine ⟨?_,by exact_mod_cast of_decide_eq_true e⟩
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  refine ⟨(i:ℤ)-2^shiftBits B n,?_⟩
  simp [unpackQ,mesh,tau]

theorem gridQ_complete (hg : OnGrid (mesh B n) y) (hy : |y| ≤ (u:ℝ))
    (hu : (u:ℝ) ≤ cap B n) : ∃ x ∈ gridQ B n u, (x:ℝ) = y := by
  obtain ⟨v,rfl⟩ := packed hg (hy.trans hu)
  have e : (unpackQ B n v.val : ℝ) = unpack B n v := by simp [unpackQ,unpack,mesh,tau]
  rw [← e] at hy
  refine ⟨_,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨v.val,List.mem_range.mpr v.isLt,rfl⟩,
    decide_eq_true ?_⟩,e⟩
  exact_mod_cast hy

def capQ (B n : ℕ) : ℚ := 2^(64*rNat B n^2)
theorem capQ_cast (B n : ℕ) : (capQ B n:ℝ) = cap B n := by simp [capQ,cap]

def vectors (B n : ℕ) : ℕ → List Uni
  | 0 => [[]]
  | k+1 => (gridQ B n (capQ B n)).flatMap fun z => (vectors B n k).map (z :: ·)

noncomputable def asFun (q : Uni) (x : ℝ) := val real x q

theorem realPoly_cons (k : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    realPoly (k+1) a x = a 0 + x * realPoly k (fun i => a (i+1)) x := by
  simp only [realPoly,Finset.sum_range_succ',Finset.mul_sum,pow_zero,mul_one,add_comm (a 0)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

theorem vectors_sound {k : ℕ} {q : Uni} (h : q ∈ vectors B n k) :
    ∃ a, Coefficients B n a ∧ asFun q = realPoly k a := by
  induction k generalizing q with
  | zero =>
    simp [vectors] at h
    subst q
    refine ⟨fun _ => 0,fun j => ⟨⟨0,by simp⟩,?_⟩,by ext; simp [asFun,val,realPoly]⟩
    rw [abs_zero]
    exact zero_le_one.trans (cap_one B n)
  | succ k ih =>
    rw [vectors,List.mem_flatMap] at h
    obtain ⟨z,hz,h⟩ := h
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
    obtain ⟨a,ha,e⟩ := ih hw
    let b : ℕ → ℝ := fun j => match j with
      | 0 => z
      | i+1 => a i
    refine ⟨b,?_,?_⟩
    · rintro (_|j)
      · obtain ⟨hg,hu⟩ := gridQ_sound hz
        rw [capQ_cast] at hu
        exact ⟨hg,hu⟩
      exact ha j
    funext t
    rw [realPoly_cons]
    change real z + t * asFun w t = _
    rw [e]
    rfl

theorem vectors_complete {a : ℕ → ℝ} (ha : Coefficients B n a) (k : ℕ) :
    ∃ q ∈ vectors B n k, asFun q = realPoly k a := by
  induction k generalizing a with
  | zero => exact ⟨[],by simp [vectors],by ext; simp [asFun,val,realPoly]⟩
  | succ k ih =>
    obtain ⟨q,hq,he⟩ := ih (a := fun i => a (i+1)) (fun i => ha (i+1))
    obtain ⟨z,hz,ez⟩ := gridQ_complete (u := capQ B n) (ha 0).1
      (by rw [capQ_cast]; exact (ha 0).2) (capQ_cast B n).le
    refine ⟨z::q,List.mem_flatMap.mpr ⟨z,hz,List.mem_map.mpr ⟨q,hq,rfl⟩⟩,?_⟩
    funext t
    rw [realPoly_cons]
    change (z:ℝ) + t * asFun q t = _
    rw [ez,he]

def choicesQ (B n : ℕ) (P : Uni) : List Uni :=
  P :: (gridQ B n (Kq B n)).map lit

theorem choicesQ_sound {P q : Uni} (h : q ∈ choicesQ B n P) :
    Allowed (asFun P) (mesh B n) (K B n) (asFun q) := by
  rcases List.mem_cons.mp h with rfl|h
  · exact .inl rfl
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  obtain ⟨hg,hk⟩ := gridQ_sound hx
  rw [Kq_cast] at hk
  exact .inr ⟨x,hg,hk,by ext; simp [asFun]⟩

theorem choicesQ_complete {P : Uni} {Q : ℝ → ℝ}
    (h : Allowed (asFun P) (mesh B n) (K B n) Q) :
    ∃ q ∈ choicesQ B n P, asFun q = Q := by
  rcases h with rfl|⟨c,hc,hk,rfl⟩
  · exact ⟨P,List.mem_cons_self,rfl⟩
  obtain ⟨x,hx,rfl⟩ := gridQ_complete (u := Kq B n) hc
    (by rwa [Kq_cast]) (by rw [Kq_cast]; exact cap_K _ _)
  exact ⟨lit x,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,hx,rfl⟩),by ext; simp [asFun]⟩

end Witsenhausen.Score.Exact
