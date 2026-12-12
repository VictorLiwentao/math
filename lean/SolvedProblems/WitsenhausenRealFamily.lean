module
public import SolvedProblems.WitsenhausenRealize

/-! The real search space covers the original optimum without any extra hypothesis on optimal policies. -/
@[expose] public section
namespace Witsenhausen.Score.Search
open Grid Set
open MeasureTheory Filter Topology Metric
open scoped ENNReal

variable {lam σ : ℝ} {B n : ℕ}

def family (B n : ℕ) : Set (ℝ → ℝ) := {A | ∃ a ∈ templates B n, ∃ x,
  Template.Feasible B n x a ∧ Template.threshold B n x a = A}

theorem family_correct (box : ParameterBox lam σ B) (n : ℕ) :
    Family lam σ B n (family B n) := by
  constructor
  · rintro _ ⟨_,_,_,h,rfl⟩
    exact h.relaxed box
  obtain ⟨f,hf,hg,ho⟩ := exists_optimal box.lam_pos box.sigma
  obtain ⟨b,_,_,_,hb⟩ := optimal_representation box.lam_pos box.sigma hf.measurable hg ho
  obtain ⟨A,hA,he,a,ha,k,hk,C,hC,eq⟩ := optimal_word_sharp box hf.measurable hg ho hb n
  have hm := (relax hA).mono
  have hv := (threshold_transfer box hf.measurable hg ho hb n hm he).2.2
  refine ⟨A,?_,by linarith only [hv]⟩
  obtain ⟨_,_,_,_,_,_,_,_,hbound⟩ := hA
  have hr : 0 < radius B n := by linarith [(radius_large box (radius_bounds box n).1).1]
  have hsize (z : ℝ) (hz : z ∈ Icc (-1:ℝ) 1) : |C z| ≤ K B n := by
    have hw : z * radius B n ∈ window B n := by
      have h := mul_le_mul_of_nonneg_right hz.1 hr.le
      have h' := mul_le_mul_of_nonneg_right hz.2 hr.le
      simpa only [neg_one_mul,one_mul,window,mem_Icc] using And.intro h h'
    simpa only [eq,mul_div_cancel_right₀ _ hr.ne'] using (hbound _ hw).1
  obtain ⟨p,hp,hlen,u,hu,hs⟩ := realize hC hk le_rfl le_rfl hsize
  obtain ⟨w,hw,hh⟩ := pack ha hu hk
  obtain ⟨hmar,hev⟩ := hs w hh
  refine ⟨p,?_,w,⟨hlen.le.trans hk,hw,hmar⟩,?_⟩
  · have hpos := robust_count hC
    exact List.mem_flatMap.mpr ⟨k-1,List.mem_range.mpr (by omega),by
      rw [Nat.sub_add_cancel hpos]; exact hp⟩
  funext t
  rw [Template.threshold,hev,eq]

abbrev Test (B n : ℕ) := Template (dim B n) → ℚ → Box (dim B n) → Bool

def sublevel (r : Inputs lam σ B) (n : ℕ) (a : Template (dim B n)) (q : ℚ)
    (x : Fin (dim B n) → ℝ) : Prop :=
  Template.Feasible B n x a ∧
  score B n (r.l n) (r.s n) (r.c n) (Template.threshold B n x a) ≤ q

/-- This interface specifies the remaining real decision problem. -/
def Correct (r : Inputs lam σ B) (n : ℕ) (test : Test B n) :=
  ∀ a ∈ templates B n, ∀ q, Box.Decides (sublevel r n a q) (test a q)

def accepts (B n : ℕ) (test : Test B n) (q : ℚ) (a : Template (dim B n)) :=
  test a q (Box.initial B n (dim B n))

def check (B n : ℕ) (test : Test B n) (q : ℚ) :=
  (templates B n).any (accepts B n test q)

variable {r : Inputs lam σ B} {test : Test B n}

theorem decisions (ht : Correct r n test) : Decides r n (family B n) (check B n test) := by
  intro q
  rw [check,List.any_eq_true]
  constructor
  · rintro ⟨a,ha,e⟩
    obtain ⟨x,⟨hx,hs⟩,_⟩ := (ht a ha q _).mp e
    exact ⟨_,⟨a,ha,x,hx,rfl⟩,hs⟩
  rintro ⟨_,⟨a,ha,x,hx,rfl⟩,hs⟩
  exact ⟨a,ha,(ht a ha q _).mpr ⟨x,⟨hx,hs⟩,by
    simpa [Box.Inside,Box.initial,Exact.capQ_cast] using hx.bounded⟩⟩

end Witsenhausen.Score.Search
