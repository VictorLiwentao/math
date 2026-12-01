module
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace LensMedian.Remote
open Set MeasureTheory Metric
open scoped Topology
abbrev Circle := AddCircle (1:ℝ)
abbrev Tag (m : ℕ) := Option (Fin m×Bool)
abbrev RemoteGroup (m : ℕ) := ℕ×Tag m
inductive World (c : Bool) (m : ℕ)
  | clean : Circle→ World c m
  | far : RemoteGroup m → World c m
deriving DecidableEq
def L (n : ℕ) : ℝ := 10*(n:ℝ)+10
theorem L_ge (n : ℕ) : 10≤L n := by unfold L;linarith [Nat.cast_nonneg (α:=ℝ) n]
def td {m} (s t : Tag m) : ℝ := if s=t then 0 else if s=none ∨ t=none then 1 else 3/2
theorem td_sym {m} (s t : Tag m) : td s t=td t s := by unfold td;split_ifs <;> grind
theorem td_self {m} (t : Tag m) : td t t=0 := by simp [td]
theorem td_bd {m} (s t : Tag m) : 0≤td s t ∧ td s t≤2 := by unfold td;split_ifs <;> norm_num
theorem td_sep {m} {s t : Tag m} (h:s≠t) : 1≤td s t := by simp only [td,if_neg h];split <;> norm_num
theorem td_tri {m} (s t u : Tag m) : td s u≤td s t+td t u := by
  by_cases h:s=t
  · subst t;rw [td_self,zero_add]
  by_cases j:t=u
  · subst u;rw [td_self,add_zero]
  linarith [(td_bd s u).2,td_sep h,td_sep j]
def rd {m} (a b : RemoteGroup m) : ℝ := if a.1=b.1 then td a.2 b.2 else L a.1+L b.1-1
theorem rd_self {m} (a : RemoteGroup m) : rd a a=0 := by simp [rd,td_self]
theorem rd_sym {m} (a b : RemoteGroup m) : rd a b=rd b a := by unfold rd;split_ifs <;> first | exact td_sym _ _ | grind
theorem rd_nonneg {m} (a b : RemoteGroup m) : 0≤rd a b := by unfold rd;split <;> linarith [(td_bd a.2 b.2).1,L_ge a.1,L_ge b.1]
theorem rd_sep {m} (a b : RemoteGroup m) (h:rd a b=0) : a=b := by
  by_cases h₁:a.1=b.1
  · have h₂:a.2=b.2 := by by_contra hn;simp [rd,h₁] at h;linarith [td_sep hn]
    exact Prod.ext h₁ h₂
  · simp [rd,h₁] at h;linarith [L_ge a.1,L_ge b.1]
theorem rd_tri {m} (a b d : RemoteGroup m) : rd a d≤rd a b+rd b d := by
  unfold rd;split_ifs <;> first | exact td_tri _ _ _ | grind [L_ge a.1,L_ge b.1,L_ge d.1,td_bd a.2 b.2,td_bd b.2 d.2,td_bd a.2 d.2]
def offset {m} (c : Bool) (t : Tag m) (x : Circle) : ℝ :=
  match t with
  | none => -1/4
  | some (_,s) => if c then (if s then ‖x‖/8 else -‖x‖/8) else 0
theorem norm_bd (x : Circle) : ‖x‖≤1/2 := by simpa using AddCircle.norm_le_half_period 1 (x:=x) (by norm_num)
theorem circle_bd (x y : Circle) : dist x y≤1/2 := by simpa [dist_eq_norm] using norm_bd (x-y)
theorem offset_bd {m} (c : Bool) (t : Tag m) (x : Circle) : -(1/4)≤offset c t x ∧ offset c t x≤1/4 := by
  cases t with
  | none => norm_num [offset]
  | some t => rcases t with ⟨k,s⟩;cases c <;> cases s <;> simp only [offset,Bool.false_eq_true,if_false,if_true] <;> constructor <;> linarith [norm_bd x,norm_nonneg x]
theorem offset_lip {m} (c : Bool) (t : Tag m) (x y : Circle) : offset c t x≤dist x y+offset c t y := by
  have h:=abs_norm_sub_norm_le x y
  rw [←dist_eq_norm,abs_le] at h
  cases t with
  | none => simp only [offset];linarith [(dist_nonneg : 0≤dist x y)]
  | some t => rcases t with ⟨k,s⟩;cases c <;> cases s <;> simp only [offset,Bool.false_eq_true,if_false,if_true] <;> linarith [(dist_nonneg : 0≤dist x y)]
def cross {m} (c : Bool) (x : Circle) (a : RemoteGroup m) := L a.1+offset c a.2 x
theorem cross_pos {m} (c : Bool) (x : Circle) (a : RemoteGroup m) : 0<cross c x a := by
  unfold cross;linarith [(offset_bd c a.2 x).1,L_ge a.1]
theorem cross_lip {m} (c : Bool) (x y : Circle) (a : RemoteGroup m) :
    cross c x a≤dist x y+cross c y a := by unfold cross;linarith [offset_lip c a.2 x y]
theorem cross_r {m} (c : Bool) (x : Circle) (a b : RemoteGroup m) : cross c x a≤cross c x b+rd a b := by
  unfold rd cross
  split_ifs with h
  · rw [h];by_cases eq:a.2=b.2
    · rw [eq,td_self];linarith
    · linarith [(offset_bd c a.2 x).2,(offset_bd c b.2 x).1,td_sep eq]
  · linarith [L_ge b.1,(offset_bd c a.2 x).2,(offset_bd c b.2 x).1]
theorem rd_cross {m} (c : Bool) (x : Circle) (a b : RemoteGroup m) : rd a b≤cross c x a+cross c x b := by
  unfold rd cross;split <;> linarith [L_ge a.1,L_ge b.1,(td_bd a.2 b.2).2,(offset_bd c a.2 x).1,(offset_bd c b.2 x).1]
theorem clean_cross {m} (c : Bool) (x y : Circle) (a : RemoteGroup m) : dist x y≤cross c x a+cross c y a := by
  unfold cross;linarith [L_ge a.1,(offset_bd c a.2 x).1,(offset_bd c a.2 y).1,circle_bd x y]
def gap {c m} : World c m→World c m→ℝ
  | .clean x,.clean y=>dist x y
  | .clean x,.far a=>cross c x a
  | .far a,.clean x=>cross c x a
  | .far a,.far b=>rd a b
instance {c m} : MetricSpace (World c m) where
  dist := gap
  dist_self x := by cases x with | clean x=>exact dist_self _ | far a=>exact rd_self _
  dist_comm x y := by cases x <;> cases y <;> first | rfl | exact dist_comm _ _ | exact rd_sym _ _
  dist_triangle x y z := by
    rcases x with x|x <;> rcases y with y|y <;> rcases z with z|z <;> dsimp only [gap]
    · exact dist_triangle x y z
    · exact cross_lip c x y z
    · exact clean_cross c x z y
    · rw [rd_sym y z];exact cross_r c x z y
    · rw [add_comm,dist_comm y z];exact cross_lip c z y x
    · exact rd_cross c y x z
    · rw [add_comm];exact cross_r c z x y
    · exact rd_tri x y z
  eq_of_dist_eq_zero := by
    intro x y h;cases x <;> cases y <;> dsimp only [gap] at h <;>
      first | exact congrArg _ (dist_eq_zero.mp h) | exact congrArg _ (rd_sep _ _ h) | exact False.elim ((cross_pos _ _ _).ne' h)
theorem clean_isometry (c : Bool) (m : ℕ) : Isometry (@World.clean c m) := Isometry.of_dist_eq (fun _ _=>rfl)
instance {c m} : MeasurableSpace (World c m) := borel _
instance {c m} : BorelSpace (World c m) := ⟨rfl⟩
instance {c m} : ProperSpace (World c m) := by
  apply ProperSpace.of_seq_closedBall (x:=World.clean 0) (r:=fun n : ℕ=>(n:ℝ)) tendsto_natCast_atTop_atTop
  filter_upwards with r
  obtain ⟨N,hN⟩:=exists_nat_gt (r:ℝ)
  let K : Set (World c m) := range World.clean ∪ (image (fun p : Fin (N+1)×Tag m=>World.far (p.1.val,p.2)) univ)
  have kc : IsCompact K := (isCompact_range (clean_isometry c m).continuous).union (Set.finite_univ.image _).isCompact
  apply kc.of_isClosed_subset isClosed_closedBall
  intro x hx;cases x with
  | clean x=>exact Or.inl ⟨x,rfl⟩
  | far p=>
    have h : cross c 0 p≤r := hx
    have j : (p.1:ℝ)≤r := by unfold cross L at h;linarith [(offset_bd c p.2 0).1,Nat.cast_nonneg (α:=ℝ) p.1]
    have j' : p.1<N := by exact_mod_cast lt_of_le_of_lt j hN
    exact Or.inr ⟨(⟨p.1,by omega⟩,p.2),mem_univ _,by simp⟩
end LensMedian.Remote
