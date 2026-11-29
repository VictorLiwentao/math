module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Basic.Real.Embedding
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.VecNotation

@[expose] public section
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

namespace DeepHinge

open Real Filter Finset Set
open scoped Topology BigOperators Classical
abbrev Pt := ℝ × ℝ
def move (p v : Pt) (t : ℝ) : Pt := (p.1+t*v.1,p.2+t*v.2)
def rect (p : Pt) := 0<p.1 ∧ p.1<5 ∧ 0<p.2 ∧ p.2<2
def rel (r : ℝ) := max 0 r

structure Piece where
  val : Pt→ℝ
  dir : Pt→Pt→ℝ
  along : ∀ p v, ∀ᶠ t : ℝ in 𝓝[>] 0, val (move p v t)=val p+t*dir p v

def form (a b c : ℝ) : Piece where
  val p := a*p.1+b*p.2+c
  dir _ v := a*v.1+b*v.2
  along p v := .of_forall fun t => by simp [move];ring

def mix {k : ℕ} (w : Fin k→ℝ) (c : ℝ) (f : Fin k→Piece) : Piece where
  val p := c+∑ i,w i*(f i).val p
  dir p v := ∑ i,w i*(f i).dir p v
  along p v := by
    filter_upwards [eventually_all.mpr (fun i => (f i).along p v)] with t h
    simp only [h,mul_add,sum_add_distrib,mul_sum,add_assoc,mul_left_comm]

def affine (w b : ℝ) (f : Piece) : Piece where
  val p := w*f.val p+b
  dir p v := w*f.dir p v
  along p v := by filter_upwards [f.along p v] with t h;rw [h];ring

def gateDir (x dx : ℝ) := if x<0 then 0 else if 0<x then dx else rel dx

def gate (f : Piece) : Piece where
  val p := rel (f.val p)
  dir p v := gateDir (f.val p) (f.dir p v)
  along p v := by
    have line : Tendsto (fun t : ℝ => f.val p+t*f.dir p v) (𝓝[>] 0) (𝓝 (f.val p)) := by
      have h : Continuous (fun t : ℝ => f.val p+t*f.dir p v) := by fun_prop
      simpa using (h.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
    rcases lt_trichotomy (f.val p) 0 with n|z|pos
    · filter_upwards [f.along p v,line.eventually (gt_mem_nhds n)] with t h e
      simp [h,rel,gateDir,n,max_eq_left n.le,max_eq_left e.le]
    · filter_upwards [f.along p v,(self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t)] with t h pos
      simp [h,z,gateDir,rel,mul_max_of_nonneg _ _ pos.le]
    · filter_upwards [f.along p v,line.eventually (lt_mem_nhds pos)] with t h e
      simp [h,rel,gateDir,pos,not_lt.mpr pos.le,max_eq_right pos.le,max_eq_right e.le]

theorem dirs_eq {f g : Piece} (eq : ∀x,rect x→f.val x=g.val x) {p : Pt} (hp : rect p) (v : Pt) :
    f.dir p v=g.dir p v := by
  have line (x d : ℝ) : Tendsto (fun t : ℝ => x+t*d) (𝓝[>] 0) (𝓝 x) := by
    have h : Continuous (fun t : ℝ => x+t*d) := by fun_prop
    simpa using (h.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  obtain ⟨ax,bx,ay,by'⟩ := hp
  have event : ∀ᶠ t : ℝ in 𝓝[>] 0,rect (move p v t) := by
    filter_upwards [(line p.1 v.1).eventually (lt_mem_nhds ax),(line p.1 v.1).eventually (gt_mem_nhds bx),
      (line p.2 v.2).eventually (lt_mem_nhds ay),(line p.2 v.2).eventually (gt_mem_nhds by')] with t h1 h2 h3 h4
    exact ⟨h1,h2,h3,h4⟩
  have positive : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t := self_mem_nhdsWithin
  obtain ⟨t,ht,hr,hf,hg⟩ := (positive.and
    (event.and ((f.along p v).and (g.along p v)))).exists
  have e := eq (move p v t) hr
  rw [hf,hg,eq p ⟨ax,bx,ay,by'⟩,add_right_inj] at e
  exact mul_left_cancel₀ ht.ne' e

def Lin (d : Pt→ℝ) := ∃ a b : ℝ,∀ v,d v=a*v.1+b*v.2
def oddPart (d : Pt→ℝ) (v : Pt) := d v-d (-v.1,-v.2)
def Odd (f : Piece) (p : Pt) := Lin (oddPart (f.dir p))

theorem lin_mix {k : ℕ} {f : Fin k→Piece} {p : Pt} (h : ∀ i,Lin ((f i).dir p)) (w : Fin k→ℝ) (c : ℝ) :
    Lin ((mix w c f).dir p) := by
  choose a b h using h
  refine ⟨∑i,w i*a i,∑i,w i*b i,fun v => ?_⟩
  simp only [mix,h,mul_add,sum_add_distrib,sum_mul,mul_assoc]

theorem odd_mix {k : ℕ} {f : Fin k→Piece} {p : Pt} (h : ∀ i,Odd (f i) p) (w : Fin k→ℝ) (c : ℝ) :
    Odd (mix w c f) p := by
  choose a b h using h
  refine ⟨∑i,w i*a i,∑i,w i*b i,fun v => ?_⟩
  simp only [oddPart,mix,←sum_sub_distrib,←mul_sub]
  change (∑ i,w i*oddPart ((f i).dir p) v)=_
  simp only [h,mul_add,sum_add_distrib,sum_mul,mul_assoc]

theorem gate_odd {f : Piece} {p : Pt} (l : Lin (f.dir p)) : Odd (gate f) p := by
  obtain ⟨a,b,h⟩ := l
  obtain n|z|pos := lt_trichotomy (f.val p) 0
  · exact ⟨0,0,by simp [oddPart,gate,gateDir,n]⟩
  · refine ⟨a,b,fun v => ?_⟩
    simp only [oddPart,gate,gateDir,z,lt_self_iff_false,ite_false,h]
    unfold rel
    simp only [mul_neg,←neg_add]
    cases le_total (0:ℝ) (a*v.1+b*v.2) with
    | inl e => rw [max_eq_right e,max_eq_left (neg_nonpos.mpr e)];ring
    | inr e => rw [max_eq_left e,max_eq_right (neg_nonneg.mpr e)];ring
  · exact ⟨2*a,2*b,fun v => by simp [oddPart,gate,gateDir,not_lt.mpr pos.le,pos,h];ring⟩

theorem first_lin {a b c : ℝ} {p : Pt} (h : (form a b c).val p≠0 ∨ a=0 ∧ b=0) :
    Lin ((gate (form a b c)).dir p) := by
  rcases h with h|⟨rfl,rfl⟩
  · rcases lt_or_gt_of_ne h with n|pos
    · exact ⟨0,0,by simp [gate,gateDir,n]⟩
    · exact ⟨a,b,by intro v;change gateDir ((form a b c).val p) _=_;simp only [gateDir,not_lt.mpr pos.le,pos,ite_false,ite_true];rfl⟩
  · refine ⟨0,0,fun v => ?_⟩
    simp [gate,gateDir,form,rel]

def Interior (f : Piece) (p : Pt) := (∃u,rect u ∧ f.val u<f.val p) ∧ (∃u,rect u ∧ f.val p<f.val u)

theorem affine_interior {f : Piece} {p : Pt} {w b : ℝ} (h : Interior (affine w b f) p) :
    Interior f p := by
  obtain ⟨⟨x,hx,lo⟩,y,hy,hi⟩ := h
  change w*f.val x+b<w*f.val p+b at lo
  change w*f.val p+b<w*f.val y+b at hi
  rcases lt_trichotomy w 0 with n|z|pos
  · exact ⟨⟨y,hy,by by_contra! no;nlinarith [mul_le_mul_of_nonpos_left no n.le]⟩,
      x,hx,by by_contra! no;nlinarith [mul_le_mul_of_nonpos_left no n.le]⟩
  · simp [z] at lo
  · exact ⟨⟨x,hx,(mul_lt_mul_iff_right₀ pos).mp (by linarith : w*f.val x<w*f.val p)⟩,
      y,hy,(mul_lt_mul_iff_right₀ pos).mp (by linarith : w*f.val p<w*f.val y)⟩

theorem affine_odd {f : Piece} {p : Pt} (h : Odd f p) (w b : ℝ) : Odd (affine w b f) p := by
  obtain ⟨a,d,h⟩ := h
  exact ⟨w*a,w*d,fun v => by
    dsimp only [oddPart,affine];rw [←mul_sub];change w*oddPart (f.dir p) v=_;rw [h];ring⟩

theorem gate_interior {f : Piece} {p : Pt} (h : Interior (gate f) p) : Interior f p ∧ 0<f.val p := by
  obtain ⟨⟨x,hx,lo⟩,y,hy,hi⟩ := h
  change max 0 (f.val x)<max 0 (f.val p) at lo
  change max 0 (f.val p)<max 0 (f.val y) at hi
  have pos := (le_max_left 0 (f.val x)).trans_lt lo
  have pos' : 0<f.val p := by simpa using pos
  exact ⟨⟨⟨x,hx,(le_max_right 0 _).trans_lt (by simpa [max_eq_right pos'.le] using lo)⟩,
    y,hy,(max_lt_iff.mp (by simpa [max_eq_right (pos.trans hi).le] using hi)).2⟩,pos'⟩

def chain : List (ℝ×ℝ)→Piece→Piece
  | [],f => f
  | wb::ls,f => chain ls (gate (affine wb.1 wb.2 f))

theorem chain_odd (ls : List (ℝ×ℝ)) (f : Piece) (p : Pt)
    (condition : Interior f p → Odd f p) (h : Interior (chain ls f) p) : Odd (chain ls f) p := by
  induction ls generalizing f with
  | nil => exact condition h
  | cons wb ls ih =>
    apply ih _ _ h
    intro inside
    obtain ⟨pre,pos⟩ := gate_interior inside
    obtain ⟨a,b,eq⟩ := affine_odd (condition (affine_interior pre)) wb.1 wb.2
    refine ⟨a,b,fun v => ?_⟩
    simpa only [gate,gateDir,not_lt.mpr pos.le,pos,ite_false,ite_true,oddPart] using eq v

end DeepHinge

namespace DeepHinge

open Real Filter Finset Set
open scoped Topology BigOperators Classical

def plus (f g : Piece) : Piece where
  val p := f.val p+g.val p
  dir p v := f.dir p v+g.dir p v
  along p v := by filter_upwards [f.along p v,g.along p v] with t hf hg; rw [hf,hg];ring

inductive Tree
  | lin (a b c : ℚ)
  | plus (f g : Tree)
  | scale (a b : ℚ) (f : Tree)
  | gate (f : Tree)

def Tree.real : Tree → Piece
  | .lin a b c => form a b c
  | .plus f g => DeepHinge.plus f.real g.real
  | .scale a b f => affine a b f.real
  | .gate f => DeepHinge.gate f.real

abbrev QPt := ℚ×ℚ
def castPt (p : QPt) : Pt := (p.1,p.2)

def Tree.calcQ : Tree→QPt→QPt→ℚ×ℚ
  | .lin a b c,p,v => (a*p.1+b*p.2+c,a*v.1+b*v.2)
  | .plus f g,p,v => let a := f.calcQ p v;let b := g.calcQ p v;(a.1+b.1,a.2+b.2)
  | .scale a b f,p,v => let d := f.calcQ p v;(a*d.1+b,a*d.2)
  | .gate f,p,v => let d := f.calcQ p v;(max 0 d.1,if d.1<0 then 0 else if 0<d.1 then d.2 else max 0 d.2)

theorem Tree.calc_cast (f : Tree) (p v : QPt) :
    ((f.calcQ p v).1:ℝ)=f.real.val (castPt p) ∧ ((f.calcQ p v).2:ℝ)=f.real.dir (castPt p) (castPt v) := by
  induction f with
  | lin a b c => simp [calcQ,real,form,castPt]
  | plus f g ih jh => simp [calcQ,real,DeepHinge.plus,ih.1,ih.2,jh.1,jh.2]
  | scale a b f ih => simp [calcQ,real,affine,ih.1,ih.2]
  | gate f ih =>
    change (↑(max 0 (f.calcQ p v).1):ℝ)=rel (f.real.val (castPt p)) ∧ _
    constructor
    · simp only [Rat.cast_max,Rat.cast_zero,ih.1,rel]
    · change (↑(if (f.calcQ p v).1<0 then 0 else if 0<(f.calcQ p v).1 then (f.calcQ p v).2 else max 0 (f.calcQ p v).2):ℝ)=
        gateDir (f.real.val (castPt p)) (f.real.dir (castPt p) (castPt v))
      rw [←ih.1,←ih.2]
      rcases lt_trichotomy (f.calcQ p v).1 0 with n|z|pos
      · simp [n,gateDir,show (((f.calcQ p v).1:ℚ):ℝ)<0 by exact_mod_cast n]
      · simp [z,gateDir,rel]
      · simp [not_lt.mpr pos.le,pos,gateDir,show ¬(((f.calcQ p v).1:ℚ):ℝ)<0 by exact_mod_cast not_lt.mpr pos.le,
          show 0<(((f.calcQ p v).1:ℚ):ℝ) by exact_mod_cast pos]

def rightWall (flipped : Bool) : Tree :=
  let k₁ := if flipped then Tree.lin 1 0 (-2) else Tree.lin (-1) 0 3
  let k₂ := if flipped then Tree.lin 1 0 (-1) else Tree.lin (-1) 0 4
  .plus (.scale 10 0 (.gate k₁)) (.gate k₂)

def level (j : Fin 4) : ℚ := (j.val+1)/100

def halfHinge (flipped : Bool) (j : Fin 4) : Tree :=
  .gate (.plus (.lin 0 1 (-(level j))) (.scale (-1) 0 (rightWall flipped)))

def halfWall (f : Bool) := Tree.plus (.plus (halfHinge f 0) (halfHinge f 1)) (.plus (halfHinge f 2) (halfHinge f 3))
def target := Tree.plus (halfWall false) (halfWall true)

abbrev Mark := Fin 4 × Fin 3
def markQ (m : Mark) : QPt := ((m.1.val+1:ℕ),((m.2.val:ℚ)+2)/100+if m.1=1 ∨ m.1=2 then 1 else 0)
def mark (m : Mark) := castPt (markQ m)
def lowQ : QPt := (5/2,1)
def highQ : QPt := (9/2,3/2)
def qval (p : QPt) := (target.calcQ p (0,0)).1
def qodd (p v : QPt) := (target.calcQ p v).2-(target.calcQ p (-v.1,-v.2)).2

theorem rationals :
    (∀m, 0<(markQ m).1 ∧ (markQ m).1<5 ∧ 0<(markQ m).2 ∧ (markQ m).2<2) ∧
    (∀m, qval lowQ < qval (markQ m) ∧ qval (markQ m) < qval highQ) ∧
    (∀m,qodd (markQ m) (1,2) ≠ qodd (markQ m) (1,-16)+qodd (markQ m) (0,18)) := by
  decide +kernel

theorem marker_inside (m : Mark) : rect (mark m) := by
  have h := rationals.1 m
  dsimp only [rect,mark,castPt]
  exact_mod_cast h

theorem target_interior (m : Mark) : Interior target.real (mark m) := by
  obtain ⟨a,b⟩ := rationals.2.1 m
  have H p := (target.calc_cast p (0,0)).1
  refine ⟨⟨castPt lowQ,by norm_num [rect,castPt,lowQ],?_⟩,castPt highQ,by norm_num [rect,castPt,highQ],?_⟩
  all_goals unfold mark;rw [←H,←H]
  · exact_mod_cast a
  · exact_mod_cast b

theorem odd_cast (p v : QPt) :
    (qodd p v:ℝ)=oddPart (target.real.dir (castPt p)) (castPt v) := by
  simp only [qodd,Rat.cast_sub,(target.calc_cast p v).2,(target.calc_cast p (-v.1,-v.2)).2,oddPart,castPt,Rat.cast_neg]

theorem target_corner (m : Mark) : ¬Odd target.real (mark m) := by
  rintro ⟨a,b,h⟩
  have eq (v : QPt) := (odd_cast (markQ m) v).trans (h (castPt v))
  have eq1 := eq (1,2)
  have eq2 := eq (1,-16)
  have eq3 := eq (0,18)
  norm_num [castPt] at eq1 eq2 eq3
  apply rationals.2.2 m
  exact_mod_cast (show (qodd (markQ m) (1,2):ℝ) = (qodd (markQ m) (1,-16):ℝ)+(qodd (markQ m) (0,18):ℝ) by linarith)

end DeepHinge

namespace DeepHinge

open Finset
open scoped Classical BigOperators

structure Param where
  xw : Fin 4→ℝ
  yw : Fin 4→ℝ
  bias : Fin 4→ℝ
  weights : Bool→Fin 4→Fin 4→ℝ
  bias₂ : Bool→Fin 4→ℝ
  out : Bool→Fin 4→ℝ
  shift : ℝ
  layers : List (ℝ×ℝ)
  finalW : ℝ
  finalB : ℝ

def Param.first (P : Param) (i : Fin 4) := gate (form (P.xw i) (P.yw i) (P.bias i))
def Param.second (P : Param) (side : Bool) (i : Fin 4) := gate (mix (P.weights side i) (P.bias₂ side i) P.first)
def Param.core (P : Param) := plus (mix (P.out false) P.shift (P.second false)) (mix (P.out true) 0 (P.second true))
def Param.network (P : Param) := affine P.finalW P.finalB (chain P.layers P.core)

theorem odd_plus {f g : Piece} {p : Pt} (hf : Odd f p) (hg : Odd g p) : Odd (plus f g) p := by
  obtain ⟨a,b,hf⟩ := hf
  obtain ⟨c,d,hg⟩ := hg
  refine ⟨a+c,b+d,fun v => ?_⟩
  have Hf := hf v
  have Hg := hg v
  unfold oddPart at *
  dsimp [plus]
  linarith

def lineMark (P : Param) (i : Fin 4) : Finset Mark :=
  univ.filter (fun m => ((P.xw i≠0 ∨ P.yw i≠0) ∧ (form (P.xw i) (P.yw i) (P.bias i)).val (mark m)=0))

theorem cover_marks (P : Param) (eq : ∀ p,rect p→P.network.val p=target.real.val p) (m : Mark) :
    ∃ i,m∈lineMark P i := by
  by_contra! no
  have agree p (hp : rect p) := eq p hp
  have ip := marker_inside m
  obtain ⟨⟨u,hu,lo⟩,v,hv,hi⟩ := target_interior m
  have inner : Interior P.network (mark m) :=
    ⟨⟨u,hu,by rwa [agree _ hu,agree _ ip]⟩,v,hv,by rwa [agree _ hv,agree _ ip]⟩
  have allLin i : Lin ((P.first i).dir (mark m)) := by
    apply first_lin
    by_cases h : (form (P.xw i) (P.yw i) (P.bias i)).val (mark m)=0
    · right
      have n := no i
      simp only [lineMark,mem_filter,mem_univ,true_and,h,and_true,not_or,not_not] at n
      exact n
    · exact Or.inl h
  have allOdd side i : Odd (P.second side i) (mark m) := gate_odd (lin_mix allLin _ _)
  have src := affine_odd (chain_odd P.layers P.core _ (fun _ =>
    odd_plus (odd_mix (allOdd false) _ _) (odd_mix (allOdd true) _ _)) (affine_interior inner)) P.finalW P.finalB
  obtain ⟨a,b,h⟩ := src
  apply target_corner m
  refine ⟨a,b,fun v => ?_⟩
  have d v := dirs_eq eq ip v
  simp only [oddPart,←d,Param.network]
  exact h v

def determinant (p s r : QPt) := (p.1-r.1)*(s.2-r.2)-(p.2-r.2)*(s.1-r.1)

theorem incidence_check :
    (∀ m k : Mark,markQ m=markQ k→m=k) ∧
    (∀ m k l : Mark,m≠k→k≠l→m≠l→determinant (markQ m) (markQ k) (markQ l)=0 →
      m.1=k.1 ∧ k.1=l.1) := by
  set_option maxRecDepth 16000 in decide +kernel

theorem line_two (P : Param) (i : Fin 4) (dy : P.yw i≠0) : (lineMark P i).card ≤ 2 := by
  by_contra! many
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp many
  have az := (mem_filter.mp ha).2.2
  have bz := (mem_filter.mp hb).2.2
  have cz := (mem_filter.mp hc).2.2
  change P.xw i*(mark a).1+P.yw i*(mark a).2+P.bias i=0 at az
  change P.xw i*(mark b).1+P.yw i*(mark b).2+P.bias i=0 at bz
  change P.xw i*(mark c).1+P.yw i*(mark c).2+P.bias i=0 at cz
  have det : determinant (markQ a) (markQ b) (markQ c)=0 := by
    have eq : P.yw i*(((mark a).1-(mark c).1)*((mark b).2-(mark c).2)-
        ((mark a).2-(mark c).2)*((mark b).1-(mark c).1))=0 := by
      linear_combination ((mark a).1-(mark c).1)*(bz-cz)-((mark b).1-(mark c).1)*(az-cz)
    have h := (mul_eq_zero.mp eq).resolve_left dy
    dsimp only [mark,castPt] at h
    unfold determinant
    exact_mod_cast h
  have same := (incidence_check.2 a b c ab bc ac det).1
  have sx : (mark a).1=(mark b).1 := by simp [mark,markQ,castPt,same]
  rw [sx] at az
  have sy := mul_left_cancel₀ dy (by linarith : P.yw i*(mark a).2=P.yw i*(mark b).2)
  apply ab (incidence_check.1 a b (Prod.ext ?_ ?_))
  · dsimp only [mark,castPt] at sx
    exact_mod_cast sx
  · dsimp only [mark,castPt] at sy
    exact_mod_cast sy

theorem line_three (P : Param) (i : Fin 4) : (lineMark P i).card ≤ 3 := by
  by_cases e : P.yw i=0
  · by_cases h : (lineMark P i).Nonempty
    · obtain ⟨m,hm⟩ := h
      have H (j : Mark) (hj : j∈lineMark P i) : j.1=m.1 := by
        obtain ⟨n,jz⟩ := (mem_filter.mp hj).2
        have mz := (mem_filter.mp hm).2.2
        simp only [form,mark,castPt,markQ,e,zero_mul,add_zero] at jz mz
        have nx : P.xw i≠0 := n.resolve_right (not_not.mpr e)
        have hx := mul_left_cancel₀ nx (add_right_cancel (jz.trans mz.symm))
        have hxq : ((j.1.val+1:ℕ):ℚ)=((m.1.val+1:ℕ):ℚ) := by exact_mod_cast hx
        exact Fin.ext (by exact_mod_cast (by simpa using hxq : (j.1.val:ℚ)=m.1.val))
      have injection : Set.InjOn Prod.snd ↑(lineMark P i) := fun a ha b hb y => Prod.ext ((H _ ha).trans (H _ hb).symm) y
      simpa using card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _) injection
          (t:= (univ : Finset (Fin 3)))
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  · exact (line_two P i e).trans (by decide)

theorem all_vertical (P : Param) (cover : ∀m,∃ i,m∈lineMark P i) : ∀i,P.yw i=0 := by
  intro i
  by_contra ne
  have sub : (univ : Finset Mark) ⊆ univ.biUnion (lineMark P) := by
    intro m _
    obtain ⟨j,hj⟩ := cover m
    exact mem_biUnion.mpr ⟨j,mem_univ _,hj⟩
  have size := (card_le_card sub).trans card_biUnion_le
  have small := sum_lt_sum (s:=univ) (g:=fun _ : Fin 4 => 3) (fun j _ => line_three P j)
    ⟨i,mem_univ _,(line_two P i ne).trans_lt (by decide)⟩
  simp at size small
  omega

theorem chain_value (ls : List (ℝ×ℝ)) {f : Piece} {p q : Pt} (h : f.val p=f.val q) :
    (chain ls f).val p=(chain ls f).val q := by
  induction ls generalizing f with
  | nil => exact h
  | cons wb ls ih => exact ih (by simp [gate,affine,h])

theorem vertical_value (P : Param) (h : ∀i,P.yw i=0) {p q : Pt} (hx : p.1=q.1) :
    P.network.val p=P.network.val q := by
  have one i : (P.first i).val p=(P.first i).val q := by simp [Param.first,gate,form,h,hx]
  have two side i : (P.second side i).val p=(P.second side i).val q := by simp [Param.second,gate,mix,one]
  have core : P.core.val p=P.core.val q := by simp [Param.core,plus,mix,two]
  simp [Param.network,affine,chain_value P.layers core]

theorem target_missing (P : Param) : ¬∀ p,rect p→P.network.val p=target.real.val p := by
  intro eq
  let p : QPt := (9/2,1)
  have y : P.network.val (castPt p)=P.network.val (castPt highQ) := vertical_value P (all_vertical P (cover_marks P eq)) rfl
  rw [eq _ (by norm_num [p,castPt,rect]),eq _ (by norm_num [highQ,castPt,rect])] at y
  have d : qval p ≠ qval highQ := by decide +kernel
  apply d
  have ep := (target.calc_cast p (0,0)).1
  have eq' := (target.calc_cast highQ (0,0)).1
  exact_mod_cast (ep.trans (y.trans eq'.symm))

end DeepHinge

namespace DeepHinge
open Finset Real
open scoped BigOperators Classical

def baseValue (x y c : ℝ) := rel (y-c-10*rel (3-x)-rel (4-x))
def tiltValue (h x y c : ℝ) :=
  rel ((rel (x-1+2*h*y)-rel (x-2+h*y)-1)/h-c-10*rel (3-x+h*y)-rel (4-x+2*h*y))

theorem monotRel {a b : ℝ} (h : a≤b) : rel a≤rel b := max_le_max_left 0 h
theorem addRel {t : ℝ} (ht : 0≤t) (a : ℝ) : rel (a+t) ≤ rel a+t := by
  unfold rel
  exact max_le (add_nonneg (le_max_left ..) ht) (add_le_add_left (le_max_right ..) _)

theorem tilt_bound {h x y c : ℝ} (hp : 0<h) (hy : 0≤y) (ymax : y≤2) (hc : 0≤c) :
    baseValue x y c-24*h ≤ tiltValue h x y c ∧ tiltValue h x y c ≤ baseValue x y c := by
  let z := (rel (x-1+2*h*y)-rel (x-2+h*y)-1)/h
  have hy' := mul_nonneg hp.le hy
  have zle : z≤y := by
    apply (div_le_iff₀ hp).mpr
    have H := addRel (by linarith : 0≤1+h*y) (x-2+h*y)
    rw [show (x-2+h*y)+(1+h*y)=x-1+2*h*y by ring] at H
    linarith
  let K := 10*rel (3-x)+rel (4-x)
  let Kh := 10*rel (3-x+h*y)+rel (4-x+2*h*y)
  have k1 := monotRel (by linarith : 3-x≤3-x+h*y)
  have k2 := monotRel (by linarith : 4-x≤4-x+2*h*y)
  have kle : K≤Kh := by dsimp [K,Kh];linarith
  have e1 := addRel hy' (3-x)
  have e2 := addRel (by linarith : 0≤2*h*y) (4-x)
  have delta : Kh≤K+24*h := by dsimp [K,Kh];nlinarith [mul_le_mul_of_nonneg_left ymax hp.le]
  have B : baseValue x y c=rel (y-c-K) := by unfold baseValue K;congr 1;ring
  have T : tiltValue h x y c=rel (z-c-Kh) := by unfold tiltValue z Kh;congr 1;ring
  rw [B,T]
  refine ⟨?_,monotRel (by linarith)⟩
  by_cases small : x≤5/2
  · have bound : 5≤K := by
      have H := le_max_right (0:ℝ) (3-x)
      have H' := le_max_left (0:ℝ) (4-x)
      dsimp [K,rel];linarith
    have H : y-c-K≤0 := by linarith
    have H' : 0≤rel (z-c-Kh) := le_max_left .. 
    rw [show rel (y-c-K)=0 from max_eq_left H];linarith
  · have ez : z=y := by
      dsimp [z,rel]
      rw [max_eq_right (by linarith : 0≤x-1+2*h*y),max_eq_right (by linarith : 0≤x-2+h*y)]
      apply (div_eq_iff hp.ne').mpr
      ring
    rw [ez]
    have H := (monotRel (by linarith : y-c-K≤(y-c-Kh)+24*h)).trans (addRel (by linarith : 0≤24*h) _)
    linarith

def approx (h : ℝ) (l : ℕ) : Param where
  xw := ![1,1,-1,-1]
  yw := ![2*h,h,h,2*h]
  bias := ![-1,-2,3,4]
  weights := fun side _ => if side then ![-1,-10,-h⁻¹,h⁻¹] else ![h⁻¹,-h⁻¹,-10,-1]
  bias₂ := fun _ j => -h⁻¹-(level j:ℝ)
  out := fun _ _ => 1
  shift := 0
  layers := List.replicate l (1,0)
  finalW := 1
  finalB := 0

theorem approx_second (h : ℝ) (l : ℕ) (s : Bool) (j : Fin 4) (p : Pt) :
    ((approx h l).second s j).val p = tiltValue h (if s then 5-p.1 else p.1) p.2 (level j) := by
  cases s <;> simp [approx,Param.second,Param.first,mix,form,gate,Fin.sum_univ_four,tiltValue,div_eq_mul_inv] <;>
    congr 1 <;> ring_nf

theorem target_hinge (s : Bool) (j : Fin 4) (p : Pt) :
    (halfHinge s j).real.val p=baseValue (if s then 5-p.1 else p.1) p.2 (level j) := by
  cases s <;> simp [halfHinge,rightWall,Tree.real,form,affine,plus,gate,baseValue] <;> congr 1 <;> ring_nf

theorem target_sum (p : Pt) : target.real.val p =
    (∑ j,baseValue p.1 p.2 (level j))+(∑ j,baseValue (5-p.1) p.2 (level j)) := by
  simp only [target,halfWall,Tree.real,plus,target_hinge,Fin.sum_univ_four,Bool.false_eq_true,ite_true,ite_false]
  ring

theorem pass_value (l : ℕ) (f : Piece) (p : Pt) (h : 0≤f.val p) :
    (chain (List.replicate l (1,0)) f).val p=f.val p := by
  induction l generalizing f with
  | zero => rfl
  | succ l ih =>
    rw [List.replicate_succ,chain,ih _ (le_max_left ..)]
    simp [gate,affine,rel,max_eq_right h]

theorem approx_sum (h : ℝ) (l : ℕ) (p : Pt) : (approx h l).network.val p =
    (∑ j,tiltValue h p.1 p.2 (level j))+(∑ j,tiltValue h (5-p.1) p.2 (level j)) := by
  have core : (approx h l).core.val p =
      (∑ j,tiltValue h p.1 p.2 (level j))+(∑ j,tiltValue h (5-p.1) p.2 (level j)) := by
    simp only [Param.core,plus,mix,approx_second,ite_false,ite_true]
    simp [approx]
  have nn : 0≤(approx h l).core.val p := by
    rw [core]
    exact add_nonneg (sum_nonneg fun _ _ => le_max_left ..) (sum_nonneg fun _ _ => le_max_left ..)
  change 1*(chain (List.replicate l (1,0)) (approx h l).core).val p+0=_
  rw [pass_value _ _ _ nn,one_mul,add_zero,core]

/-- A fixed scalar realization on the open rectangle belongs to the uniform closure
of widths 4,8 and any prescribed number of width-one layers but has no such realization. -/
theorem nonclosed_every_depth (l : ℕ) :
    (∀ ε : ℝ,0<ε → ∃ P : Param,P.layers.length=l ∧ ∀ p,rect p → |P.network.val p-target.real.val p|<ε) ∧
    ¬∃ P : Param,P.layers.length=l ∧ ∀ p,rect p→P.network.val p=target.real.val p := by
  refine ⟨?_,fun ⟨P,_,h⟩ => target_missing P h⟩
  intro ε pos
  let h := ε/200
  have hp : 0<h := by dsimp [h];positivity
  refine ⟨approx h l,by simp [approx],?_⟩
  intro p inside
  rw [approx_sum,target_sum]
  have one x (j : Fin 4) := tilt_bound (x:=x) hp inside.2.2.1.le inside.2.2.2.le
    (by dsimp [level];positivity : 0≤(level j:ℝ))
  have upper x := sum_le_sum (s:=univ) (fun j _ => (one x j).2)
  have lower x := sum_le_sum (s:=univ) (fun j _ => (one x j).1)
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at lower
  rw [abs_of_nonpos (by linarith [upper p.1,upper (5-p.1)])]
  dsimp [h] at *
  linarith [lower p.1,lower (5-p.1)]

end DeepHinge
