module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.List.TakeDrop
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.List.OfFn
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Polynomial.Order
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

section

namespace TypeDEulerian

/-- Value and first derivative of a polynomial at the evaluation point. -/
abbrev Jet := ℝ × ℝ

def mulX (t : ℝ) (a : Jet) : Jet := (t*a.1,a.1+t*a.2)

def det (a b : Jet) : ℝ := a.1*b.2-a.2*b.1

def ordered (t : ℝ) (a b : Jet) : Prop := 0≤det a b ∧ 0≤det b (mulX t a)

theorem ordered_self (t : ℝ) (a : Jet) : ordered t a a := by
  unfold ordered det mulX
  exact ⟨by nlinarith,by nlinarith [sq_nonneg a.1]⟩

theorem ordered_zero_left (t : ℝ) (a : Jet) : ordered t 0 a := by simp [ordered,det,mulX]
theorem ordered_zero_right (t : ℝ) (a : Jet) : ordered t a 0 := by simp [ordered,det,mulX]

theorem det_add_left (a b c : Jet) : det (a+b) c=det a c+det b c := by
  dsimp [det]; ring
theorem det_add_right (a b c : Jet) : det a (b+c)=det a b+det a c := by
  dsimp [det]; ring
theorem mulX_add (t : ℝ) (a b : Jet) : mulX t (a+b)=mulX t a+mulX t b := by
  ext <;> dsimp [mulX] <;> ring

theorem ordered_add_left {t : ℝ} {a b c : Jet} (h : ordered t a c) (g : ordered t b c) :
    ordered t (a+b) c := by
  unfold ordered; rw [det_add_left,mulX_add,det_add_right]
  exact ⟨add_nonneg h.1 g.1,add_nonneg h.2 g.2⟩

theorem ordered_add_right {t : ℝ} {a b c : Jet} (h : ordered t a b) (g : ordered t a c) :
    ordered t a (b+c) := by
  unfold ordered; rw [det_add_right,det_add_left]
  exact ⟨add_nonneg h.1 g.1,add_nonneg h.2 g.2⟩

theorem ordered_sum {t : ℝ} {a b : List Jet} (h : ∀ u∈a, ∀ v∈b, ordered t u v) :
    ordered t a.sum b.sum := by
  induction a with
  | nil => exact ordered_zero_left _ _
  | cons u a ih =>
    apply ordered_add_left _ (ih (fun c hc => h c (by simp [hc])))
    have hu := h u (by simp)
    clear h ih
    induction b with
    | nil => exact ordered_zero_right _ _
    | cons v b ih =>
      exact ordered_add_right (hu v (by simp)) (ih (fun c hc => hu c (by simp [hc])))

theorem update_blocks (t : ℝ) (a b c : Jet) (ab : ordered t a b) (bc : ordered t b c) :
    ordered t (mulX t a+b+c) (mulX t (a+b)+c) := by
  constructor
  · have identity : det (mulX t a+b+c) (mulX t (a+b)+c) =
        t^2*det a b+det c (mulX t b)+det b (mulX t a)+det b c+b.1^2 := by
      dsimp [mulX,det]; ring
    rw [identity]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (sq_nonneg t) ab.1)
      bc.2) ab.2) bc.1) (sq_nonneg b.1)
  · have identity : det (mulX t (a+b)+c) (mulX t (mulX t a+b+c)) =
        (mulX t a+c).1^2+t^2*det a b+det c (mulX t b)+t^2*det b (mulX t a)+t^2*det b c := by
      dsimp [mulX,det]; ring
    rw [identity]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg t) ab.1))
      bc.2) (mul_nonneg (sq_nonneg t) ab.2)) (mul_nonneg (sq_nonneg t) bc.1)

def mix (t : ℝ) (l : List Jet) (k : ℕ) : Jet := mulX t (l.take k).sum + (l.drop k).sum

theorem ordered_mix {t : ℝ} {l : List Jet} (hl : l.Pairwise (ordered t)) {k m : ℕ} (km : k≤m) :
    ordered t (mix t l k) (mix t l m) := by
  let a := l.take k
  let b := (l.drop k).take (m-k)
  let c := l.drop m
  have e : b++c=l.drop k := by
    dsimp [b,c]; conv_lhs => rhs; rw [← Nat.add_sub_of_le km]
    exact l.drop_take_append_drop _ _
  have eq : a++b++c=l := by rw [List.append_assoc,e]; exact l.take_append_drop k
  have part : a++b=l.take m := by
    dsimp [a,b]; rw [List.take_drop,Nat.add_sub_of_le km]
    simpa only [List.take_take,min_eq_left km] using (l.take m).take_append_drop k
  rw [←eq,List.pairwise_append,List.pairwise_append] at hl
  have ab : ordered t a.sum b.sum := ordered_sum hl.1.2.2
  have bc : ordered t b.sum c.sum := ordered_sum (fun u hu => hl.2.2 u (by simp [hu]))
  unfold mix
  change ordered t (mulX t a.sum + (l.drop k).sum) (mulX t (l.take m).sum + c.sum)
  rw [←e,←part,List.sum_append,List.sum_append,←add_assoc]
  exact update_blocks t _ _ _ ab bc

theorem gram2 (u a b c t : ℝ) (ha : 0<a) (hc : 0≤a*c-b^2)
    (val : u=a+2*b*t+c*t^2) : 0≤u := by
  apply nonneg_of_mul_nonneg_right _ ha
  rw [val]
  have eq : a*(a+2*b*t+c*t^2)=(a+b*t)^2+(a*c-b^2)*t^2 := by ring
  rw [eq]; positivity

theorem gram3 (u a b c d e f t : ℝ) (ha : 0<a) (hd : 0<a*d-b^2)
    (hf : 0≤a*d*f+2*b*c*e-a*e^2-d*c^2-f*b^2)
    (val : u=a+2*b*t+(d+2*c)*t^2+2*e*t^3+f*t^4) : 0≤u := by
  let s := a*d-b^2
  let z := a*d*f+2*b*c*e-a*e^2-d*c^2-f*b^2
  have hs : 0<s := hd
  have hz : 0≤z := hf
  apply nonneg_of_mul_nonneg_right _ (mul_pos ha hs)
  rw [val]
  have eq : a*s*(a+2*b*t+(d+2*c)*t^2+2*e*t^3+f*t^4) =
      s*(a+b*t+c*t^2)^2+(s*t+(a*e-b*c)*t^2)^2+a*z*t^4 := by dsimp [s,z]; ring
  rw [eq]; positivity

end TypeDEulerian

end

section

namespace TypeDEulerian
open Polynomial
noncomputable section

abbrev Poly := Polynomial ℝ

/-- Ceiling of n*i/(n+1) for 0 ≤ i < 2*(n+1). -/
def cut (n i : ℕ) : ℕ := if i≤n then i else i-1

def weight (q : ℝ) (n i : ℕ) : ℝ := if i≤n then 1 else q

def splice (l : List Poly) (k : ℕ) : Poly := X*(l.take k).sum + (l.drop k).sum

def next (q : ℝ) (n : ℕ) (l : List Poly) : List Poly :=
  List.ofFn fun i : Fin (2*(n+1)) => C (weight q n i) * splice l (cut n i)

/-- Yang–Zhang rows divided by 1+q. The zeroth index denotes rank two. -/
def rows (q : ℝ) : ℕ → List Poly
  | 0 => [1,X,C q*X,C q*X^2]
  | k+1 => next q (k+2) (rows q k)

def eulerian (q : ℝ) (n : ℕ) : Poly := (rows q (n-2)).sum

def sample (t : ℝ) (p : Poly) : Jet := (p.eval t,p.derivative.eval t)

def scale (c : ℝ) (a : Jet) : Jet := (c*a.1,c*a.2)

theorem weight_pos {q : ℝ} (hq : 0<q) (n i : ℕ) : 0<weight q n i := by
  dsimp [weight]; split <;> positivity

theorem ordered_scale {t w v : ℝ} {a b : Jet} (wa : 0≤w) (vb : 0≤v)
    (h : ordered t a b) : ordered t (scale w a) (scale v b) := by
  have eq1 : det (scale w a) (scale v b) = w*v*det a b := by dsimp [det,scale]; ring
  have eq2 : det (scale v b) (mulX t (scale w a))=w*v*det b (mulX t a) := by dsimp [det,mulX,scale]; ring
  exact ⟨eq1 ▸ mul_nonneg (mul_nonneg wa vb) h.1, eq2 ▸ mul_nonneg (mul_nonneg wa vb) h.2⟩

@[simp] theorem sample_zero (t : ℝ) : sample t 0 = 0 := by simp [sample]
@[simp] theorem sample_add (t : ℝ) (p r : Poly) : sample t (p+r)= sample t p+sample t r := by
  ext <;> simp [sample]

@[simp] theorem sample_X_mul (t : ℝ) (p : Poly) : sample t (X*p)=mulX t (sample t p) := by
  ext <;> simp [sample,mulX,derivative_mul]

@[simp] theorem sample_C_mul (t w : ℝ) (p : Poly) : sample t (C w*p)=scale w (sample t p) := by
  ext <;> simp [sample,scale,derivative_mul]

theorem sample_sum (t : ℝ) (l : List Poly) : sample t l.sum=(l.map (sample t)).sum := by
  induction l with
  | nil => simp
  | cons p l ih => simp [ih]

theorem sample_splice (t : ℝ) (l : List Poly) (k : ℕ) :
    sample t (splice l k)=mix t (l.map (sample t)) k := by
  simp [splice,mix,sample_sum]

theorem cut_mono (n : ℕ) : Monotone (cut n) := by
  intro i j h; unfold cut; split <;> split <;> omega

theorem next_ordered {q t : ℝ} (hq : 0<q) {l : List Poly}
    (hl : (l.map (sample t)).Pairwise (ordered t)) (n : ℕ) :
    ((next q n l).map (sample t)).Pairwise (ordered t) := by
  rw [next,List.map_ofFn,List.pairwise_ofFn]
  intro i j hij
  simp only [Function.comp_apply,sample_C_mul,sample_splice]
  apply ordered_scale (weight_pos hq _ _).le (weight_pos hq _ _).le
  exact ordered_mix hl (cut_mono n hij.le)

theorem rows_length (q : ℝ) (k : ℕ) : (rows q k).length=2*(k+2) := by
  cases k <;> simp [rows,next] <;> omega

theorem first_next {q : ℝ} {n : ℕ} {l : List Poly} :
    (next q n l)[0]'(by simp [next]) = l.sum := by simp [next,weight,cut,splice]

theorem splice_difference (l : List Poly) {k : ℕ} (hk : k<l.length) :
    splice l (k+1)-splice l k=(X-1)*l[k] := by
  rw [splice,splice,List.take_succ_eq_append_getElem hk,List.drop_eq_getElem_cons hk]
  simp only [List.sum_append,List.sum_nil,List.sum_cons]; ring

theorem next_no_common {q t : ℝ} (hq : 0<q) (ht : t≠1) {n : ℕ} {l : List Poly}
    (hl : l.length=2*n) (ex : ∃ p∈l, p.eval t≠0) : ∃ p∈next q n l, p.eval t≠0 := by
  by_contra! h
  have all (k : ℕ) (hk : k≤2*n) : (splice l k).eval t=0 := by
    let j : Fin (2*(n+1)) := ⟨if k≤n then k else k+1, by split <;> omega⟩
    have cj : cut n j=k := by by_cases h : k≤n <;> simp [cut,j,h] <;> omega
    have e := h (C (weight q n j)*splice l (cut n j)) (List.mem_ofFn.mpr ⟨j,rfl⟩)
    simpa [eval_mul,eval_C,cj,(weight_pos hq n j).ne'] using e
  obtain ⟨p,hp,hn⟩ := ex
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hp
  have e := congrArg (Polynomial.eval t) (splice_difference l hk)
  simp only [eval_sub,eval_mul,eval_X,eval_one] at e
  rw [all _ (by omega),all _ (by omega),sub_self] at e
  exact hn ((mul_eq_zero.mp e.symm).resolve_left (sub_ne_zero.mpr ht))

theorem rows_no_common {q t : ℝ} (hq : 0<q) (ht : t≠1) (k : ℕ) :
    ∃ p∈rows q k, p.eval t≠0 := by
  induction k with
  | zero => exact ⟨1,by simp [rows],by simp⟩
  | succ k ih => exact next_no_common hq ht (rows_length q k) ih

end
end TypeDEulerian

end

section

namespace TypeDEulerian

def seed0 (q t : ℝ) : Jet := (t*(q^2 + 6*q + t*(q^2*t + 4*q^2 + 6*q + 1) + 4) + 1, q^2 + 6*q + t*(3*q^2*t + 8*q^2 + 12*q + 2) + 4)
def seed1 (q t : ℝ) : Jet := (t*(q^2 + 5*q + t*(4*q^2 + 6*q + t*(q^2 + q) + 2) + 4), q^2 + 5*q + t*(8*q^2 + 12*q + t*(3*q^2 + 3*q) + 4) + 4)
def seed2 (q t : ℝ) : Jet := (t*(q^2 + 4*q + t*(4*q^2 + 6*q + t*(q^2 + 2*q) + 4) + 2), q^2 + 4*q + t*(8*q^2 + 12*q + t*(3*q^2 + 6*q) + 8) + 2)
def seed3 (q t : ℝ) : Jet := (t*(q^2 + 3*q + t*(4*q^2 + 6*q + t*(q^2 + 3*q + 1) + 4) + 1), q^2 + 3*q + t*(8*q^2 + 12*q + t*(3*q^2 + 9*q + 3) + 8) + 1)
def seed4 (q t : ℝ) : Jet := (t*(q^3 + 3*q^2 + q + t*(4*q^3 + 6*q^2 + 4*q + t*(q^3 + 3*q^2 + q))), q^3 + 3*q^2 + q + t*(8*q^3 + 12*q^2 + 8*q + t*(3*q^3 + 9*q^2 + 3*q)))
def seed5 (q t : ℝ) : Jet := (t*(2*q^2 + q + t*(4*q^3 + 6*q^2 + 4*q + t*(2*q^3 + 4*q^2 + q))), 2*q^2 + q + t*(8*q^3 + 12*q^2 + 8*q + t*(6*q^3 + 12*q^2 + 3*q)))
def seed6 (q t : ℝ) : Jet := (t*(q^2 + q + t*(2*q^3 + 6*q^2 + 4*q + t*(4*q^3 + 5*q^2 + q))), q^2 + q + t*(4*q^3 + 12*q^2 + 8*q + t*(12*q^3 + 15*q^2 + 3*q)))
def seed7 (q t : ℝ) : Jet := (t*(q + t*(q^3 + 6*q^2 + 4*q + t*(q^3*t + 4*q^3 + 6*q^2 + q))), q + t*(2*q^3 + 12*q^2 + 8*q + t*(4*q^3*t + 12*q^3 + 18*q^2 + 3*q)))

theorem seed_factor (q : ℝ) (hq : 0<q) : 0<7*q^5 + 10*q^4 - 11*q^3 - 12*q^2 + 12*q + 6 := by
  by_cases h : q≤1
  · have hn : 0≤1-q := by linarith
    rw [show 7*q^5 + 10*q^4 - 11*q^3 - 12*q^2 + 12*q + 6=6*q^0*(1-q)^5 + 42*q^1*(1-q)^4 + 96*q^2*(1-q)^3 + 85*q^3*(1-q)^2 + 30*q^4*(1-q)^1 + 12*q^5*(1-q)^0 by ring]
    positivity
  · have hp : 0≤q-1 := by linarith
    rw [show 7*q^5 + 10*q^4 - 11*q^3 - 12*q^2 + 12*q + 6=7*(q-1)^5 + 45*(q-1)^4 + 99*(q-1)^3 + 85*(q-1)^2 + 30*(q-1) + 12 by ring]
    positivity

theorem seed_minor0 (q : ℝ) (hq : 0<q) : (0:ℝ)≤1 := by
  positivity

theorem seed_minor1 (q : ℝ) (hq : 0<q) : 0<(q + 1)*(q + 4) := by
  positivity

theorem seed_minor2 (q : ℝ) (hq : 0<q) : 0<4*(q + 1)^2*(q^3 + q^2 + q + 3) := by
  positivity

theorem seed_minor3 (q : ℝ) (hq : 0<q) : 0≤12*q*(q - 1)^2*(q + 1)^5 := by
  positivity

theorem seed_minor4 (q : ℝ) (hq : 0<q) : 0<(q + 1)*(q^3 + 10*q^2 + 24*q + 14) := by
  positivity

theorem seed_minor5 (q : ℝ) (hq : 0<q) : 0<2*(q + 1)^2*(7*q^5 + 10*q^4 - 11*q^3 - 12*q^2 + 12*q + 6) := by
  have hb := seed_factor q hq
  positivity

theorem seed_minor6 (q : ℝ) (hq : 0<q) : 0≤12*q^3*(q - 1)^2*(q + 1)^5 := by
  positivity

theorem seed_minor7 (q : ℝ) (hq : 0<q) : 0<q^2 + 4*q + 2 := by
  positivity

theorem seed_minor8 (q : ℝ) (hq : 0<q) : 0<2*(q + 1)*(4*q^4 + 16*q^3 + 33*q^2 + 32*q + 6) := by
  positivity

theorem seed_minor9 (q : ℝ) (hq : 0<q) : 0≤12*q*(q + 1)^4*(4*q^3 + 4*q^2 + 9*q + 2) := by
  positivity

theorem seed_minor10 (q : ℝ) (hq : 0<q) : 0<(q + 2)*(q^3 + 8*q^2 + 10*q + 2) := by
  positivity

theorem seed_minor11 (q : ℝ) (hq : 0<q) : 0<2*(q + 1)*(14*q^6 + 65*q^5 + 144*q^4 + 202*q^3 + 162*q^2 + 54*q + 6) := by
  positivity

theorem seed_minor12 (q : ℝ) (hq : 0<q) : 0≤12*q^3*(q + 1)^4*(4*q^3 + 4*q^2 + 9*q + 2) := by
  positivity

theorem seed_minor13 (q : ℝ) (hq : 0<q) : 0<q^2 + 3*q + 1 := by
  positivity

theorem seed_minor14 (q : ℝ) (hq : 0<q) : 0<6*q*(q + 1)*(2*q^3 + 7*q^2 + 11*q + 7) := by
  positivity

theorem seed_minor15 (q : ℝ) (hq : 0<q) : 0≤108*q^2*(q + 1)^4*(q^2 + q + 1) := by
  positivity

theorem seed_minor16 (q : ℝ) (hq : 0<q) : 0<q*(q^3 + 9*q^2 + 19*q + 12) := by
  positivity

theorem seed_minor17 (q : ℝ) (hq : 0<q) : 0<6*q^2*(q + 1)*(7*q^4 + 29*q^3 + 49*q^2 + 44*q + 18) := by
  positivity

theorem seed_minor18 (q : ℝ) (hq : 0<q) : 0≤108*q^4*(q + 1)^4*(q^2 + q + 1) := by
  positivity

theorem seed_minor19 (q : ℝ) (hq : 0<q) : 0<q*(q^2 + 3*q + 1) := by
  positivity

theorem seed_minor20 (q : ℝ) (hq : 0<q) : 0<6*q^3*(q + 1)*(2*q^3 + 7*q^2 + 11*q + 7) := by
  positivity

theorem seed_minor21 (q : ℝ) (hq : 0<q) : 0≤108*q^5*(q + 1)^4*(q^2 + q + 1) := by
  positivity

theorem seed_minor22 (q : ℝ) (hq : 0<q) : 0<q^2*(q^3 + 9*q^2 + 19*q + 12) := by
  positivity

theorem seed_minor23 (q : ℝ) (hq : 0<q) : 0<6*q^4*(q + 1)*(7*q^4 + 29*q^3 + 49*q^2 + 44*q + 18) := by
  positivity

theorem seed_minor24 (q : ℝ) (hq : 0<q) : 0≤108*q^7*(q + 1)^4*(q^2 + q + 1) := by
  positivity

theorem seed_minor25 (q : ℝ) (hq : 0<q) : 0<q*(2*q + 1) := by
  positivity

theorem seed_minor26 (q : ℝ) (hq : 0<q) : 0<2*q^3*(q + 1)*(4*q^3 + 12*q^2 + 17*q + 14) := by
  positivity

theorem seed_minor27 (q : ℝ) (hq : 0<q) : 0≤12*q^5*(q + 1)^4*(2*q^3 + 9*q^2 + 4*q + 4) := by
  positivity

theorem seed_minor28 (q : ℝ) (hq : 0<q) : 0<q^2*(2*q^2 + 9*q + 8) := by
  positivity

theorem seed_minor29 (q : ℝ) (hq : 0<q) : 0<2*q^4*(q + 1)*(14*q^4 + 51*q^3 + 70*q^2 + 52*q + 24) := by
  positivity

theorem seed_minor30 (q : ℝ) (hq : 0<q) : 0≤12*q^7*(q + 1)^4*(2*q^3 + 9*q^2 + 4*q + 4) := by
  positivity

theorem seed_minor31 (q : ℝ) (hq : 0<q) : 0<q*(q + 1) := by
  positivity

theorem seed_minor32 (q : ℝ) (hq : 0<q) : 0<2*q^3*(q + 1)^2*(q^2 + 4*q + 7) := by
  positivity

theorem seed_minor33 (q : ℝ) (hq : 0<q) : 0≤12*q^5*(q - 1)^2*(q + 1)^5 := by
  positivity

theorem seed_minor34 (q : ℝ) (hq : 0<q) : 0<q^2*(q + 1)*(q + 4) := by
  positivity

theorem seed_minor35 (q : ℝ) (hq : 0<q) : 0<4*q^4*(q + 1)^2*(q^3 + q^2 + q + 3) := by
  positivity

theorem seed_minor36 (q : ℝ) (hq : 0<q) : 0≤12*q^7*(q - 1)^2*(q + 1)^5 := by
  positivity

theorem seed_minor37 (q : ℝ) (hq : 0<q) : 0≤q := by
  positivity

theorem seed_minor38 (q : ℝ) (hq : 0<q) : 0<4*(q + 1)*(q^2 + 3*q + 3) := by
  positivity

theorem seed_minor39 (q : ℝ) (hq : 0<q) : 0≤12*q^2*(q + 1)^4 := by
  positivity

theorem seed_minor40 (q : ℝ) (hq : 0<q) : 0<(q + 1)*(q + 4)*(q^2 + 4*q + 2) := by
  positivity

theorem seed_minor41 (q : ℝ) (hq : 0<q) : 0<2*(q + 1)^2*(q^2 + 4*q + 2)*(7*q^3 + 21*q^2 + 24*q + 12) := by
  positivity

theorem seed_minor42 (q : ℝ) (hq : 0<q) : 0≤12*q^3*(q + 1)^5*(q^2 + 4*q + 2) := by
  positivity

theorem seed_minor43 (q : ℝ) (hq : 0<q) : 0<2*(q + 1)*(4*q^2 + 9*q + 7) := by
  positivity

theorem seed_minor44 (q : ℝ) (hq : 0<q) : 0≤12*(q + 1)^4*(4*q^2 + 1) := by
  positivity

theorem seed_minor45 (q : ℝ) (hq : 0<q) : 0<(q + 1)*(q + 4)*(q^2 + 3*q + 1) := by
  positivity

theorem seed_minor46 (q : ℝ) (hq : 0<q) : 0<4*(q + 1)^2*(q^2 + 3*q + 1)*(7*q^3 + 15*q^2 + 10*q + 3) := by
  positivity

theorem seed_minor47 (q : ℝ) (hq : 0<q) : 0≤12*q*(q + 1)^5*(4*q^2 + 1)*(q^2 + 3*q + 1) := by
  positivity

theorem seed_minor48 (q : ℝ) (hq : 0<q) : 0<2*q*(q + 1)*(4*q^2 + 9*q + 7) := by
  positivity

theorem seed_minor49 (q : ℝ) (hq : 0<q) : 0≤12*q^2*(q + 1)^4*(4*q^2 + 1) := by
  positivity

theorem seed_minor50 (q : ℝ) (hq : 0<q) : 0<q*(q + 1)*(q + 4)*(q^2 + 3*q + 1) := by
  positivity

theorem seed_minor51 (q : ℝ) (hq : 0<q) : 0<4*q^2*(q + 1)^2*(q^2 + 3*q + 1)*(7*q^3 + 15*q^2 + 10*q + 3) := by
  positivity

theorem seed_minor52 (q : ℝ) (hq : 0<q) : 0≤12*q^4*(q + 1)^5*(4*q^2 + 1)*(q^2 + 3*q + 1) := by
  positivity

theorem seed_minor53 (q : ℝ) (hq : 0<q) : 0<2*q*(q + 1)*(2*q^3 + 7*q^2 + 10*q + 7) := by
  positivity

theorem seed_minor54 (q : ℝ) (hq : 0<q) : 0≤12*q^2*(q + 1)^4*(q^4 + 4*q^3 + 3*q^2 + 1) := by
  positivity

theorem seed_minor55 (q : ℝ) (hq : 0<q) : 0<q*(q + 1)*(q + 4)*(2*q + 1) := by
  positivity

theorem seed_minor56 (q : ℝ) (hq : 0<q) : 0<2*q^2*(q + 1)^2*(2*q + 1)*(7*q^4 + 23*q^3 + 26*q^2 + 14*q + 6) := by
  positivity

theorem seed_minor57 (q : ℝ) (hq : 0<q) : 0≤12*q^4*(q + 1)^5*(2*q + 1)*(q^4 + 4*q^3 + 3*q^2 + 1) := by
  positivity

theorem seed_minor58 (q : ℝ) (hq : 0<q) : 0<2*q*(q^2 + 4*q + 7) := by
  positivity

theorem seed_minor59 (q : ℝ) (hq : 0<q) : 0≤12*q^2*(q - 1)^2*(q + 1)^2 := by
  positivity

theorem seed_minor60 (q : ℝ) (hq : 0<q) : 0<q*(q + 4) := by
  positivity

theorem seed_minor61 (q : ℝ) (hq : 0<q) : 0<4*q^2*(q^3 + q^2 + q + 3) := by
  positivity

theorem seed_minor62 (q : ℝ) (hq : 0<q) : 0≤12*q^4*(q - 1)^2*(q + 1)^2 := by
  positivity

theorem seed_minor63 (q : ℝ) (hq : 0<q) : 0<q*(q + 1)*(q^3 + 10*q^2 + 24*q + 14) := by
  positivity

theorem seed_minor64 (q : ℝ) (hq : 0<q) : 0<2*q^2*(q + 1)^2*(7*q^5 + 10*q^4 - 11*q^3 - 12*q^2 + 12*q + 6) := by
  have hb := seed_factor q hq
  positivity

theorem seed_minor65 (q : ℝ) (hq : 0<q) : 0≤12*q^6*(q - 1)^2*(q + 1)^5 := by
  positivity

theorem seed_minor66 (q : ℝ) (hq : 0<q) : 0<q*(q + 1)*(q + 4) := by
  positivity

theorem seed_minor67 (q : ℝ) (hq : 0<q) : 0<4*q^2*(q + 1)^2*(q^3 + q^2 + q + 3) := by
  positivity

theorem seed_minor68 (q : ℝ) (hq : 0<q) : 0≤12*q^4*(q - 1)^2*(q + 1)^5 := by
  positivity

theorem seed_minor69 (q : ℝ) (hq : 0<q) : 0<2*(q + 1)*(2*q^2 + 3*q + 2) := by
  positivity

theorem seed_minor70 (q : ℝ) (hq : 0<q) : 0≤12*(q + 1)^4*(q^2 + 1) := by
  positivity

theorem seed_minor71 (q : ℝ) (hq : 0<q) : 0<(q^2 + 3*q + 1)*(q^2 + 4*q + 2) := by
  positivity

theorem seed_minor72 (q : ℝ) (hq : 0<q) : 0<2*(q + 1)*(q^2 + 3*q + 1)*(7*q^4 + 17*q^3 + 19*q^2 + 14*q + 6) := by
  positivity

theorem seed_minor73 (q : ℝ) (hq : 0<q) : 0≤12*q*(q + 1)^4*(q + 2)*(q^2 + 1)*(q^2 + 3*q + 1) := by
  positivity

theorem seed_minor74 (q : ℝ) (hq : 0<q) : 0<2*q*(q + 1)*(2*q^2 + 3*q + 2) := by
  positivity

theorem seed_minor75 (q : ℝ) (hq : 0<q) : 0≤12*q^2*(q + 1)^4*(q^2 + 1) := by
  positivity

theorem seed_minor76 (q : ℝ) (hq : 0<q) : 0<q*(q^2 + 3*q + 1)*(q^2 + 4*q + 2) := by
  positivity

theorem seed_minor77 (q : ℝ) (hq : 0<q) : 0<2*q^2*(q + 1)*(q^2 + 3*q + 1)*(7*q^4 + 17*q^3 + 19*q^2 + 14*q + 6) := by
  positivity

theorem seed_minor78 (q : ℝ) (hq : 0<q) : 0≤12*q^4*(q + 1)^4*(q + 2)*(q^2 + 1)*(q^2 + 3*q + 1) := by
  positivity

theorem seed_minor79 (q : ℝ) (hq : 0<q) : 0<2*q*(q + 1)^2*(2*q^2 + 3*q + 2) := by
  positivity

theorem seed_minor80 (q : ℝ) (hq : 0<q) : 0≤12*q^2*(q + 1)^6*(q^2 + 1) := by
  positivity

theorem seed_minor81 (q : ℝ) (hq : 0<q) : 0<q*(2*q + 1)*(q^2 + 4*q + 2) := by
  positivity

theorem seed_minor82 (q : ℝ) (hq : 0<q) : 0<2*q^2*(q + 1)^2*(2*q + 1)*(7*q^4 + 17*q^3 + 19*q^2 + 14*q + 6) := by
  positivity

theorem seed_minor83 (q : ℝ) (hq : 0<q) : 0≤12*q^4*(q + 1)^6*(q + 2)*(2*q + 1)*(q^2 + 1) := by
  positivity

theorem seed_minor84 (q : ℝ) (hq : 0<q) : 0<2*q*(q + 1)*(q^3 + 4*q^2 + 7*q + 2) := by
  positivity

theorem seed_minor85 (q : ℝ) (hq : 0<q) : 0≤12*q^2*(q + 1)^4*(q^4 + 3*q^2 + 4*q + 1) := by
  positivity

theorem seed_minor86 (q : ℝ) (hq : 0<q) : 0<q*(q + 1)*(q^2 + 4*q + 2) := by
  positivity

theorem seed_minor87 (q : ℝ) (hq : 0<q) : 0<2*q^2*(q + 1)^2*(2*q^5 + 6*q^4 + 15*q^3 + 29*q^2 + 26*q + 6) := by
  positivity

theorem seed_minor88 (q : ℝ) (hq : 0<q) : 0≤12*q^4*(q + 1)^5*(q + 2)*(q^4 + 3*q^2 + 4*q + 1) := by
  positivity

theorem seed_minor89 (q : ℝ) (hq : 0<q) : 0<q*(q + 2)*(q^3 + 8*q^2 + 10*q + 2) := by
  positivity

theorem seed_minor90 (q : ℝ) (hq : 0<q) : 0<2*q^2*(q + 1)*(14*q^6 + 65*q^5 + 144*q^4 + 202*q^3 + 162*q^2 + 54*q + 6) := by
  positivity

theorem seed_minor91 (q : ℝ) (hq : 0<q) : 0≤12*q^6*(q + 1)^4*(4*q^3 + 4*q^2 + 9*q + 2) := by
  positivity

theorem seed_minor92 (q : ℝ) (hq : 0<q) : 0<q*(q^2 + 4*q + 2) := by
  positivity

theorem seed_minor93 (q : ℝ) (hq : 0<q) : 0<2*q^2*(q + 1)*(4*q^4 + 16*q^3 + 33*q^2 + 32*q + 6) := by
  positivity

theorem seed_minor94 (q : ℝ) (hq : 0<q) : 0≤12*q^4*(q + 1)^4*(4*q^3 + 4*q^2 + 9*q + 2) := by
  positivity

theorem seed_minor95 (q : ℝ) (hq : 0<q) : 0<2*q^2*(q + 1)*(2*q^2 + 3*q + 2) := by
  positivity

theorem seed_minor96 (q : ℝ) (hq : 0<q) : 0≤12*q^4*(q + 1)^4*(q^2 + 1) := by
  positivity

theorem seed_minor97 (q : ℝ) (hq : 0<q) : 0<q*(2*q + 1)*(q^2 + 3*q + 1) := by
  positivity

theorem seed_minor98 (q : ℝ) (hq : 0<q) : 0<2*q^3*(q + 1)*(2*q + 1)*(7*q^4 + 18*q^3 + 23*q^2 + 18*q + 7) := by
  positivity

theorem seed_minor99 (q : ℝ) (hq : 0<q) : 0≤12*q^5*(q + 1)^4*(2*q + 1)*(q^2 + 1)*(q^2 + 3*q + 1) := by
  positivity

theorem seed_minor100 (q : ℝ) (hq : 0<q) : 0<2*q^2*(q + 1)*(q^2 + 3*q + 4) := by
  positivity

theorem seed_minor101 (q : ℝ) (hq : 0<q) : 0≤12*q^4*(q + 1)^4*(q^2 + 4) := by
  positivity

theorem seed_minor102 (q : ℝ) (hq : 0<q) : 0<q*(q + 1)*(q^2 + 3*q + 1) := by
  positivity

theorem seed_minor103 (q : ℝ) (hq : 0<q) : 0<4*q^3*(q + 1)^2*(q^4 + 3*q^3 + 8*q^2 + 12*q + 7) := by
  positivity

theorem seed_minor104 (q : ℝ) (hq : 0<q) : 0≤12*q^5*(q + 1)^5*(q^2 + 4)*(q^2 + 3*q + 1) := by
  positivity

theorem seed_minor105 (q : ℝ) (hq : 0<q) : 0<(2*q + 1)*(q^2 + 3*q + 1) := by
  positivity

theorem seed_minor106 (q : ℝ) (hq : 0<q) : 0<2*q*(q + 1)*(2*q + 1)*(7*q^4 + 18*q^3 + 23*q^2 + 18*q + 7) := by
  positivity

theorem seed_minor107 (q : ℝ) (hq : 0<q) : 0≤12*q^2*(q + 1)^4*(2*q + 1)*(q^2 + 1)*(q^2 + 3*q + 1) := by
  positivity

theorem seed_minor108 (q : ℝ) (hq : 0<q) : 0<2*q*(q + 1)*(q^2 + 3*q + 4) := by
  positivity

theorem seed_minor109 (q : ℝ) (hq : 0<q) : 0≤12*q^2*(q + 1)^4*(q^2 + 4) := by
  positivity

theorem seed_minor110 (q : ℝ) (hq : 0<q) : 0<(q + 1)*(q^2 + 3*q + 1) := by
  positivity

theorem seed_minor111 (q : ℝ) (hq : 0<q) : 0<4*q*(q + 1)^2*(q^4 + 3*q^3 + 8*q^2 + 12*q + 7) := by
  positivity

theorem seed_minor112 (q : ℝ) (hq : 0<q) : 0≤12*q^2*(q + 1)^5*(q^2 + 4)*(q^2 + 3*q + 1) := by
  positivity

theorem seed_minor113 (q : ℝ) (hq : 0<q) : 0<4*q*(q + 1) := by
  positivity

theorem seed_minor114 (q : ℝ) (hq : 0<q) : 0<(q + 1)*(2*q + 1) := by
  positivity

theorem seed_minor115 (q : ℝ) (hq : 0<q) : 0<2*q*(q + 1)^2*(2*q^2 + 7*q + 7) := by
  positivity

theorem seed_minor116 (q : ℝ) (hq : 0<q) : 0≤12*q^2*(q + 1)^5*(2*q^2 + 4*q + 1) := by
  positivity

theorem seed_minor117 (q : ℝ) (hq : 0<q) : 0<q*(2*q^2 + 9*q + 8) := by
  positivity

theorem seed_minor118 (q : ℝ) (hq : 0<q) : 0<2*q^2*(q + 1)*(14*q^4 + 51*q^3 + 70*q^2 + 52*q + 24) := by
  positivity

theorem seed_minor119 (q : ℝ) (hq : 0<q) : 0≤12*q^4*(q + 1)^4*(2*q^3 + 9*q^2 + 4*q + 4) := by
  positivity

theorem seed_minor120 (q : ℝ) (hq : 0<q) : 0<2*q + 1 := by
  positivity

theorem seed_minor121 (q : ℝ) (hq : 0<q) : 0<2*q*(q + 1)*(4*q^3 + 12*q^2 + 17*q + 14) := by
  positivity

theorem seed_minor122 (q : ℝ) (hq : 0<q) : 0≤12*q^2*(q + 1)^4*(2*q^3 + 9*q^2 + 4*q + 4) := by
  positivity

theorem seed_minor123 (q : ℝ) (hq : 0<q) : 0<q + 1 := by
  positivity

theorem seed_minor124 (q : ℝ) (hq : 0<q) : 0<2*q*(q + 1)^2*(q^2 + 4*q + 7) := by
  positivity

theorem seed_minor125 (q : ℝ) (hq : 0<q) : 0≤12*q^2*(q - 1)^2*(q + 1)^5 := by
  positivity

theorem seed_ordered_0_0 (q t : ℝ) (hq : 0<q) : ordered t (seed0 q t) (seed0 q t) := by
  constructor
  · rw [show det (seed0 q t) (seed0 q t)=0 by dsimp [seed0,mulX,det]; ring]
  · rw [show det (seed0 q t) (mulX t (seed0 q t))=(q^2*t^3 + 4*q^2*t^2 + q^2*t + 6*q*t^2 + 6*q*t + t^2 + 4*t + 1)^2*(1) by dsimp [seed0,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    exact seed_minor0 q hq

theorem seed_ordered_0_1 (q t : ℝ) (hq : 0<q) : ordered t (seed0 q t) (seed1 q t) := by
  constructor
  · rw [show det (seed0 q t) (seed1 q t)=(1)^2*(q^2 + 5*q + t*(8*q^2 + 12*q + t*(4*q^3 + 10*q^2 + 10*q + t*(4*q^3 + 12*q^2 + 8*q + t*(4*q^3 + 5*q^2 + q)) + 4) + 4) + 4) by dsimp [seed0,seed1,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ ((q + 1)*(q + 4)) (2*(q + 1)*(2*q + 1)) (q*(q + 1)) (4*(q + 1)*(q^2 + q + 1)) (2*q*(q + 1)*(q + 2)) (q*(q + 1)*(4*q + 1)) t
    · exact seed_minor1 q hq
    · convert_to 0<4*(q + 1)^2*(q^3 + q^2 + q + 3) using 1 <;> first | exact seed_minor2 q hq | ring
    · convert_to 0≤12*q*(q - 1)^2*(q + 1)^5 using 1 <;> first | exact seed_minor3 q hq | ring
    · ring
  · rw [show det (seed1 q t) (mulX t (seed0 q t))=(t)^2*(q^4 + 11*q^3 + 34*q^2 + 38*q + t*(8*q^4 + 52*q^3 + 92*q^2 + 56*q + t*(18*q^4 + 56*q^3 + 50*q^2 + 14*q + t*(8*q^4 + 12*q^3 + 4*q^2 + t*(q^4 + q^3)) + 2) + 8) + 14) by dsimp [seed0,seed1,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ ((q + 1)*(q^3 + 10*q^2 + 24*q + 14)) (2*(q + 1)*(2*q^3 + 11*q^2 + 12*q + 2)) (q^2*(q + 1)*(q + 4)) (2*(q + 1)*(8*q^3 + 15*q^2 + 6*q + 1)) (2*q^2*(q + 1)*(2*q + 1)) (q^3*(q + 1)) t
    · exact seed_minor4 q hq
    · convert_to 0<2*(q + 1)^2*(7*q^5 + 10*q^4 - 11*q^3 - 12*q^2 + 12*q + 6) using 1 <;> first | exact seed_minor5 q hq | ring
    · convert_to 0≤12*q^3*(q - 1)^2*(q + 1)^5 using 1 <;> first | exact seed_minor6 q hq | ring
    · ring

theorem seed_ordered_0_2 (q t : ℝ) (hq : 0<q) : ordered t (seed0 q t) (seed2 q t) := by
  constructor
  · rw [show det (seed0 q t) (seed2 q t)=(1)^2*(q^2 + 4*q + t*(8*q^2 + 12*q + t*(8*q^3 + 26*q^2 + 38*q + t*(8*q^3 + 28*q^2 + 16*q + t*(8*q^3 + 9*q^2 + 2*q)) + 14) + 8) + 2) by dsimp [seed0,seed2,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q^2 + 4*q + 2) (2*(2*q^2 + 3*q + 2)) (q*(q + 2)) (2*(4*q^3 + 12*q^2 + 17*q + 7)) (2*q*(2*q^2 + 7*q + 4)) (q*(8*q^2 + 9*q + 2)) t
    · exact seed_minor7 q hq
    · convert_to 0<2*(q + 1)*(4*q^4 + 16*q^3 + 33*q^2 + 32*q + 6) using 1 <;> first | exact seed_minor8 q hq | ring
    · convert_to 0≤12*q*(q + 1)^4*(4*q^3 + 4*q^2 + 9*q + 2) using 1 <;> first | exact seed_minor9 q hq | ring
    · ring
  · rw [show det (seed2 q t) (mulX t (seed0 q t))=(t)^2*(q^4 + 10*q^3 + 26*q^2 + 22*q + t*(8*q^4 + 44*q^3 + 64*q^2 + 28*q + t*(18*q^4 + 52*q^3 + 46*q^2 + 22*q + t*(8*q^4 + 12*q^3 + 8*q^2 + t*(q^4 + 2*q^3)) + 4) + 4) + 4) by dsimp [seed0,seed2,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ ((q + 2)*(q^3 + 8*q^2 + 10*q + 2)) (2*(2*q^4 + 11*q^3 + 16*q^2 + 7*q + 1)) (q^2*(q^2 + 4*q + 2)) (2*(8*q^4 + 22*q^3 + 21*q^2 + 11*q + 2)) (2*q^2*(2*q^2 + 3*q + 2)) (q^3*(q + 2)) t
    · exact seed_minor10 q hq
    · convert_to 0<2*(q + 1)*(14*q^6 + 65*q^5 + 144*q^4 + 202*q^3 + 162*q^2 + 54*q + 6) using 1 <;> first | exact seed_minor11 q hq | ring
    · convert_to 0≤12*q^3*(q + 1)^4*(4*q^3 + 4*q^2 + 9*q + 2) using 1 <;> first | exact seed_minor12 q hq | ring
    · ring

theorem seed_ordered_0_3 (q t : ℝ) (hq : 0<q) : ordered t (seed0 q t) (seed3 q t) := by
  constructor
  · rw [show det (seed0 q t) (seed3 q t)=(1)^2*(q^2 + 3*q + t*(8*q^2 + 12*q + t*(12*q^3 + 36*q^2 + 48*q + t*(12*q^3 + 44*q^2 + 36*q + t*(12*q^3 + 19*q^2 + 9*q + 1) + 8) + 18) + 8) + 1) by dsimp [seed0,seed3,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q^2 + 3*q + 1) (2*(2*q^2 + 3*q + 2)) (q^2 + 3*q + 1) (2*(6*q^3 + 17*q^2 + 21*q + 8)) (2*(3*q + 2)*(q^2 + 3*q + 1)) (12*q^3 + 19*q^2 + 9*q + 1) t
    · exact seed_minor13 q hq
    · convert_to 0<6*q*(q + 1)*(2*q^3 + 7*q^2 + 11*q + 7) using 1 <;> first | exact seed_minor14 q hq | ring
    · convert_to 0≤108*q^2*(q + 1)^4*(q^2 + q + 1) using 1 <;> first | exact seed_minor15 q hq | ring
    · ring
  · rw [show det (seed3 q t) (mulX t (seed0 q t))=(t)^2*(q^4 + 9*q^3 + 19*q^2 + 12*q + t*(8*q^4 + 36*q^3 + 44*q^2 + 12*q + t*(18*q^4 + 48*q^3 + 36*q^2 + 12*q + t*(8*q^4 + 12*q^3 + 8*q^2 + t*(q^4 + 3*q^3 + q^2))))) by dsimp [seed0,seed3,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q*(q^3 + 9*q^2 + 19*q + 12)) (2*q*(2*q + 3)*(q^2 + 3*q + 1)) (q^2*(q^2 + 3*q + 1)) (2*q*(8*q^3 + 21*q^2 + 17*q + 6)) (2*q^2*(2*q^2 + 3*q + 2)) (q^2*(q^2 + 3*q + 1)) t
    · exact seed_minor16 q hq
    · convert_to 0<6*q^2*(q + 1)*(7*q^4 + 29*q^3 + 49*q^2 + 44*q + 18) using 1 <;> first | exact seed_minor17 q hq | ring
    · convert_to 0≤108*q^4*(q + 1)^4*(q^2 + q + 1) using 1 <;> first | exact seed_minor18 q hq | ring
    · ring

theorem seed_ordered_0_4 (q t : ℝ) (hq : 0<q) : ordered t (seed0 q t) (seed4 q t) := by
  constructor
  · rw [show det (seed0 q t) (seed4 q t)=(1)^2*(q^3 + 3*q^2 + q + t*(8*q^3 + 12*q^2 + 8*q + t*(12*q^4 + 36*q^3 + 48*q^2 + 18*q + t*(12*q^4 + 44*q^3 + 36*q^2 + 8*q + t*(12*q^4 + 19*q^3 + 9*q^2 + q))))) by dsimp [seed0,seed4,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q*(q^2 + 3*q + 1)) (2*q*(2*q^2 + 3*q + 2)) (q*(q^2 + 3*q + 1)) (2*q*(6*q^3 + 17*q^2 + 21*q + 8)) (2*q*(3*q + 2)*(q^2 + 3*q + 1)) (q*(12*q^3 + 19*q^2 + 9*q + 1)) t
    · exact seed_minor19 q hq
    · convert_to 0<6*q^3*(q + 1)*(2*q^3 + 7*q^2 + 11*q + 7) using 1 <;> first | exact seed_minor20 q hq | ring
    · convert_to 0≤108*q^5*(q + 1)^4*(q^2 + q + 1) using 1 <;> first | exact seed_minor21 q hq | ring
    · ring
  · rw [show det (seed4 q t) (mulX t (seed0 q t))=(t)^2*(q^5 + 9*q^4 + 19*q^3 + 12*q^2 + t*(8*q^5 + 36*q^4 + 44*q^3 + 12*q^2 + t*(18*q^5 + 48*q^4 + 36*q^3 + 12*q^2 + t*(8*q^5 + 12*q^4 + 8*q^3 + t*(q^5 + 3*q^4 + q^3))))) by dsimp [seed0,seed4,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q^2*(q^3 + 9*q^2 + 19*q + 12)) (2*q^2*(2*q + 3)*(q^2 + 3*q + 1)) (q^3*(q^2 + 3*q + 1)) (2*q^2*(8*q^3 + 21*q^2 + 17*q + 6)) (2*q^3*(2*q^2 + 3*q + 2)) (q^3*(q^2 + 3*q + 1)) t
    · exact seed_minor22 q hq
    · convert_to 0<6*q^4*(q + 1)*(7*q^4 + 29*q^3 + 49*q^2 + 44*q + 18) using 1 <;> first | exact seed_minor23 q hq | ring
    · convert_to 0≤108*q^7*(q + 1)^4*(q^2 + q + 1) using 1 <;> first | exact seed_minor24 q hq | ring
    · ring

theorem seed_ordered_0_5 (q t : ℝ) (hq : 0<q) : ordered t (seed0 q t) (seed5 q t) := by
  constructor
  · rw [show det (seed0 q t) (seed5 q t)=(1)^2*(2*q^2 + q + t*(8*q^3 + 12*q^2 + 8*q + t*(4*q^5 + 22*q^4 + 46*q^3 + 52*q^2 + 18*q + t*(4*q^5 + 28*q^4 + 64*q^3 + 44*q^2 + 8*q + t*(4*q^5 + 22*q^4 + 26*q^3 + 10*q^2 + q))))) by dsimp [seed0,seed5,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q*(2*q + 1)) (2*q*(2*q^2 + 3*q + 2)) (q*(2*q^2 + 4*q + 1)) (2*q*(2*q^4 + 11*q^3 + 21*q^2 + 22*q + 8)) (2*q*(q^4 + 7*q^3 + 16*q^2 + 11*q + 2)) (q*(2*q + 1)*(2*q^3 + 10*q^2 + 8*q + 1)) t
    · exact seed_minor25 q hq
    · convert_to 0<2*q^3*(q + 1)*(4*q^3 + 12*q^2 + 17*q + 14) using 1 <;> first | exact seed_minor26 q hq | ring
    · convert_to 0≤12*q^5*(q + 1)^4*(2*q^3 + 9*q^2 + 4*q + 4) using 1 <;> first | exact seed_minor27 q hq | ring
    · ring
  · rw [show det (seed5 q t) (mulX t (seed0 q t))=(t)^2*(2*q^4 + 9*q^3 + 8*q^2 + t*(16*q^4 + 28*q^3 + 8*q^2 + t*(14*q^5 + 38*q^4 + 26*q^3 + 8*q^2 + t*(8*q^5 + 12*q^4 + 8*q^3 + t*(2*q^5 + 4*q^4 + q^3))))) by dsimp [seed0,seed5,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q^2*(2*q^2 + 9*q + 8)) (2*q^2*(4*q^2 + 7*q + 2)) (q^3*(2*q + 1)) (2*q^2*(7*q^3 + 17*q^2 + 12*q + 4)) (2*q^3*(2*q^2 + 3*q + 2)) (q^3*(2*q^2 + 4*q + 1)) t
    · exact seed_minor28 q hq
    · convert_to 0<2*q^4*(q + 1)*(14*q^4 + 51*q^3 + 70*q^2 + 52*q + 24) using 1 <;> first | exact seed_minor29 q hq | ring
    · convert_to 0≤12*q^7*(q + 1)^4*(2*q^3 + 9*q^2 + 4*q + 4) using 1 <;> first | exact seed_minor30 q hq | ring
    · ring

theorem seed_ordered_0_6 (q t : ℝ) (hq : 0<q) : ordered t (seed0 q t) (seed6 q t) := by
  constructor
  · rw [show det (seed0 q t) (seed6 q t)=(1)^2*(q^2 + q + t*(4*q^3 + 12*q^2 + 8*q + t*(2*q^5 + 14*q^4 + 50*q^3 + 56*q^2 + 18*q + t*(8*q^5 + 56*q^4 + 92*q^3 + 52*q^2 + 8*q + t*(14*q^5 + 38*q^4 + 34*q^3 + 11*q^2 + q))))) by dsimp [seed0,seed6,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q*(q + 1)) (2*q*(q + 1)*(q + 2)) (q*(q + 1)*(4*q + 1)) (2*q*(q + 1)*(q^3 + 6*q^2 + 15*q + 8)) (2*q*(q + 1)*(2*q^3 + 12*q^2 + 11*q + 2)) (q*(q + 1)*(14*q^3 + 24*q^2 + 10*q + 1)) t
    · exact seed_minor31 q hq
    · convert_to 0<2*q^3*(q + 1)^2*(q^2 + 4*q + 7) using 1 <;> first | exact seed_minor32 q hq | ring
    · convert_to 0≤12*q^5*(q - 1)^2*(q + 1)^5 using 1 <;> first | exact seed_minor33 q hq | ring
    · ring
  · rw [show det (seed6 q t) (mulX t (seed0 q t))=(t)^2*(q^4 + 5*q^3 + 4*q^2 + t*(8*q^4 + 12*q^3 + 4*q^2 + t*(4*q^5 + 10*q^4 + 10*q^3 + 4*q^2 + t*(4*q^5 + 12*q^4 + 8*q^3 + t*(4*q^5 + 5*q^4 + q^3))))) by dsimp [seed0,seed6,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q^2*(q + 1)*(q + 4)) (2*q^2*(q + 1)*(2*q + 1)) (q^3*(q + 1)) (4*q^2*(q + 1)*(q^2 + q + 1)) (2*q^3*(q + 1)*(q + 2)) (q^3*(q + 1)*(4*q + 1)) t
    · exact seed_minor34 q hq
    · convert_to 0<4*q^4*(q + 1)^2*(q^3 + q^2 + q + 3) using 1 <;> first | exact seed_minor35 q hq | ring
    · convert_to 0≤12*q^7*(q - 1)^2*(q + 1)^5 using 1 <;> first | exact seed_minor36 q hq | ring
    · ring

theorem seed_ordered_0_7 (q t : ℝ) (hq : 0<q) : ordered t (seed0 q t) (seed7 q t) := by
  constructor
  · rw [show det (seed0 q t) (seed7 q t)=(q^2*t^3 + 4*q^2*t^2 + q^2*t + 6*q*t^2 + 6*q*t + t^2 + 4*t + 1)^2*(q) by dsimp [seed0,seed7,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    exact seed_minor37 q hq
  · rw [show det (seed7 q t) (mulX t (seed0 q t))=0 by dsimp [seed0,seed7,mulX,det]; ring]

theorem seed_ordered_1_1 (q t : ℝ) (hq : 0<q) : ordered t (seed1 q t) (seed1 q t) := by
  constructor
  · rw [show det (seed1 q t) (seed1 q t)=0 by dsimp [seed1,mulX,det]; ring]
  · rw [show det (seed1 q t) (mulX t (seed1 q t))=(t*(q + 1)*(q*t^2 + 4*q*t + q + 2*t + 4))^2*(1) by dsimp [seed1,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    exact seed_minor0 q hq

theorem seed_ordered_1_2 (q t : ℝ) (hq : 0<q) : ordered t (seed1 q t) (seed2 q t) := by
  constructor
  · rw [show det (seed1 q t) (seed2 q t)=(t)^2*(4*q^3 + 16*q^2 + 24*q + t*(4*q^3 + 16*q^2 + 12*q + t*(4*q^3 + 4*q^2)) + 12) by dsimp [seed1,seed2,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram2 _ (4*(q + 1)*(q^2 + 3*q + 3)) (2*q*(q + 1)*(q + 3)) (4*q^2*(q + 1)) t
    · exact seed_minor38 q hq
    · convert_to 0≤12*q^2*(q + 1)^4 using 1 <;> first | exact seed_minor39 q hq | ring
    · ring
  · rw [show det (seed2 q t) (mulX t (seed1 q t))=(t)^2*(q^4 + 9*q^3 + 26*q^2 + 26*q + t*(8*q^4 + 44*q^3 + 68*q^2 + 40*q + t*(18*q^4 + 56*q^3 + 64*q^2 + 34*q + t*(8*q^4 + 20*q^3 + 20*q^2 + 8*q + t*(q^4 + 3*q^3 + 2*q^2)) + 8) + 8) + 8) by dsimp [seed1,seed2,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ ((q + 1)*(q + 4)*(q^2 + 4*q + 2)) (2*(q + 1)*(2*q + 1)*(q^2 + 4*q + 2)) (q*(q + 1)*(q^2 + 4*q + 2)) (2*(q + 1)^2*(8*q^2 + 7*q + 4)) (2*q*(q + 1)*(2*q^2 + 3*q + 2)) (q^2*(q + 1)*(q + 2)) t
    · exact seed_minor40 q hq
    · convert_to 0<2*(q + 1)^2*(q^2 + 4*q + 2)*(7*q^3 + 21*q^2 + 24*q + 12) using 1 <;> first | exact seed_minor41 q hq | ring
    · convert_to 0≤12*q^3*(q + 1)^5*(q^2 + 4*q + 2) using 1 <;> first | exact seed_minor42 q hq | ring
    · ring

theorem seed_ordered_1_3 (q t : ℝ) (hq : 0<q) : ordered t (seed1 q t) (seed3 q t) := by
  constructor
  · rw [show det (seed1 q t) (seed3 q t)=(t)^2*(8*q^3 + 26*q^2 + 32*q + t*(8*q^3 + 32*q^2 + 32*q + t*(8*q^3 + 14*q^2 + 8*q + 2) + 8) + 14) by dsimp [seed1,seed3,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram2 _ (2*(q + 1)*(4*q^2 + 9*q + 7)) (4*(q + 1)*(q^2 + 3*q + 1)) (2*(q + 1)*(4*q^2 + 3*q + 1)) t
    · exact seed_minor43 q hq
    · convert_to 0≤12*(q + 1)^4*(4*q^2 + 1) using 1 <;> first | exact seed_minor44 q hq | ring
    · ring
  · rw [show det (seed3 q t) (mulX t (seed1 q t))=(t)^2*(q^4 + 8*q^3 + 20*q^2 + 17*q + t*(8*q^4 + 36*q^3 + 48*q^2 + 24*q + t*(18*q^4 + 52*q^3 + 52*q^2 + 22*q + t*(8*q^4 + 20*q^3 + 20*q^2 + 8*q + t*(q^4 + 4*q^3 + 4*q^2 + q)) + 4) + 4) + 4) by dsimp [seed1,seed3,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ ((q + 1)*(q + 4)*(q^2 + 3*q + 1)) (2*(q + 1)*(2*q + 1)*(q^2 + 3*q + 1)) (q*(q + 1)*(q^2 + 3*q + 1)) (4*(q + 1)^2*(4*q^2 + 3*q + 1)) (2*q*(q + 1)*(2*q^2 + 3*q + 2)) (q*(q + 1)*(q^2 + 3*q + 1)) t
    · exact seed_minor45 q hq
    · convert_to 0<4*(q + 1)^2*(q^2 + 3*q + 1)*(7*q^3 + 15*q^2 + 10*q + 3) using 1 <;> first | exact seed_minor46 q hq | ring
    · convert_to 0≤12*q*(q + 1)^5*(4*q^2 + 1)*(q^2 + 3*q + 1) using 1 <;> first | exact seed_minor47 q hq | ring
    · ring

theorem seed_ordered_1_4 (q t : ℝ) (hq : 0<q) : ordered t (seed1 q t) (seed4 q t) := by
  constructor
  · rw [show det (seed1 q t) (seed4 q t)=(t)^2*(8*q^4 + 26*q^3 + 32*q^2 + 14*q + t*(8*q^4 + 32*q^3 + 32*q^2 + 8*q + t*(8*q^4 + 14*q^3 + 8*q^2 + 2*q))) by dsimp [seed1,seed4,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram2 _ (2*q*(q + 1)*(4*q^2 + 9*q + 7)) (4*q*(q + 1)*(q^2 + 3*q + 1)) (2*q*(q + 1)*(4*q^2 + 3*q + 1)) t
    · exact seed_minor48 q hq
    · convert_to 0≤12*q^2*(q + 1)^4*(4*q^2 + 1) using 1 <;> first | exact seed_minor49 q hq | ring
    · ring
  · rw [show det (seed4 q t) (mulX t (seed1 q t))=(t)^2*(q^5 + 8*q^4 + 20*q^3 + 17*q^2 + 4*q + t*(8*q^5 + 36*q^4 + 48*q^3 + 24*q^2 + 4*q + t*(18*q^5 + 52*q^4 + 52*q^3 + 22*q^2 + 4*q + t*(8*q^5 + 20*q^4 + 20*q^3 + 8*q^2 + t*(q^5 + 4*q^4 + 4*q^3 + q^2))))) by dsimp [seed1,seed4,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q*(q + 1)*(q + 4)*(q^2 + 3*q + 1)) (2*q*(q + 1)*(2*q + 1)*(q^2 + 3*q + 1)) (q^2*(q + 1)*(q^2 + 3*q + 1)) (4*q*(q + 1)^2*(4*q^2 + 3*q + 1)) (2*q^2*(q + 1)*(2*q^2 + 3*q + 2)) (q^2*(q + 1)*(q^2 + 3*q + 1)) t
    · exact seed_minor50 q hq
    · convert_to 0<4*q^2*(q + 1)^2*(q^2 + 3*q + 1)*(7*q^3 + 15*q^2 + 10*q + 3) using 1 <;> first | exact seed_minor51 q hq | ring
    · convert_to 0≤12*q^4*(q + 1)^5*(4*q^2 + 1)*(q^2 + 3*q + 1) using 1 <;> first | exact seed_minor52 q hq | ring
    · ring

theorem seed_ordered_1_5 (q t : ℝ) (hq : 0<q) : ordered t (seed1 q t) (seed5 q t) := by
  constructor
  · rw [show det (seed1 q t) (seed5 q t)=(t)^2*(4*q^5 + 18*q^4 + 34*q^3 + 34*q^2 + 14*q + t*(4*q^5 + 24*q^4 + 52*q^3 + 40*q^2 + 8*q + t*(4*q^5 + 18*q^4 + 22*q^3 + 10*q^2 + 2*q))) by dsimp [seed1,seed5,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram2 _ (2*q*(q + 1)*(2*q^3 + 7*q^2 + 10*q + 7)) (2*q*(q + 1)*(q^3 + 5*q^2 + 8*q + 2)) (2*q*(q + 1)*(2*q^3 + 7*q^2 + 4*q + 1)) t
    · exact seed_minor53 q hq
    · convert_to 0≤12*q^2*(q + 1)^4*(q^4 + 4*q^3 + 3*q^2 + 1) using 1 <;> first | exact seed_minor54 q hq | ring
    · ring
  · rw [show det (seed5 q t) (mulX t (seed1 q t))=(t)^2*(2*q^4 + 11*q^3 + 13*q^2 + 4*q + t*(16*q^4 + 32*q^3 + 20*q^2 + 4*q + t*(14*q^5 + 40*q^4 + 40*q^3 + 18*q^2 + 4*q + t*(8*q^5 + 20*q^4 + 20*q^3 + 8*q^2 + t*(2*q^5 + 6*q^4 + 5*q^3 + q^2))))) by dsimp [seed1,seed5,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q*(q + 1)*(q + 4)*(2*q + 1)) (2*q*(q + 1)*(2*q + 1)^2) (q^2*(q + 1)*(2*q + 1)) (2*q*(q + 1)^2*(7*q^2 + 4*q + 2)) (2*q^2*(q + 1)*(2*q^2 + 3*q + 2)) (q^2*(q + 1)*(2*q^2 + 4*q + 1)) t
    · exact seed_minor55 q hq
    · convert_to 0<2*q^2*(q + 1)^2*(2*q + 1)*(7*q^4 + 23*q^3 + 26*q^2 + 14*q + 6) using 1 <;> first | exact seed_minor56 q hq | ring
    · convert_to 0≤12*q^4*(q + 1)^5*(2*q + 1)*(q^4 + 4*q^3 + 3*q^2 + 1) using 1 <;> first | exact seed_minor57 q hq | ring
    · ring

theorem seed_ordered_1_6 (q t : ℝ) (hq : 0<q) : ordered t (seed1 q t) (seed6 q t) := by
  constructor
  · rw [show det (seed1 q t) (seed6 q t)=(t*(q + 1))^2*(2*q^3 + 8*q^2 + 14*q + t*(8*q^3 + 32*q^2 + 8*q + t*(14*q^3 + 8*q^2 + 2*q))) by dsimp [seed1,seed6,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram2 _ (2*q*(q^2 + 4*q + 7)) (4*q*(q^2 + 4*q + 1)) (2*q*(7*q^2 + 4*q + 1)) t
    · exact seed_minor58 q hq
    · convert_to 0≤12*q^2*(q - 1)^2*(q + 1)^2 using 1 <;> first | exact seed_minor59 q hq | ring
    · ring
  · rw [show det (seed6 q t) (mulX t (seed1 q t))=(t*(q + 1))^2*(q^2 + 4*q + t*(8*q^2 + 4*q + t*(4*q^3 + 6*q^2 + 4*q + t*(4*q^3 + 8*q^2 + t*(4*q^3 + q^2))))) by dsimp [seed1,seed6,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q*(q + 4)) (2*q*(2*q + 1)) (q^2) (4*q*(q^2 + q + 1)) (2*q^2*(q + 2)) (q^2*(4*q + 1)) t
    · exact seed_minor60 q hq
    · convert_to 0<4*q^2*(q^3 + q^2 + q + 3) using 1 <;> first | exact seed_minor61 q hq | ring
    · convert_to 0≤12*q^4*(q - 1)^2*(q + 1)^2 using 1 <;> first | exact seed_minor62 q hq | ring
    · ring

theorem seed_ordered_1_7 (q t : ℝ) (hq : 0<q) : ordered t (seed1 q t) (seed7 q t) := by
  constructor
  · rw [show det (seed1 q t) (seed7 q t)=(t)^2*(q^5 + 11*q^4 + 34*q^3 + 38*q^2 + 14*q + t*(8*q^5 + 52*q^4 + 92*q^3 + 56*q^2 + 8*q + t*(18*q^5 + 56*q^4 + 50*q^3 + 14*q^2 + 2*q + t*(8*q^5 + 12*q^4 + 4*q^3 + t*(q^5 + q^4))))) by dsimp [seed1,seed7,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q*(q + 1)*(q^3 + 10*q^2 + 24*q + 14)) (2*q*(q + 1)*(2*q^3 + 11*q^2 + 12*q + 2)) (q^3*(q + 1)*(q + 4)) (2*q*(q + 1)*(8*q^3 + 15*q^2 + 6*q + 1)) (2*q^3*(q + 1)*(2*q + 1)) (q^4*(q + 1)) t
    · exact seed_minor63 q hq
    · convert_to 0<2*q^2*(q + 1)^2*(7*q^5 + 10*q^4 - 11*q^3 - 12*q^2 + 12*q + 6) using 1 <;> first | exact seed_minor64 q hq | ring
    · convert_to 0≤12*q^6*(q - 1)^2*(q + 1)^5 using 1 <;> first | exact seed_minor65 q hq | ring
    · ring
  · rw [show det (seed7 q t) (mulX t (seed1 q t))=(t)^2*(q^3 + 5*q^2 + 4*q + t*(8*q^3 + 12*q^2 + 4*q + t*(4*q^4 + 10*q^3 + 10*q^2 + 4*q + t*(4*q^4 + 12*q^3 + 8*q^2 + t*(4*q^4 + 5*q^3 + q^2))))) by dsimp [seed1,seed7,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q*(q + 1)*(q + 4)) (2*q*(q + 1)*(2*q + 1)) (q^2*(q + 1)) (4*q*(q + 1)*(q^2 + q + 1)) (2*q^2*(q + 1)*(q + 2)) (q^2*(q + 1)*(4*q + 1)) t
    · exact seed_minor66 q hq
    · convert_to 0<4*q^2*(q + 1)^2*(q^3 + q^2 + q + 3) using 1 <;> first | exact seed_minor67 q hq | ring
    · convert_to 0≤12*q^4*(q - 1)^2*(q + 1)^5 using 1 <;> first | exact seed_minor68 q hq | ring
    · ring

theorem seed_ordered_2_2 (q t : ℝ) (hq : 0<q) : ordered t (seed2 q t) (seed2 q t) := by
  constructor
  · rw [show det (seed2 q t) (seed2 q t)=0 by dsimp [seed2,mulX,det]; ring]
  · rw [show det (seed2 q t) (mulX t (seed2 q t))=(t*(q^2*t^2 + 4*q^2*t + q^2 + 2*q*t^2 + 6*q*t + 4*q + 4*t + 2))^2*(1) by dsimp [seed2,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    exact seed_minor0 q hq

theorem seed_ordered_2_3 (q t : ℝ) (hq : 0<q) : ordered t (seed2 q t) (seed3 q t) := by
  constructor
  · rw [show det (seed2 q t) (seed3 q t)=(t)^2*(4*q^3 + 10*q^2 + 10*q + t*(4*q^3 + 16*q^2 + 16*q + t*(4*q^3 + 10*q^2 + 10*q + 4) + 4) + 4) by dsimp [seed2,seed3,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram2 _ (2*(q + 1)*(2*q^2 + 3*q + 2)) (2*(q + 1)*(q^2 + 3*q + 1)) (2*(q + 1)*(2*q^2 + 3*q + 2)) t
    · exact seed_minor69 q hq
    · convert_to 0≤12*(q + 1)^4*(q^2 + 1) using 1 <;> first | exact seed_minor70 q hq | ring
    · ring
  · rw [show det (seed3 q t) (mulX t (seed2 q t))=(t)^2*(q^4 + 7*q^3 + 15*q^2 + 10*q + t*(8*q^4 + 36*q^3 + 52*q^2 + 36*q + t*(18*q^4 + 56*q^3 + 74*q^2 + 44*q + t*(8*q^4 + 28*q^3 + 32*q^2 + 16*q + t*(q^4 + 5*q^3 + 7*q^2 + 2*q)) + 14) + 8) + 2) by dsimp [seed2,seed3,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ ((q^2 + 3*q + 1)*(q^2 + 4*q + 2)) (2*(q^2 + 3*q + 1)*(2*q^2 + 3*q + 2)) (q*(q + 2)*(q^2 + 3*q + 1)) (2*(8*q^4 + 23*q^3 + 30*q^2 + 20*q + 7)) (2*q*(q + 2)*(2*q^2 + 3*q + 2)) (q*(q + 2)*(q^2 + 3*q + 1)) t
    · exact seed_minor71 q hq
    · convert_to 0<2*(q + 1)*(q^2 + 3*q + 1)*(7*q^4 + 17*q^3 + 19*q^2 + 14*q + 6) using 1 <;> first | exact seed_minor72 q hq | ring
    · convert_to 0≤12*q*(q + 1)^4*(q + 2)*(q^2 + 1)*(q^2 + 3*q + 1) using 1 <;> first | exact seed_minor73 q hq | ring
    · ring

theorem seed_ordered_2_4 (q t : ℝ) (hq : 0<q) : ordered t (seed2 q t) (seed4 q t) := by
  constructor
  · rw [show det (seed2 q t) (seed4 q t)=(t)^2*(4*q^4 + 10*q^3 + 10*q^2 + 4*q + t*(4*q^4 + 16*q^3 + 16*q^2 + 4*q + t*(4*q^4 + 10*q^3 + 10*q^2 + 4*q))) by dsimp [seed2,seed4,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram2 _ (2*q*(q + 1)*(2*q^2 + 3*q + 2)) (2*q*(q + 1)*(q^2 + 3*q + 1)) (2*q*(q + 1)*(2*q^2 + 3*q + 2)) t
    · exact seed_minor74 q hq
    · convert_to 0≤12*q^2*(q + 1)^4*(q^2 + 1) using 1 <;> first | exact seed_minor75 q hq | ring
    · ring
  · rw [show det (seed4 q t) (mulX t (seed2 q t))=(t)^2*(q^5 + 7*q^4 + 15*q^3 + 10*q^2 + 2*q + t*(8*q^5 + 36*q^4 + 52*q^3 + 36*q^2 + 8*q + t*(18*q^5 + 56*q^4 + 74*q^3 + 44*q^2 + 14*q + t*(8*q^5 + 28*q^4 + 32*q^3 + 16*q^2 + t*(q^5 + 5*q^4 + 7*q^3 + 2*q^2))))) by dsimp [seed2,seed4,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q*(q^2 + 3*q + 1)*(q^2 + 4*q + 2)) (2*q*(q^2 + 3*q + 1)*(2*q^2 + 3*q + 2)) (q^2*(q + 2)*(q^2 + 3*q + 1)) (2*q*(8*q^4 + 23*q^3 + 30*q^2 + 20*q + 7)) (2*q^2*(q + 2)*(2*q^2 + 3*q + 2)) (q^2*(q + 2)*(q^2 + 3*q + 1)) t
    · exact seed_minor76 q hq
    · convert_to 0<2*q^2*(q + 1)*(q^2 + 3*q + 1)*(7*q^4 + 17*q^3 + 19*q^2 + 14*q + 6) using 1 <;> first | exact seed_minor77 q hq | ring
    · convert_to 0≤12*q^4*(q + 1)^4*(q + 2)*(q^2 + 1)*(q^2 + 3*q + 1) using 1 <;> first | exact seed_minor78 q hq | ring
    · ring

theorem seed_ordered_2_5 (q t : ℝ) (hq : 0<q) : ordered t (seed2 q t) (seed5 q t) := by
  constructor
  · rw [show det (seed2 q t) (seed5 q t)=(t)^2*(4*q^5 + 14*q^4 + 20*q^3 + 14*q^2 + 4*q + t*(4*q^5 + 20*q^4 + 32*q^3 + 20*q^2 + 4*q + t*(4*q^5 + 14*q^4 + 20*q^3 + 14*q^2 + 4*q))) by dsimp [seed2,seed5,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram2 _ (2*q*(q + 1)^2*(2*q^2 + 3*q + 2)) (2*q*(q + 1)^2*(q^2 + 3*q + 1)) (2*q*(q + 1)^2*(2*q^2 + 3*q + 2)) t
    · exact seed_minor79 q hq
    · convert_to 0≤12*q^2*(q + 1)^6*(q^2 + 1) using 1 <;> first | exact seed_minor80 q hq | ring
    · ring
  · rw [show det (seed5 q t) (mulX t (seed2 q t))=(t)^2*(2*q^4 + 9*q^3 + 8*q^2 + 2*q + t*(16*q^4 + 32*q^3 + 28*q^2 + 8*q + t*(14*q^5 + 42*q^4 + 62*q^3 + 42*q^2 + 14*q + t*(8*q^5 + 28*q^4 + 32*q^3 + 16*q^2 + t*(2*q^5 + 8*q^4 + 9*q^3 + 2*q^2))))) by dsimp [seed2,seed5,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q*(2*q + 1)*(q^2 + 4*q + 2)) (2*q*(2*q + 1)*(2*q^2 + 3*q + 2)) (q^2*(q + 2)*(2*q + 1)) (2*q*(q^2 + q + 1)*(7*q^2 + 12*q + 7)) (2*q^2*(q + 2)*(2*q^2 + 3*q + 2)) (q^2*(q + 2)*(2*q^2 + 4*q + 1)) t
    · exact seed_minor81 q hq
    · convert_to 0<2*q^2*(q + 1)^2*(2*q + 1)*(7*q^4 + 17*q^3 + 19*q^2 + 14*q + 6) using 1 <;> first | exact seed_minor82 q hq | ring
    · convert_to 0≤12*q^4*(q + 1)^6*(q + 2)*(2*q + 1)*(q^2 + 1) using 1 <;> first | exact seed_minor83 q hq | ring
    · ring

theorem seed_ordered_2_6 (q t : ℝ) (hq : 0<q) : ordered t (seed2 q t) (seed6 q t) := by
  constructor
  · rw [show det (seed2 q t) (seed6 q t)=(t)^2*(2*q^5 + 10*q^4 + 22*q^3 + 18*q^2 + 4*q + t*(8*q^5 + 40*q^4 + 52*q^3 + 24*q^2 + 4*q + t*(14*q^5 + 34*q^4 + 34*q^3 + 18*q^2 + 4*q))) by dsimp [seed2,seed6,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram2 _ (2*q*(q + 1)*(q^3 + 4*q^2 + 7*q + 2)) (2*q*(q + 1)*(2*q^3 + 8*q^2 + 5*q + 1)) (2*q*(q + 1)*(7*q^3 + 10*q^2 + 7*q + 2)) t
    · exact seed_minor84 q hq
    · convert_to 0≤12*q^2*(q + 1)^4*(q^4 + 3*q^2 + 4*q + 1) using 1 <;> first | exact seed_minor85 q hq | ring
    · ring
  · rw [show det (seed6 q t) (mulX t (seed2 q t))=(t)^2*(q^4 + 5*q^3 + 6*q^2 + 2*q + t*(8*q^4 + 20*q^3 + 20*q^2 + 8*q + t*(4*q^5 + 18*q^4 + 40*q^3 + 40*q^2 + 14*q + t*(4*q^5 + 20*q^4 + 32*q^3 + 16*q^2 + t*(4*q^5 + 13*q^4 + 11*q^3 + 2*q^2))))) by dsimp [seed2,seed6,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q*(q + 1)*(q^2 + 4*q + 2)) (2*q*(q + 1)*(2*q^2 + 3*q + 2)) (q^2*(q + 1)*(q + 2)) (2*q*(q + 1)^2*(2*q^2 + 4*q + 7)) (2*q^2*(q + 1)*(q + 2)^2) (q^2*(q + 1)*(q + 2)*(4*q + 1)) t
    · exact seed_minor86 q hq
    · convert_to 0<2*q^2*(q + 1)^2*(2*q^5 + 6*q^4 + 15*q^3 + 29*q^2 + 26*q + 6) using 1 <;> first | exact seed_minor87 q hq | ring
    · convert_to 0≤12*q^4*(q + 1)^5*(q + 2)*(q^4 + 3*q^2 + 4*q + 1) using 1 <;> first | exact seed_minor88 q hq | ring
    · ring

theorem seed_ordered_2_7 (q t : ℝ) (hq : 0<q) : ordered t (seed2 q t) (seed7 q t) := by
  constructor
  · rw [show det (seed2 q t) (seed7 q t)=(t)^2*(q^5 + 10*q^4 + 26*q^3 + 22*q^2 + 4*q + t*(8*q^5 + 44*q^4 + 64*q^3 + 28*q^2 + 4*q + t*(18*q^5 + 52*q^4 + 46*q^3 + 22*q^2 + 4*q + t*(8*q^5 + 12*q^4 + 8*q^3 + t*(q^5 + 2*q^4))))) by dsimp [seed2,seed7,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q*(q + 2)*(q^3 + 8*q^2 + 10*q + 2)) (2*q*(2*q^4 + 11*q^3 + 16*q^2 + 7*q + 1)) (q^3*(q^2 + 4*q + 2)) (2*q*(8*q^4 + 22*q^3 + 21*q^2 + 11*q + 2)) (2*q^3*(2*q^2 + 3*q + 2)) (q^4*(q + 2)) t
    · exact seed_minor89 q hq
    · convert_to 0<2*q^2*(q + 1)*(14*q^6 + 65*q^5 + 144*q^4 + 202*q^3 + 162*q^2 + 54*q + 6) using 1 <;> first | exact seed_minor90 q hq | ring
    · convert_to 0≤12*q^6*(q + 1)^4*(4*q^3 + 4*q^2 + 9*q + 2) using 1 <;> first | exact seed_minor91 q hq | ring
    · ring
  · rw [show det (seed7 q t) (mulX t (seed2 q t))=(t)^2*(q^3 + 4*q^2 + 2*q + t*(8*q^3 + 12*q^2 + 8*q + t*(8*q^4 + 26*q^3 + 38*q^2 + 14*q + t*(8*q^4 + 28*q^3 + 16*q^2 + t*(8*q^4 + 9*q^3 + 2*q^2))))) by dsimp [seed2,seed7,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q*(q^2 + 4*q + 2)) (2*q*(2*q^2 + 3*q + 2)) (q^2*(q + 2)) (2*q*(4*q^3 + 12*q^2 + 17*q + 7)) (2*q^2*(2*q^2 + 7*q + 4)) (q^2*(8*q^2 + 9*q + 2)) t
    · exact seed_minor92 q hq
    · convert_to 0<2*q^2*(q + 1)*(4*q^4 + 16*q^3 + 33*q^2 + 32*q + 6) using 1 <;> first | exact seed_minor93 q hq | ring
    · convert_to 0≤12*q^4*(q + 1)^4*(4*q^3 + 4*q^2 + 9*q + 2) using 1 <;> first | exact seed_minor94 q hq | ring
    · ring

theorem seed_ordered_3_3 (q t : ℝ) (hq : 0<q) : ordered t (seed3 q t) (seed3 q t) := by
  constructor
  · rw [show det (seed3 q t) (seed3 q t)=0 by dsimp [seed3,mulX,det]; ring]
  · rw [show det (seed3 q t) (mulX t (seed3 q t))=(t*(q^2*t^2 + 4*q^2*t + q^2 + 3*q*t^2 + 6*q*t + 3*q + t^2 + 4*t + 1))^2*(1) by dsimp [seed3,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    exact seed_minor0 q hq

theorem seed_ordered_3_4 (q t : ℝ) (hq : 0<q) : ordered t (seed3 q t) (seed4 q t) := by
  constructor
  · rw [show det (seed3 q t) (seed4 q t)=0 by dsimp [seed3,seed4,mulX,det]; ring]
  · rw [show det (seed4 q t) (mulX t (seed3 q t))=(t*(q^2*t^2 + 4*q^2*t + q^2 + 3*q*t^2 + 6*q*t + 3*q + t^2 + 4*t + 1))^2*(q) by dsimp [seed3,seed4,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    exact seed_minor37 q hq

theorem seed_ordered_3_5 (q t : ℝ) (hq : 0<q) : ordered t (seed3 q t) (seed5 q t) := by
  constructor
  · rw [show det (seed3 q t) (seed5 q t)=(t)^2*(4*q^5 + 10*q^4 + 10*q^3 + 4*q^2 + t*(4*q^5 + 16*q^4 + 16*q^3 + 4*q^2 + t*(4*q^5 + 10*q^4 + 10*q^3 + 4*q^2))) by dsimp [seed3,seed5,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram2 _ (2*q^2*(q + 1)*(2*q^2 + 3*q + 2)) (2*q^2*(q + 1)*(q^2 + 3*q + 1)) (2*q^2*(q + 1)*(2*q^2 + 3*q + 2)) t
    · exact seed_minor95 q hq
    · convert_to 0≤12*q^4*(q + 1)^4*(q^2 + 1) using 1 <;> first | exact seed_minor96 q hq | ring
    · ring
  · rw [show det (seed5 q t) (mulX t (seed3 q t))=(t)^2*(2*q^4 + 7*q^3 + 5*q^2 + q + t*(16*q^4 + 32*q^3 + 28*q^2 + 8*q + t*(14*q^5 + 44*q^4 + 74*q^3 + 56*q^2 + 18*q + t*(8*q^5 + 36*q^4 + 52*q^3 + 36*q^2 + 8*q + t*(2*q^5 + 10*q^4 + 15*q^3 + 7*q^2 + q))))) by dsimp [seed3,seed5,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q*(2*q + 1)*(q^2 + 3*q + 1)) (2*q*(2*q + 1)*(2*q^2 + 3*q + 2)) (q*(2*q + 1)*(q^2 + 3*q + 1)) (2*q*(7*q^4 + 20*q^3 + 30*q^2 + 23*q + 8)) (2*q*(q^2 + 3*q + 1)*(2*q^2 + 3*q + 2)) (q*(q^2 + 3*q + 1)*(2*q^2 + 4*q + 1)) t
    · exact seed_minor97 q hq
    · convert_to 0<2*q^3*(q + 1)*(2*q + 1)*(7*q^4 + 18*q^3 + 23*q^2 + 18*q + 7) using 1 <;> first | exact seed_minor98 q hq | ring
    · convert_to 0≤12*q^5*(q + 1)^4*(2*q + 1)*(q^2 + 1)*(q^2 + 3*q + 1) using 1 <;> first | exact seed_minor99 q hq | ring
    · ring

theorem seed_ordered_3_6 (q t : ℝ) (hq : 0<q) : ordered t (seed3 q t) (seed6 q t) := by
  constructor
  · rw [show det (seed3 q t) (seed6 q t)=(t)^2*(2*q^5 + 8*q^4 + 14*q^3 + 8*q^2 + t*(8*q^5 + 32*q^4 + 32*q^3 + 8*q^2 + t*(14*q^5 + 32*q^4 + 26*q^3 + 8*q^2))) by dsimp [seed3,seed6,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram2 _ (2*q^2*(q + 1)*(q^2 + 3*q + 4)) (4*q^2*(q + 1)*(q^2 + 3*q + 1)) (2*q^2*(q + 1)*(7*q^2 + 9*q + 4)) t
    · exact seed_minor100 q hq
    · convert_to 0≤12*q^4*(q + 1)^4*(q^2 + 4) using 1 <;> first | exact seed_minor101 q hq | ring
    · ring
  · rw [show det (seed6 q t) (mulX t (seed3 q t))=(t)^2*(q^4 + 4*q^3 + 4*q^2 + q + t*(8*q^4 + 20*q^3 + 20*q^2 + 8*q + t*(4*q^5 + 22*q^4 + 52*q^3 + 52*q^2 + 18*q + t*(4*q^5 + 24*q^4 + 48*q^3 + 36*q^2 + 8*q + t*(4*q^5 + 17*q^4 + 20*q^3 + 8*q^2 + q))))) by dsimp [seed3,seed6,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q*(q + 1)*(q^2 + 3*q + 1)) (2*q*(q + 1)*(2*q^2 + 3*q + 2)) (q*(q + 1)*(q^2 + 3*q + 1)) (4*q*(q + 1)^2*(q^2 + 3*q + 4)) (2*q*(q + 1)*(q + 2)*(q^2 + 3*q + 1)) (q*(q + 1)*(4*q + 1)*(q^2 + 3*q + 1)) t
    · exact seed_minor102 q hq
    · convert_to 0<4*q^3*(q + 1)^2*(q^4 + 3*q^3 + 8*q^2 + 12*q + 7) using 1 <;> first | exact seed_minor103 q hq | ring
    · convert_to 0≤12*q^5*(q + 1)^5*(q^2 + 4)*(q^2 + 3*q + 1) using 1 <;> first | exact seed_minor104 q hq | ring
    · ring

theorem seed_ordered_3_7 (q t : ℝ) (hq : 0<q) : ordered t (seed3 q t) (seed7 q t) := by
  constructor
  · rw [show det (seed3 q t) (seed7 q t)=(t)^2*(q^5 + 9*q^4 + 19*q^3 + 12*q^2 + t*(8*q^5 + 36*q^4 + 44*q^3 + 12*q^2 + t*(18*q^5 + 48*q^4 + 36*q^3 + 12*q^2 + t*(8*q^5 + 12*q^4 + 8*q^3 + t*(q^5 + 3*q^4 + q^3))))) by dsimp [seed3,seed7,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q^2*(q^3 + 9*q^2 + 19*q + 12)) (2*q^2*(2*q + 3)*(q^2 + 3*q + 1)) (q^3*(q^2 + 3*q + 1)) (2*q^2*(8*q^3 + 21*q^2 + 17*q + 6)) (2*q^3*(2*q^2 + 3*q + 2)) (q^3*(q^2 + 3*q + 1)) t
    · exact seed_minor22 q hq
    · convert_to 0<6*q^4*(q + 1)*(7*q^4 + 29*q^3 + 49*q^2 + 44*q + 18) using 1 <;> first | exact seed_minor23 q hq | ring
    · convert_to 0≤108*q^7*(q + 1)^4*(q^2 + q + 1) using 1 <;> first | exact seed_minor24 q hq | ring
    · ring
  · rw [show det (seed7 q t) (mulX t (seed3 q t))=(t)^2*(q^3 + 3*q^2 + q + t*(8*q^3 + 12*q^2 + 8*q + t*(12*q^4 + 36*q^3 + 48*q^2 + 18*q + t*(12*q^4 + 44*q^3 + 36*q^2 + 8*q + t*(12*q^4 + 19*q^3 + 9*q^2 + q))))) by dsimp [seed3,seed7,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q*(q^2 + 3*q + 1)) (2*q*(2*q^2 + 3*q + 2)) (q*(q^2 + 3*q + 1)) (2*q*(6*q^3 + 17*q^2 + 21*q + 8)) (2*q*(3*q + 2)*(q^2 + 3*q + 1)) (q*(12*q^3 + 19*q^2 + 9*q + 1)) t
    · exact seed_minor19 q hq
    · convert_to 0<6*q^3*(q + 1)*(2*q^3 + 7*q^2 + 11*q + 7) using 1 <;> first | exact seed_minor20 q hq | ring
    · convert_to 0≤108*q^5*(q + 1)^4*(q^2 + q + 1) using 1 <;> first | exact seed_minor21 q hq | ring
    · ring

theorem seed_ordered_4_4 (q t : ℝ) (hq : 0<q) : ordered t (seed4 q t) (seed4 q t) := by
  constructor
  · rw [show det (seed4 q t) (seed4 q t)=0 by dsimp [seed4,mulX,det]; ring]
  · rw [show det (seed4 q t) (mulX t (seed4 q t))=(q*t*(q^2*t^2 + 4*q^2*t + q^2 + 3*q*t^2 + 6*q*t + 3*q + t^2 + 4*t + 1))^2*(1) by dsimp [seed4,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    exact seed_minor0 q hq

theorem seed_ordered_4_5 (q t : ℝ) (hq : 0<q) : ordered t (seed4 q t) (seed5 q t) := by
  constructor
  · rw [show det (seed4 q t) (seed5 q t)=(q*t)^2*(4*q^4 + 10*q^3 + 10*q^2 + 4*q + t*(4*q^4 + 16*q^3 + 16*q^2 + 4*q + t*(4*q^4 + 10*q^3 + 10*q^2 + 4*q))) by dsimp [seed4,seed5,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram2 _ (2*q*(q + 1)*(2*q^2 + 3*q + 2)) (2*q*(q + 1)*(q^2 + 3*q + 1)) (2*q*(q + 1)*(2*q^2 + 3*q + 2)) t
    · exact seed_minor74 q hq
    · convert_to 0≤12*q^2*(q + 1)^4*(q^2 + 1) using 1 <;> first | exact seed_minor75 q hq | ring
    · ring
  · rw [show det (seed5 q t) (mulX t (seed4 q t))=(q*t)^2*(2*q^3 + 7*q^2 + 5*q + t*(16*q^3 + 32*q^2 + 28*q + t*(14*q^4 + 44*q^3 + 74*q^2 + 56*q + t*(8*q^4 + 36*q^3 + 52*q^2 + 36*q + t*(2*q^4 + 10*q^3 + 15*q^2 + 7*q + 1) + 8) + 18) + 8) + 1) by dsimp [seed4,seed5,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ ((2*q + 1)*(q^2 + 3*q + 1)) (2*(2*q + 1)*(2*q^2 + 3*q + 2)) ((2*q + 1)*(q^2 + 3*q + 1)) (2*(7*q^4 + 20*q^3 + 30*q^2 + 23*q + 8)) (2*(q^2 + 3*q + 1)*(2*q^2 + 3*q + 2)) ((q^2 + 3*q + 1)*(2*q^2 + 4*q + 1)) t
    · exact seed_minor105 q hq
    · convert_to 0<2*q*(q + 1)*(2*q + 1)*(7*q^4 + 18*q^3 + 23*q^2 + 18*q + 7) using 1 <;> first | exact seed_minor106 q hq | ring
    · convert_to 0≤12*q^2*(q + 1)^4*(2*q + 1)*(q^2 + 1)*(q^2 + 3*q + 1) using 1 <;> first | exact seed_minor107 q hq | ring
    · ring

theorem seed_ordered_4_6 (q t : ℝ) (hq : 0<q) : ordered t (seed4 q t) (seed6 q t) := by
  constructor
  · rw [show det (seed4 q t) (seed6 q t)=(q*t)^2*(2*q^4 + 8*q^3 + 14*q^2 + 8*q + t*(8*q^4 + 32*q^3 + 32*q^2 + 8*q + t*(14*q^4 + 32*q^3 + 26*q^2 + 8*q))) by dsimp [seed4,seed6,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram2 _ (2*q*(q + 1)*(q^2 + 3*q + 4)) (4*q*(q + 1)*(q^2 + 3*q + 1)) (2*q*(q + 1)*(7*q^2 + 9*q + 4)) t
    · exact seed_minor108 q hq
    · convert_to 0≤12*q^2*(q + 1)^4*(q^2 + 4) using 1 <;> first | exact seed_minor109 q hq | ring
    · ring
  · rw [show det (seed6 q t) (mulX t (seed4 q t))=(q*t)^2*(q^3 + 4*q^2 + 4*q + t*(8*q^3 + 20*q^2 + 20*q + t*(4*q^4 + 22*q^3 + 52*q^2 + 52*q + t*(4*q^4 + 24*q^3 + 48*q^2 + 36*q + t*(4*q^4 + 17*q^3 + 20*q^2 + 8*q + 1) + 8) + 18) + 8) + 1) by dsimp [seed4,seed6,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ ((q + 1)*(q^2 + 3*q + 1)) (2*(q + 1)*(2*q^2 + 3*q + 2)) ((q + 1)*(q^2 + 3*q + 1)) (4*(q + 1)^2*(q^2 + 3*q + 4)) (2*(q + 1)*(q + 2)*(q^2 + 3*q + 1)) ((q + 1)*(4*q + 1)*(q^2 + 3*q + 1)) t
    · exact seed_minor110 q hq
    · convert_to 0<4*q*(q + 1)^2*(q^4 + 3*q^3 + 8*q^2 + 12*q + 7) using 1 <;> first | exact seed_minor111 q hq | ring
    · convert_to 0≤12*q^2*(q + 1)^5*(q^2 + 4)*(q^2 + 3*q + 1) using 1 <;> first | exact seed_minor112 q hq | ring
    · ring

theorem seed_ordered_4_7 (q t : ℝ) (hq : 0<q) : ordered t (seed4 q t) (seed7 q t) := by
  constructor
  · rw [show det (seed4 q t) (seed7 q t)=(q*t)^2*(q^4 + 9*q^3 + 19*q^2 + 12*q + t*(8*q^4 + 36*q^3 + 44*q^2 + 12*q + t*(18*q^4 + 48*q^3 + 36*q^2 + 12*q + t*(8*q^4 + 12*q^3 + 8*q^2 + t*(q^4 + 3*q^3 + q^2))))) by dsimp [seed4,seed7,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q*(q^3 + 9*q^2 + 19*q + 12)) (2*q*(2*q + 3)*(q^2 + 3*q + 1)) (q^2*(q^2 + 3*q + 1)) (2*q*(8*q^3 + 21*q^2 + 17*q + 6)) (2*q^2*(2*q^2 + 3*q + 2)) (q^2*(q^2 + 3*q + 1)) t
    · exact seed_minor16 q hq
    · convert_to 0<6*q^2*(q + 1)*(7*q^4 + 29*q^3 + 49*q^2 + 44*q + 18) using 1 <;> first | exact seed_minor17 q hq | ring
    · convert_to 0≤108*q^4*(q + 1)^4*(q^2 + q + 1) using 1 <;> first | exact seed_minor18 q hq | ring
    · ring
  · rw [show det (seed7 q t) (mulX t (seed4 q t))=(q*t)^2*(q^2 + 3*q + t*(8*q^2 + 12*q + t*(12*q^3 + 36*q^2 + 48*q + t*(12*q^3 + 44*q^2 + 36*q + t*(12*q^3 + 19*q^2 + 9*q + 1) + 8) + 18) + 8) + 1) by dsimp [seed4,seed7,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q^2 + 3*q + 1) (2*(2*q^2 + 3*q + 2)) (q^2 + 3*q + 1) (2*(6*q^3 + 17*q^2 + 21*q + 8)) (2*(3*q + 2)*(q^2 + 3*q + 1)) (12*q^3 + 19*q^2 + 9*q + 1) t
    · exact seed_minor13 q hq
    · convert_to 0<6*q*(q + 1)*(2*q^3 + 7*q^2 + 11*q + 7) using 1 <;> first | exact seed_minor14 q hq | ring
    · convert_to 0≤108*q^2*(q + 1)^4*(q^2 + q + 1) using 1 <;> first | exact seed_minor15 q hq | ring
    · ring

theorem seed_ordered_5_5 (q t : ℝ) (hq : 0<q) : ordered t (seed5 q t) (seed5 q t) := by
  constructor
  · rw [show det (seed5 q t) (seed5 q t)=0 by dsimp [seed5,mulX,det]; ring]
  · rw [show det (seed5 q t) (mulX t (seed5 q t))=(q*t*(2*q^2*t^2 + 4*q^2*t + 4*q*t^2 + 6*q*t + 2*q + t^2 + 4*t + 1))^2*(1) by dsimp [seed5,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    exact seed_minor0 q hq

theorem seed_ordered_5_6 (q t : ℝ) (hq : 0<q) : ordered t (seed5 q t) (seed6 q t) := by
  constructor
  · rw [show det (seed5 q t) (seed6 q t)=(q*t)^2*(4*q^2 + 4*q + t*(12*q^3 + 16*q^2 + 4*q + t*(12*q^4 + 24*q^3 + 16*q^2 + 4*q))) by dsimp [seed5,seed6,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram2 _ (4*q*(q + 1)) (2*q*(q + 1)*(3*q + 1)) (4*q*(q + 1)*(3*q^2 + 3*q + 1)) t
    · exact seed_minor113 q hq
    · convert_to 0≤12*q^2*(q + 1)^4 using 1 <;> first | exact seed_minor39 q hq | ring
    · ring
  · rw [show det (seed6 q t) (mulX t (seed5 q t))=(q*t)^2*(2*q^2 + 3*q + t*(8*q^3 + 20*q^2 + 20*q + t*(8*q^4 + 34*q^3 + 64*q^2 + 56*q + t*(8*q^4 + 40*q^3 + 68*q^2 + 44*q + t*(8*q^4 + 26*q^3 + 26*q^2 + 9*q + 1) + 8) + 18) + 8) + 1) by dsimp [seed5,seed6,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ ((q + 1)*(2*q + 1)) (2*(q + 1)*(2*q^2 + 3*q + 2)) ((q + 1)*(2*q^2 + 4*q + 1)) (2*(q + 1)^2*(4*q^2 + 7*q + 8)) (2*(q + 1)*(q + 2)*(2*q^2 + 4*q + 1)) ((q + 1)*(4*q + 1)*(2*q^2 + 4*q + 1)) t
    · exact seed_minor114 q hq
    · convert_to 0<2*q*(q + 1)^2*(2*q^2 + 7*q + 7) using 1 <;> first | exact seed_minor115 q hq | ring
    · convert_to 0≤12*q^2*(q + 1)^5*(2*q^2 + 4*q + 1) using 1 <;> first | exact seed_minor116 q hq | ring
    · ring

theorem seed_ordered_5_7 (q t : ℝ) (hq : 0<q) : ordered t (seed5 q t) (seed7 q t) := by
  constructor
  · rw [show det (seed5 q t) (seed7 q t)=(q*t)^2*(2*q^3 + 9*q^2 + 8*q + t*(16*q^3 + 28*q^2 + 8*q + t*(14*q^4 + 38*q^3 + 26*q^2 + 8*q + t*(8*q^4 + 12*q^3 + 8*q^2 + t*(2*q^4 + 4*q^3 + q^2))))) by dsimp [seed5,seed7,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q*(2*q^2 + 9*q + 8)) (2*q*(4*q^2 + 7*q + 2)) (q^2*(2*q + 1)) (2*q*(7*q^3 + 17*q^2 + 12*q + 4)) (2*q^2*(2*q^2 + 3*q + 2)) (q^2*(2*q^2 + 4*q + 1)) t
    · exact seed_minor117 q hq
    · convert_to 0<2*q^2*(q + 1)*(14*q^4 + 51*q^3 + 70*q^2 + 52*q + 24) using 1 <;> first | exact seed_minor118 q hq | ring
    · convert_to 0≤12*q^4*(q + 1)^4*(2*q^3 + 9*q^2 + 4*q + 4) using 1 <;> first | exact seed_minor119 q hq | ring
    · ring
  · rw [show det (seed7 q t) (mulX t (seed5 q t))=(q*t)^2*(2*q + t*(8*q^2 + 12*q + t*(4*q^4 + 22*q^3 + 46*q^2 + 52*q + t*(4*q^4 + 28*q^3 + 64*q^2 + 44*q + t*(4*q^4 + 22*q^3 + 26*q^2 + 10*q + 1) + 8) + 18) + 8) + 1) by dsimp [seed5,seed7,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (2*q + 1) (2*(2*q^2 + 3*q + 2)) (2*q^2 + 4*q + 1) (2*(2*q^4 + 11*q^3 + 21*q^2 + 22*q + 8)) (2*(q^4 + 7*q^3 + 16*q^2 + 11*q + 2)) ((2*q + 1)*(2*q^3 + 10*q^2 + 8*q + 1)) t
    · exact seed_minor120 q hq
    · convert_to 0<2*q*(q + 1)*(4*q^3 + 12*q^2 + 17*q + 14) using 1 <;> first | exact seed_minor121 q hq | ring
    · convert_to 0≤12*q^2*(q + 1)^4*(2*q^3 + 9*q^2 + 4*q + 4) using 1 <;> first | exact seed_minor122 q hq | ring
    · ring

theorem seed_ordered_6_6 (q t : ℝ) (hq : 0<q) : ordered t (seed6 q t) (seed6 q t) := by
  constructor
  · rw [show det (seed6 q t) (seed6 q t)=0 by dsimp [seed6,mulX,det]; ring]
  · rw [show det (seed6 q t) (mulX t (seed6 q t))=(q*t*(q + 1)*(4*q*t^2 + 2*q*t + t^2 + 4*t + 1))^2*(1) by dsimp [seed6,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    exact seed_minor0 q hq

theorem seed_ordered_6_7 (q t : ℝ) (hq : 0<q) : ordered t (seed6 q t) (seed7 q t) := by
  constructor
  · rw [show det (seed6 q t) (seed7 q t)=(q*t)^2*(q^3 + 5*q^2 + 4*q + t*(8*q^3 + 12*q^2 + 4*q + t*(4*q^4 + 10*q^3 + 10*q^2 + 4*q + t*(4*q^4 + 12*q^3 + 8*q^2 + t*(4*q^4 + 5*q^3 + q^2))))) by dsimp [seed6,seed7,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q*(q + 1)*(q + 4)) (2*q*(q + 1)*(2*q + 1)) (q^2*(q + 1)) (4*q*(q + 1)*(q^2 + q + 1)) (2*q^2*(q + 1)*(q + 2)) (q^2*(q + 1)*(4*q + 1)) t
    · exact seed_minor66 q hq
    · convert_to 0<4*q^2*(q + 1)^2*(q^3 + q^2 + q + 3) using 1 <;> first | exact seed_minor67 q hq | ring
    · convert_to 0≤12*q^4*(q - 1)^2*(q + 1)^5 using 1 <;> first | exact seed_minor68 q hq | ring
    · ring
  · rw [show det (seed7 q t) (mulX t (seed6 q t))=(q*t)^2*(q + t*(4*q^2 + 12*q + t*(2*q^4 + 14*q^3 + 50*q^2 + 56*q + t*(8*q^4 + 56*q^3 + 92*q^2 + 52*q + t*(14*q^4 + 38*q^3 + 34*q^2 + 11*q + 1) + 8) + 18) + 8) + 1) by dsimp [seed6,seed7,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    apply gram3 _ (q + 1) (2*(q + 1)*(q + 2)) ((q + 1)*(4*q + 1)) (2*(q + 1)*(q^3 + 6*q^2 + 15*q + 8)) (2*(q + 1)*(2*q^3 + 12*q^2 + 11*q + 2)) ((q + 1)*(14*q^3 + 24*q^2 + 10*q + 1)) t
    · exact seed_minor123 q hq
    · convert_to 0<2*q*(q + 1)^2*(q^2 + 4*q + 7) using 1 <;> first | exact seed_minor124 q hq | ring
    · convert_to 0≤12*q^2*(q - 1)^2*(q + 1)^5 using 1 <;> first | exact seed_minor125 q hq | ring
    · ring

theorem seed_ordered_7_7 (q t : ℝ) (hq : 0<q) : ordered t (seed7 q t) (seed7 q t) := by
  constructor
  · rw [show det (seed7 q t) (seed7 q t)=0 by dsimp [seed7,mulX,det]; ring]
  · rw [show det (seed7 q t) (mulX t (seed7 q t))=(q*t*(q^2*t^3 + 4*q^2*t^2 + q^2*t + 6*q*t^2 + 6*q*t + t^2 + 4*t + 1))^2*(1) by dsimp [seed7,mulX,det]; ring]
    apply mul_nonneg (sq_nonneg _)
    exact seed_minor0 q hq

end TypeDEulerian

end

section

namespace TypeDEulerian
open Polynomial
noncomputable section

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem rank_four (q t : ℝ) : (rows q 2).map (sample t) =
    [seed0 q t, seed1 q t, seed2 q t, seed3 q t, seed4 q t, seed5 q t, seed6 q t, seed7 q t] := by
  simp only [rows,next,List.ofFn_succ,List.ofFn_zero,List.map_cons,List.map_nil]
  simp only [List.cons.injEq, true_and,and_true]
  repeat' apply And.intro
  all_goals first | rfl | ext <;> norm_num [sample,cut,weight,splice,
    seed0,seed1,seed2,seed3,seed4,seed5,seed6,seed7,derivative_mul,List.sum_cons,List.sum_nil] <;> ring

theorem all_ordered {q : ℝ} (hq : 0<q) (t : ℝ) (k : ℕ) :
    ((rows q (k+2)).map (sample t)).Pairwise (ordered t) := by
  induction k with
  | zero =>
    rw [rank_four]
    simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,List.Pairwise.nil,
      forall_eq_or_imp,forall_eq, true_and,and_true]
    simp [seed_ordered_0_1 q t hq, seed_ordered_0_2 q t hq, seed_ordered_0_3 q t hq, seed_ordered_0_4 q t hq, seed_ordered_0_5 q t hq, seed_ordered_0_6 q t hq, seed_ordered_0_7 q t hq, seed_ordered_1_2 q t hq, seed_ordered_1_3 q t hq, seed_ordered_1_4 q t hq, seed_ordered_1_5 q t hq, seed_ordered_1_6 q t hq, seed_ordered_1_7 q t hq, seed_ordered_2_3 q t hq, seed_ordered_2_4 q t hq, seed_ordered_2_5 q t hq, seed_ordered_2_6 q t hq, seed_ordered_2_7 q t hq, seed_ordered_3_4 q t hq, seed_ordered_3_5 q t hq, seed_ordered_3_6 q t hq, seed_ordered_3_7 q t hq, seed_ordered_4_5 q t hq, seed_ordered_4_6 q t hq, seed_ordered_4_7 q t hq, seed_ordered_5_6 q t hq, seed_ordered_5_7 q t hq, seed_ordered_6_7 q t hq]
  | succ k ih => exact next_ordered hq ih _

end
end TypeDEulerian

end

section

namespace TypeDEulerian
open Polynomial
noncomputable section

def bounded (n : ℕ) (p : Poly) := (∀ k, 0≤p.coeff k) ∧ (∀ k, n<k → p.coeff k=0)

theorem bounded_add {n} {p g : Poly} (hp : bounded n p) (hg : bounded n g) : bounded n (p+g) :=
  ⟨fun k => by rw [coeff_add]; exact add_nonneg (hp.1 k) (hg.1 k),
   fun k hk => by rw [coeff_add,hp.2 k hk,hg.2 k hk,add_zero]⟩

theorem bounded_sum {n} {l : List Poly} (h : ∀ p∈l, bounded n p) : bounded n l.sum := by
  induction l with
  | nil => simp [bounded]
  | cons b l ih =>
    exact bounded_add (h b (by simp)) (ih (fun p hp => h p (by simp [hp])))

theorem bounded_X {n} {p : Poly} (hp : bounded n p) : bounded (n+1) (X*p) := by
  constructor
  · intro k; cases k with
    | zero => simp
    | succ k => simpa [coeff_X_mul] using hp.1 k
  · intro k hk; cases k with
    | zero => omega
    | succ k => rw [coeff_X_mul]; exact hp.2 k (by omega)

theorem bounded_C_mul {n} {p : Poly} {w : ℝ} (hw : 0≤w) (hp : bounded n p) :
    bounded n (C w*p) := by
  constructor
  · intro k; rw [coeff_C_mul]; exact mul_nonneg hw (hp.1 k)
  · intro k hk; rw [coeff_C_mul,hp.2 k hk,mul_zero]

theorem bounded_splice {n} {l : List Poly} (h : ∀ p∈l, bounded n p) (k : ℕ) :
    bounded (n+1) (splice l k) := by
  have v := bounded_sum (fun p (hp : p∈l.drop k) => h p (List.mem_of_mem_drop hp))
  exact bounded_add (bounded_X (bounded_sum (fun p hp => h p (List.mem_of_mem_take hp))))
    ⟨v.1,fun i hi => v.2 i (by omega)⟩

theorem rows_bounded {q : ℝ} (hq : 0<q) (k : ℕ) : ∀ p∈rows q k, bounded (k+2) p := by
  induction k with
  | zero =>
    intro p hp
    simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hp
    have base (i : ℕ) (h : i≤2) : bounded 2 ((X:Poly)^i) := by
      constructor
      · intro j; simp [coeff_X_pow]; split <;> positivity
      · intro j hj; simp [coeff_X_pow,show j≠i by omega,show i≠j by omega]
    rcases hp with rfl|rfl|rfl|rfl
    · simpa using base 0 (by decide)
    · simpa using base 1 (by decide)
    · simpa using bounded_C_mul hq.le (base 1 (by decide))
    · exact bounded_C_mul hq.le (base 2 (by decide))
  | succ k ih =>
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    exact bounded_C_mul (weight_pos hq _ _).le (bounded_splice ih _)

theorem coeff_le_total {n} {l : List Poly} (h : ∀ p∈l, bounded n p) {p : Poly}
    (hp : p∈l) (k : ℕ) : p.coeff k≤l.sum.coeff k := by
  induction l with
  | nil => simp at hp
  | cons a l ih =>
    have subset (z) (hz : z∈l) := h z (by simp [hz])
    rw [List.sum_cons,coeff_add]
    rcases List.mem_cons.mp hp with rfl|hm
    · exact le_add_of_nonneg_right ((bounded_sum subset).1 k)
    · exact (ih subset hm).trans (le_add_of_nonneg_left ((h a (by simp)).1 k))

theorem last_next {q : ℝ} {n : ℕ} {l : List Poly} (hl : l.length=2*n) :
    C q*(X*l.sum)∈next q n l := by
  let i : Fin (2*(n+1)) := ⟨2*n+1,by omega⟩
  apply List.mem_ofFn.mpr
  refine ⟨i,?_⟩
  have e : cut n i=l.length := by dsimp [cut,i]; split <;> omega
  simp [weight,i,show ¬2*n+1≤n by omega,e,splice]

theorem edge_coefficients {q : ℝ} (hq : 0<q) (k : ℕ) :
    0<(rows q k).sum.coeff 0 ∧ 0<(rows q k).sum.coeff (k+2) := by
  induction k with
  | zero => simp [rows,coeff_X_pow,coeff_X,coeff_one,hq]
  | succ k ih =>
    have hs : ∀ p∈next q (k+2) (rows q k), bounded (k+3) p := rows_bounded hq (k+1)
    have hfirst : (rows q k).sum∈next q (k+2) (rows q k) := by
      rw [← first_next (q:=q) (n:=k+2) (l:=rows q k)]
      exact List.getElem_mem _
    have hlast := last_next (q:=q) (rows_length q k)
    constructor
    · exact ih.1.trans_le (coeff_le_total hs hfirst 0)
    · apply lt_of_lt_of_le _ (coeff_le_total hs hlast (k+3))
      rw [coeff_C_mul,coeff_X_mul]
      exact mul_pos hq ih.2

theorem total_degree {q : ℝ} (hq : 0<q) (k : ℕ) : (rows q k).sum.natDegree=k+2 :=
  le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr (bounded_sum (rows_bounded hq k)).2)
    (le_natDegree_of_ne_zero (edge_coefficients hq k).2.ne')

end
end TypeDEulerian

end

section

namespace TypeDEulerian
open Polynomial Finset
noncomputable section

/-- Roots in descending order, as a complete factorization over the reals. -/
structure SimpleRoots (p : Poly) (n : ℕ) where
  root : Fin n→ℝ
  decreasing : StrictAnti root
  negative : ∀ i,root i<0
  positive_lead : 0<p.leadingCoeff
  factors : C p.leadingCoeff * (∏ i : Fin n,(X-C (root i))) = p

theorem simple_of_roots {p : Poly} {n : ℕ} (d : p.natDegree=n) (lead : 0<p.leadingCoeff)
    (r : Fin n→ℝ) (hr : StrictAnti r) (neg : ∀ i,r i<0) (zeros : ∀ i,p.eval (r i)=0) :
    ∃ s : SimpleRoots p n, s.root=r := by
  classical
  let s := univ.map ⟨r,hr.injective⟩
  have size : s.card=n := by simp [s]
  have rts : p.roots=s.val := by
    apply roots_eq_of_natDegree_le_card_of_ne_zero
    · intro z hz
      obtain ⟨i,_,rfl⟩ := mem_map.mp hz
      exact zeros i
    · omega
    · intro e; simp [e] at lead
  have prod := p.C_leadingCoeff_mul_prod_multiset_X_sub_C (by rw [rts,← Finset.card_def,size,d])
  refine ⟨⟨r,hr,neg,lead,?_⟩,rfl⟩
  simpa [rts,s,Finset.prod,Multiset.map_map,Function.comp_def] using prod

theorem SimpleRoots.zero {p n} (r : SimpleRoots p n) (i : Fin n) : p.eval (r.root i)=0 := by
  have h := congrArg (fun g : Poly => g.eval (r.root i)) r.factors
  change _=p.eval (r.root i) at h
  rw [←h,eval_mul,eval_prod]
  simp [Finset.prod_eq_zero (Finset.mem_univ i)]

theorem SimpleRoots.deriv_sign {p n} (r : SimpleRoots p n) (i : Fin n) :
    0<(-1:ℝ)^i.val*p.derivative.eval (r.root i) := by
  classical
  let f := fun j : Fin n => r.root i-r.root j
  have w : p.derivative.eval (r.root i)=p.leadingCoeff*∏ j∈univ.erase i,f j := by
    have h := congrArg (fun g : Poly => g.derivative.eval (r.root i)) r.factors
    rw [← Finset.mul_prod_erase univ (fun j => X-C (r.root j)) (mem_univ i)] at h
    simpa [derivative_mul,eval_prod,f] using h.symm
  have e : univ.erase i=Iio i ∪ Ioi i := by
    ext j; simp only [mem_erase,mem_univ,and_true,mem_union,mem_Iio,mem_Ioi]
    exact ne_iff_lt_or_gt
  have dis : Disjoint (Iio i) (Ioi i) := by
    exact Finset.disjoint_left.mpr (fun _ lh rh => (mem_Iio.mp lh).asymm (mem_Ioi.mp rh))
  have flip : (-1:ℝ)^i.val * (∏ j∈Iio i,f j)=∏ j∈Iio i, -f j := by
    rw [Finset.prod_neg]; simp
  rw [w,e,Finset.prod_union dis]
  have alg : (-1:ℝ)^i.val*(p.leadingCoeff*((∏ j∈Iio i,f j)*(∏ j∈Ioi i,f j))) =
      p.leadingCoeff*(((-1:ℝ)^i.val*(∏ j∈Iio i,f j))*(∏ j∈Ioi i,f j)) := by ring
  rw [alg,flip]
  exact mul_pos r.positive_lead (mul_pos (Finset.prod_pos (fun j hj => neg_pos.mpr (sub_neg.mpr (r.decreasing (mem_Iio.mp hj)))))
    (Finset.prod_pos (fun j hj => sub_pos.mpr (r.decreasing (mem_Ioi.mp hj)))))

/-- One zero in each of a decreasing sequence of disjoint sign-changing intervals. -/
theorem interval_roots {p : Poly} {n} (u : Fin (n+1)→ℝ) (hu : StrictAnti u)
    (signs : ∀ i, 0<(-1:ℝ)^i.val*p.eval (u i)) :
    ∃ r : Fin n→ℝ, StrictAnti r ∧ (∀ i,u i.succ<r i ∧ r i<u i.castSucc) ∧ ∀ i,p.eval (r i)=0 := by
  have ex (i : Fin n) : ∃ z, (u i.succ<z ∧ z<u i.castSucc) ∧ p.eval z=0 := by
    have ab := hu i.castSucc_lt_succ
    have h := mul_pos (signs i.castSucc) (signs i.succ)
    have one : (-1:ℝ)^i.val * (-1:ℝ)^i.val = 1 := by rw [←mul_pow]; simp
    have neg : p.eval (u i.castSucc)*p.eval (u i.succ)<0 := by
      simp only [Fin.val_castSucc,Fin.val_succ,pow_succ] at h
      nlinarith only [show ((-1:ℝ)^i.val*p.eval (u i.castSucc))*((-1:ℝ)^i.val*(-1)*p.eval (u i.succ)) =
        -(p.eval (u i.castSucc)*p.eval (u i.succ)) by linear_combination -p.eval (u i.castSucc)*p.eval (u i.succ)*one,h]
    rcases mul_neg_iff.mp neg with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact intermediate_value_Ioo ab.le p.continuous.continuousOn ⟨hb,ha⟩
    · exact intermediate_value_Ioo' ab.le p.continuous.continuousOn ⟨ha,hb⟩
  choose r hr hz using ex
  refine ⟨r,?_,hr,hz⟩
  intro i j hij
  have h : i.succ≤j.castSucc := by simpa [Fin.le_def] using hij
  exact (hr j).2.trans_le ((hu.antitone h).trans (hr i).1.le)

end
end TypeDEulerian

end

section

namespace TypeDEulerian
open Polynomial Finset
noncomputable section

def strictlyAlternates {n : ℕ} {p h : Poly} (r : SimpleRoots p n) (s : SimpleRoots h (n+1)) : Prop :=
  ∀ i, s.root i.succ<r.root i ∧ r.root i<s.root i.castSucc

theorem left_sample {p : Poly} {n : ℕ} (lead : 0<p.leadingCoeff) (r : Fin n→ℝ) :
    ∃ b : ℝ, b<0 ∧ (∀ i,b<r i) ∧ 0<(-1:ℝ)^p.natDegree*p.eval b := by
  classical
  obtain ⟨v,hv⟩ := (Set.finite_range r).bddBelow
  obtain ⟨w,hw⟩ := (p.roots.toFinset.finite_toSet).bddBelow
  let b := min 0 (min v w)-1
  have hb : b<min 0 (min v w) := by dsimp [b]; linarith
  refine ⟨b,hb.trans_le (min_le_left _ _),fun i =>
    ((hb.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)).trans_le (hv (Set.mem_range_self i)),?_⟩
  have h := p.zero_lt_negOnePow_mul_eval_of_lt_roots_of_leadingCoeff_nonneg
    (x:=b) (fun y hy => ?_) lead.le
  · simpa [Int.cast_negOnePow_natCast] using h
  · have pn : p≠0 := fun e => by simpa [e] using lead
    exact ((hb.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)).trans_le
      (hw (by simpa using (mem_roots pn).mpr hy))

theorem strictAnti_snoc {n} {r : Fin n→ℝ} (hr : StrictAnti r) {b : ℝ} (hb : ∀ i,b<r i) :
    StrictAnti (Fin.snoc r b) := by
  intro i j hij
  cases i using Fin.lastCases with
  | last => exact False.elim ((Fin.le_last j).not_gt hij)
  | cast i =>
    cases j using Fin.lastCases with
    | last => simpa using hb i
    | cast j => simpa using hr (by simpa using hij)

theorem strictAnti_cons {n} {r : Fin n→ℝ} (hr : StrictAnti r) {b : ℝ} (hb : ∀ i,r i<b) :
    StrictAnti (Fin.cons b r) := by
  intro i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact False.elim (lt_irrefl _ hij)
    | succ j => simpa using hb j
  | succ i =>
    cases j using Fin.cases with
    | zero => exact False.elim ((Fin.not_lt_zero _) hij)
    | succ j => simpa using hr (by simpa using hij)

theorem between {p g : Poly} {n : ℕ} (r : SimpleRoots p n) (d : g.natDegree=n+1)
    (lead : 0<g.leadingCoeff) (atZero : 0<g.eval 0)
    (signs : ∀ i,0<(-1:ℝ)^(i.val+1)*g.eval (r.root i)) :
    ∃ s : SimpleRoots g (n+1), strictlyAlternates r s := by
  obtain ⟨b,hb,below,left⟩ := left_sample lead r.root
  let u : Fin (n+2)→ℝ := Fin.cons 0 (Fin.snoc r.root b)
  have neg (j : Fin (n+1)) : Fin.snoc (α := fun _ => ℝ) r.root b j<0 := by
    cases j using Fin.lastCases <;> simp [r.negative,hb]
  have hu : StrictAnti u := strictAnti_cons (strictAnti_snoc r.decreasing below) neg
  have hs (i : Fin (n+2)) : 0<(-1:ℝ)^i.val*g.eval (u i) := by
    cases i using Fin.cases with
    | zero => simpa [u] using atZero
    | succ i =>
      cases i using Fin.lastCases with
      | last => simpa [u,d] using left
      | cast i => simpa [u] using signs i
  obtain ⟨z,hz,gaps,zeros⟩ := interval_roots u hu hs
  have nz (i : Fin (n+1)) : z i<0 := (gaps i).2.trans_le (show u i.castSucc≤u 0 from hu.antitone (Fin.zero_le _))
  obtain ⟨s,es⟩ := simple_of_roots d lead z hz nz zeros
  refine ⟨s,fun i => ?_⟩
  rw [es]
  exact ⟨by simpa [u] using (gaps i.succ).2,by simpa [u] using (gaps i.castSucc).1⟩

end
end TypeDEulerian

end

section

namespace TypeDEulerian
open Polynomial
noncomputable section

theorem eval_total_lead {q : ℝ} (hq : 0<q) (k : ℕ) : 0<(rows q k).sum.leadingCoeff := by
  change 0<(rows q k).sum.coeff (rows q k).sum.natDegree
  rw [total_degree hq k]; exact (edge_coefficients hq k).2

theorem eval_total_zero {q : ℝ} (hq : 0<q) (k : ℕ) : 0<(rows q k).sum.eval 0 := by
  rw [← coeff_zero_eq_eval_zero]; exact (edge_coefficients hq k).1

theorem head_order {l : List Poly} {t : ℝ} (hlen : 0<l.length)
    (ho : (l.map (sample t)).Pairwise (ordered t)) {p : Poly} (hp : p∈l) :
    ordered t (sample t l[0]) (sample t p) := by
  cases l with
  | nil => simp at hlen
  | cons a l =>
    rw [List.map_cons,List.pairwise_cons] at ho
    rcases List.mem_cons.mp hp with rfl|h
    · exact ordered_self _ _
    · exact ho.1 _ (List.mem_map.mpr ⟨p,h,rfl⟩)

theorem positive_sum_of_evaluation {l : List Poly} {a t : ℝ} (h : ∀ p∈l, 0≤a*p.eval t)
    (ex : ∃ p∈l, 0<a*p.eval t) : 0<a*l.sum.eval t := by
  have nonneg {L : List Poly} (hL : ∀ p∈L,0≤a*p.eval t) : 0≤a*L.sum.eval t := by
    induction L with
    | nil => simp
    | cons p L ih =>
      rw [List.sum_cons,eval_add,mul_add]
      exact add_nonneg (hL _ (by simp)) (ih (fun z hz => hL z (by simp [hz])))
  induction l with
  | nil => simp at ex
  | cons b l ih =>
    have hl (p) (hp : p∈l) := h p (by simp [hp])
    rw [List.sum_cons,eval_add,mul_add]
    obtain ⟨p,hp,v⟩ := ex
    rcases List.mem_cons.mp hp with rfl|hm
    · exact add_pos_of_pos_of_nonneg v (nonneg hl)
    · exact add_pos_of_nonneg_of_pos (h b (by simp)) (ih hl ⟨p,hm,v⟩)

theorem step {q : ℝ} (hq : 0<q) (k : ℕ) (r : SimpleRoots (rows q (k+1)).sum (k+3)) :
    ∃ s : SimpleRoots (rows q (k+2)).sum (k+4), strictlyAlternates r s := by
  apply between r (total_degree hq _) (eval_total_lead hq _) (eval_total_zero hq _)
  intro i
  let t := r.root i
  let d := (rows q (k+1)).sum.derivative.eval t
  have z : (rows q (k+1)).sum.eval t=0 := r.zero i
  have dn : d≠0 := by
    intro hd
    have s := r.deriv_sign i
    change 0<(-1:ℝ)^i.val*d at s
    simp [hd] at s
  have len : 0<(rows q (k+2)).length := by rw [rows_length]; omega
  have first : (rows q (k+2))[0]'len=(rows q (k+1)).sum := first_next
  have entry (p) (hp : p ∈ rows q (k+2)) : 0≤-d*p.eval t := by
    have h := head_order len (all_ordered hq t k) hp
    rw [first] at h
    simpa [d,t,det,sample,z] using h.1
  obtain ⟨p,hp,ev⟩ := rows_no_common hq (show t≠1 by dsimp [t]; linarith [r.negative i]) (k+2)
  have h := positive_sum_of_evaluation entry ⟨p,hp,
    lt_of_le_of_ne (entry p hp) (Ne.symm (mul_ne_zero (neg_ne_zero.mpr dn) ev))⟩
  have hs := mul_pos (r.deriv_sign i) h
  change 0<((-1:ℝ)^i.val*d)*(-d*(rows q (k+2)).sum.eval t) at hs
  have alg : ((-1:ℝ)^i.val*d)*(-d*(rows q (k+2)).sum.eval t) =
      ((-1:ℝ)^(i.val+1)*(rows q (k+2)).sum.eval t)*d^2 := by rw [pow_succ]; ring
  rw [alg] at hs
  exact pos_of_mul_pos_left hs (sq_nonneg d)

end
end TypeDEulerian

end

section

namespace TypeDEulerian
open Polynomial
noncomputable section

theorem rank_two_eval (q t : ℝ) : (rows q 0).sum.eval t=(1+t)*(1+q*t) := by
  simp [rows]; ring

theorem rank_three_eval (q t : ℝ) : (rows q 1).sum.eval t =
    1+(q^2+6*q+4)*t+(4*q^2+6*q+1)*t^2+q^2*t^3 := by
  norm_num [rows,next,List.ofFn_succ,List.ofFn_zero,weight,cut,splice]; ring

theorem rank_two_three {q : ℝ} (hq : 0<q) (hn : q≠1) :
    ∃ r : SimpleRoots (rows q 0).sum 2, ∃ s : SimpleRoots (rows q 1).sum 3, strictlyAlternates r s := by
  let u : Fin 2→ℝ := if q<1 then ![-1,-1/q] else ![-1/q,-1]
  have facts : StrictAnti u ∧ (∀ i,u i<0) ∧ (∀ i,(rows q 0).sum.eval (u i)=0) ∧
      ∀ i, 0<(-1:ℝ)^(i.val+1)*(rows q 1).sum.eval (u i) := by
    have p : 0<q^2 := by positivity
    have rank3a : (rows q 1).sum.eval (-1)=2*(q-1)*(q+1) := by rw [rank_three_eval]; ring
    have rank3b : (rows q 1).sum.eval (-1/q)=-(q-1)*(q+1)^2/q^2 := by
      rw [rank_three_eval]; field_simp; ring
    have rank2a : (rows q 0).sum.eval (-1)=0 := by rw [rank_two_eval]; ring
    have rank2b : (rows q 0).sum.eval (-1/q)=0 := by rw [rank_two_eval]; field_simp; ring
    have nz : -1/q<0 := div_neg_of_neg_of_pos (by norm_num) hq
    by_cases lt : q<1
    · have ab : -1/q < -1 := (div_lt_iff₀ hq).mpr (by linarith)
      have ga : (rows q 1).sum.eval (-1)<0 := by rw [rank3a]; exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
      have gb : 0<(rows q 1).sum.eval (-1/q) := by rw [rank3b]; exact div_pos (mul_pos (by linarith) (by positivity)) p
      refine ⟨Fin.strictAnti_iff_succ_lt.mpr ?_,?_,?_,?_⟩
      · intro i; fin_cases i; simpa [u,lt] using ab
      · intro i; fin_cases i <;> simp [u,lt,nz]
      · intro i; fin_cases i <;> simp [u,lt,rank2a,rank2b]
      · intro i; fin_cases i <;> first | simpa [u,lt] using ga | simpa [u,lt] using gb
    · have gt : 1<q := lt_of_le_of_ne (not_lt.mp lt) hn.symm
      have ab : -1 < -1/q := (lt_div_iff₀ hq).mpr (by linarith)
      have ga : 0<(rows q 1).sum.eval (-1) := by rw [rank3a]; exact mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
      have gb : (rows q 1).sum.eval (-1/q)<0 := by rw [rank3b]; exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by positivity)) p
      refine ⟨Fin.strictAnti_iff_succ_lt.mpr ?_,?_,?_,?_⟩
      · intro i; fin_cases i; simpa [u,lt] using ab
      · intro i; fin_cases i <;> simp [u,lt,nz]
      · intro i; fin_cases i <;> simp [u,lt,rank2a,rank2b]
      · intro i; fin_cases i <;> first | simpa [u,lt] using ga | simpa [u,lt] using gb
  obtain ⟨r,hr⟩ := simple_of_roots (total_degree hq 0) (eval_total_lead hq 0) u facts.1 facts.2.1 facts.2.2.1
  refine ⟨r,between r (total_degree hq 1) (eval_total_lead hq 1) (eval_total_zero hq 1) ?_⟩
  simpa only [hr] using facts.2.2.2

/-- At q=1 the repeated rank-two zero is the middle rank-three zero. -/
theorem exceptional : (rows 1 0).sum=(X+1)^2 ∧ ∃ s : SimpleRoots (rows 1 1).sum 3,
    s.root 1=(-1) := by
  constructor
  · simp [rows]; ring
  · let z : Fin 3→ℝ := ![-5+Real.sqrt 24,-1,-5-Real.sqrt 24]
    have e := Real.sq_sqrt (by norm_num : (0:ℝ)≤24)
    have h := Real.sqrt_nonneg (24:ℝ)
    have b : 4<Real.sqrt 24 := by nlinarith
    have c : Real.sqrt 24<5 := by nlinarith
    have hz : StrictAnti z := by
      apply Fin.strictAnti_iff_succ_lt.mpr
      intro i; fin_cases i <;> norm_num [z] <;> linarith
    have ng (i : Fin 3) : z i<0 := by fin_cases i <;> norm_num [z] <;> linarith
    have zeros (i : Fin 3) : (rows 1 1).sum.eval (z i)=0 := by
      rw [rank_three_eval]
      fin_cases i <;> norm_num [z] <;> ring_nf <;> nlinarith [congrArg (fun v : ℝ => v*Real.sqrt 24) e]
    have qpos : (0:ℝ)<1 := zero_lt_one
    obtain ⟨s,hs⟩ := simple_of_roots (total_degree qpos 1) (eval_total_lead qpos 1) z hz ng zeros
    exact ⟨s,by simp [hs,z]⟩

end
end TypeDEulerian

end

section

namespace TypeDEulerian
open Finset

/-- Successive signed ranks when a new rightmost entry is appended. -/
def SignedCode : ℕ→Type
  | 0 => Unit
  | n+1 => Fin (2*(n+1)) × SignedCode n

instance codesFinite : (n : ℕ) → Fintype (SignedCode n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => letI := codesFinite n; inferInstanceAs (Fintype (Fin (2*(n+1))×SignedCode n))

def minus {n} (i : Fin (2*(n+1))) : Bool := decide (n < i.val)

def magnitude {n} (i : Fin (2*(n+1))) : Fin (n+1) :=
  if i.val≤n then ⟨n-i.val,by omega⟩ else ⟨i.val-(n+1),by have := i.isLt; omega⟩

theorem rank_unique {n} {i j : Fin (2*(n+1))} (hs : minus i=minus j)
    (hm : magnitude i=magnitude j) : i=j := by
  apply Fin.ext
  have h := congrArg Fin.val hm
  simp only [minus,decide_eq_decide] at hs
  unfold magnitude at h; split at h <;> split at h <;> dsimp at h <;> omega

/-- Both position functions use indices from the rightmost entry to the leftmost. -/
def absWord : {n : ℕ}→SignedCode n→Fin n→Fin n
  | 0,_ => Fin.elim0
  | _+1,c => Fin.cases (magnitude c.1) (fun j => (magnitude c.1).succAbove (absWord c.2 j))

def signs : {n : ℕ}→SignedCode n→Fin n→Bool
  | 0,_ => Fin.elim0
  | _+1,c => Fin.cases (minus c.1) (fun j => signs c.2 j)

theorem absWord_injective {n} (c : SignedCode n) : Function.Injective (absWord c) := by
  induction n with
  | zero => exact Function.injective_of_subsingleton _
  | succ n ih =>
    intro i j e
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [absWord,Fin.cases_zero,Fin.cases_succ] at e ⊢
    · exact False.elim (Fin.ne_succAbove _ _ e)
    · exact False.elim (Fin.succAbove_ne _ _ e)
    · exact congrArg Fin.succ (ih c.2 (Fin.succAbove_right_injective e))

theorem signed_injective {n} {c d : SignedCode n} (a : absWord c=absWord d) (s : signs c=signs d) : c=d := by
  induction n with
  | zero => exact Subsingleton.elim (α:=Unit) _ _
  | succ n ih =>
    rcases c with ⟨i,c⟩; rcases d with ⟨j,d⟩
    have h := rank_unique (i:=i) (j:=j) (congrFun s 0) (congrFun a 0)
    subst j
    congr 1
    apply ih
    · funext x; exact Fin.succAbove_right_injective (congrFun a x.succ)
    · funext x; exact congrFun s x.succ

abbrev SignedPermutation (n : ℕ) := Equiv.Perm (Fin n) × (Fin n→Bool)

theorem absWord_bijective {n} (c : SignedCode n) : Function.Bijective (absWord c) :=
  ⟨absWord_injective c,Finite.surjective_of_injective (absWord_injective c)⟩

noncomputable def signedPermutation {n} (c : SignedCode n) : SignedPermutation n :=
  (Equiv.ofBijective (absWord c) (absWord_bijective c),signs c)

theorem count_codes (n : ℕ) : Fintype.card (SignedCode n)=n.factorial*2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    change Fintype.card (Fin (2*(n+1))×SignedCode n)=_
    simp [ih,Nat.factorial_succ,pow_succ]; ring

theorem signedPermutation_bijective (n : ℕ) : Function.Bijective (@signedPermutation n) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro c d e
    exact signed_injective (congrArg (fun z : SignedPermutation n => DFunLike.coe z.1) e) (congrArg Prod.snd e)
  · simp [count_codes,SignedPermutation,Fintype.card_perm]

/-- Signed letters use absolute values 1 through n. -/
def letter {n} (b : Bool) (a : Fin n) : ℤ := if b then -((a.val:ℤ)+1) else a.val+1

def word {n} (c : SignedCode n) (i : Fin n) : ℤ := letter (signs c i) (absWord c i)

def negativeCount {n} (b : Fin n→Bool) : ℕ := ∑ i, if b i then 1 else 0

def descentCount {n} (w : Fin (n+2)→ℤ) : ℕ :=
  (if w (Fin.last (n+1))+w (Fin.last n).castSucc<0 then 1 else 0) +
    ∑ i : Fin (n+1), if w i.succ>w i.castSucc then 1 else 0

theorem val_above {n} (a : Fin (n+1)) (b : Fin n) :
    (a.succAbove b).val = if b.val<a.val then b.val else b.val+1 := by
  simp only [Fin.succAbove]; split <;> simp_all [Fin.lt_def]

theorem compare_above {n} (a : Fin (n+1)) (i j : Fin n) (b c : Bool) :
    letter b (a.succAbove i)>letter c (a.succAbove j) ↔ letter b i>letter c j := by
  cases b <;> cases c <;> simp [letter,val_above] <;> split <;> split <;> omega

theorem sum_above {n} (a : Fin (n+1)) (i j : Fin n) (b c : Bool) :
    letter b (a.succAbove i)+letter c (a.succAbove j)<0 ↔ letter b i+letter c j<0 := by
  cases b <;> cases c <;> simp [letter,val_above] <;> split <;> split <;> omega

end TypeDEulerian

end

section

namespace TypeDEulerian
open Polynomial Finset
noncomputable section

theorem front_descent {n} (i : Fin (2*(n+2))) (j : Fin (2*(n+1))) :
    letter (minus j) ((magnitude i).succAbove (magnitude j)) > letter (minus i) (magnitude i) ↔
      j.val<cut (n+1) i.val := by
  have bi := i.isLt
  have bj := j.isLt
  by_cases hi : i.val≤n+1 <;> by_cases hj : j.val≤n <;>
    simp [letter,minus,val_above,magnitude,cut,hi,hj,show (n+2)-1=n+1 by omega] <;>
    (repeat' split) <;> omega

theorem descent_step {n} (i : Fin (2*(n+3))) (c : SignedCode (n+2)) :
    descentCount (word (n:=n+3) (i,c)) = descentCount (word c)+
      if c.1.val < cut (n+2) i.val then 1 else 0 := by
  let z := word (n:=n+3) (i,c)
  have old (u v : Fin (n+2)) : z u.succ > z v.succ ↔ word c u>word c v :=
    compare_above _ _ _ _ _
  have top (u v : Fin (n+2)) : z u.succ+z v.succ<0 ↔ word c u+word c v<0 :=
    sum_above _ _ _ _ _
  have front : z 1>z 0 ↔ c.1.val<cut (n+2) i.val := front_descent i c.1
  change descentCount z = _
  unfold descentCount
  rw [Fin.sum_univ_succ]
  change (if z (Fin.last (n+1)).succ+z (Fin.last n).castSucc.succ<0 then 1 else 0) +
    ((if z 1>z 0 then 1 else 0) +
      ∑ j : Fin (n+1), if z j.succ.succ>z j.castSucc.succ then 1 else 0)=_
  simp_rw [top,front,old]
  omega

theorem negative_step {n} (i : Fin (2*(n+1))) (c : SignedCode n) :
    negativeCount (signs (n:=n+1) (i,c))=(if minus i then 1 else 0)+negativeCount (signs c) := by
  unfold negativeCount
  rw [Fin.sum_univ_succ]
  rfl

def term {n} (q : ℝ) (c : SignedCode (n+2)) : Poly :=
  C (q^negativeCount (signs c))*X^descentCount (word c)

/-- The literal sum over all signed permutations. Coordinates run from right to left. -/
def groupPolynomial (q : ℝ) (n : ℕ) : Poly :=
  ∑ s : SignedPermutation (n+2), C (q^negativeCount s.2)*
    X^descentCount (fun j => letter (s.2 j) (s.1 j))

theorem group_eq_codes (q : ℝ) (n : ℕ) :
    groupPolynomial q n=∑ c : SignedCode (n+2),term q c := by
  let e := Equiv.ofBijective _ (signedPermutation_bijective (n+2))
  exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm

theorem term_step {n} (q : ℝ) (i : Fin (2*(n+3))) (c : SignedCode (n+2)) :
    term q (n:=n+1) (i,c) = C (weight q (n+2) i.val) *
      (if c.1.val<cut (n+2) i.val then X*term q c else term q c) := by
  unfold term
  rw [negative_step,descent_step,pow_add,pow_add,map_mul]
  by_cases s : i.val≤n+2
  · have hneg : ¬ n+2 < i.val := not_lt_of_ge s
    by_cases h : c.1.val<cut (n+2) i.val <;> simp [weight,minus,s,h,hneg] <;> ring
  · have hneg : n+2 < i.val := lt_of_not_ge s
    by_cases h : c.1.val<cut (n+2) i.val <;> simp [weight,minus,s,h,hneg] <;> ring

end
end TypeDEulerian

end

section

namespace TypeDEulerian
open Polynomial Finset
noncomputable section

def part (q : ℝ) (n : ℕ) (i : Fin (2*(n+2))) : Poly :=
  ∑ c : SignedCode (n+1),term q (n:=n) (i,c)

def parts (q : ℝ) (n : ℕ) := List.ofFn (part q n)

theorem splice_total (l : List Poly) (k : ℕ) : splice l k=l.sum+(X-1)*(l.take k).sum := by
  have e := congrArg List.sum (l.take_append_drop k)
  rw [List.sum_append] at e
  unfold splice; rw [←e]; ring

theorem splice_weighted {a : Type} [Fintype a] {n} (f : Fin n→a→Poly) (w : ℝ) (k : ℕ) :
    (∑ j, ∑ c, C w*(if j.val<k then X*f j c else f j c)) =
      C w*splice (List.ofFn fun j => ∑ c,f j c) k := by
  simp_rw [←mul_sum]
  congr 1
  let F := fun j => ∑ c,f j c
  calc
    _ = ∑ j : Fin n, (F j+(if j.val<k then (X-1)*F j else 0)) := by
      apply sum_congr rfl; intro j _
      by_cases h : j.val<k <;> simp [F,h,←mul_sum] <;> ring
    _ = _ := by
      rw [sum_add_distrib,splice_total,List.sum_ofFn,List.sum_take_ofFn,←sum_filter,←mul_sum]
      
theorem parts_next (q : ℝ) (n : ℕ) : parts q (n+1)=next q (n+2) (parts q n) := by
  unfold parts next
  apply congrArg List.ofFn
  funext i
  change (∑ c : Fin (2*(n+2))×SignedCode (n+1),term q (n:=n+1) (i,c))=_
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ j : Fin (2*(n+2)), ∑ c : SignedCode (n+1), C (weight q (n+2) i.val)*
        (if j.val<cut (n+2) i.val then X*term q (n:=n) (j,c) else term q (n:=n) (j,c)) := by
      apply sum_congr rfl; intro j _
      apply sum_congr rfl; intro c _
      exact term_step q i (j,c)
    _ = _ := splice_weighted (fun j c => term q (n:=n) (j,c)) _ _

theorem part_two (q : ℝ) (i : Fin 4) :
    part q 0 i=C (1+q)*(![1,X,C q*X,C q*X^2] : Fin 4→Poly) i := by
  change (∑ c : Fin 2×Unit,term q (n:=0) (i,c))=_
  rw [Fintype.sum_prod_type,Fin.sum_univ_two]
  simp only [Fintype.sum_unique]
  fin_cases i
  · change C (q^0)*X^0+C (q^1)*X^0=C (1+q)*(1)
    simp <;> ring
  · change C (q^0)*X^1+C (q^1)*X^1=C (1+q)*(X)
    simp <;> ring
  · change C (q^1)*X^1+C (q^2)*X^1=C (1+q)*(C q*X)
    simp <;> ring
  · change C (q^1)*X^2+C (q^2)*X^2=C (1+q)*(C q*X^2)
    simp <;> ring

theorem row_two (q : ℝ) : parts q 0=(rows q 0).map (fun p => C (1+q)*p) := by
  change [part q 0 0,part q 0 1,part q 0 2,part q 0 3]=_
  rw [part_two,part_two,part_two,part_two]; rfl

theorem list_scale_sum (a : ℝ) (l : List Poly) :
    (l.map (fun p => C a*p)).sum=C a*l.sum := by
  induction l with
  | nil => simp
  | cons p l ih => simp [ih,mul_add]

theorem next_scale (w q : ℝ) (n : ℕ) (l : List Poly) :
    next q n (l.map (fun p => C w*p))=(next q n l).map (fun p => C w*p) := by
  rw [next,next,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_apply,splice,← List.map_take,← List.map_drop,list_scale_sum]
  ring

theorem row_enumeration (q : ℝ) (n : ℕ) :
    parts q n=(rows q n).map (fun p => C (1+q)*p) := by
  induction n with
  | zero => exact row_two q
  | succ n ih => rw [parts_next,ih,rows,next_scale]

theorem signed_identity (q : ℝ) (n : ℕ) :
    groupPolynomial q n=C (1+q)*(rows q n).sum := by
  rw [group_eq_codes,←list_scale_sum,←row_enumeration]
  unfold parts; rw [List.sum_ofFn]
  exact Fintype.sum_prod_type _

end
end TypeDEulerian

end

section

namespace TypeDEulerian
open Polynomial
noncomputable section

/-- Brenti's type-D family, defined directly by ordinary descents, the initial
type-D descent, and the number of negative entries of a signed permutation. -/
def brenti (q : ℝ) (n : ℕ) : Poly := C (1+q)⁻¹*groupPolynomial q (n-2)

theorem brenti_row {q : ℝ} (hq : 0<q) (k : ℕ) : brenti q (k+2)=(rows q k).sum := by
  rw [brenti,Nat.add_sub_cancel,signed_identity,←mul_assoc,←map_mul,inv_mul_cancel₀ (show 1+q≠0 by linarith),map_one,one_mul]

theorem ranks_simple {q : ℝ} (hq : 0<q) (k : ℕ) :
    Nonempty (SimpleRoots (rows q (k+1)).sum (k+3)) := by
  induction k with
  | zero =>
    by_cases e : q=1
    · subst q; obtain ⟨s,_⟩ := exceptional.2; exact ⟨s⟩
    · obtain ⟨_,s,_⟩ := rank_two_three hq e; exact ⟨s⟩
  | succ k ih =>
    obtain ⟨r⟩ := ih
    obtain ⟨s,_⟩ := step hq k r
    exact ⟨s⟩

/-- Complete simple, negative real factorizations, with one rank-n root
strictly between each successive pair of rank-(n+1) roots. -/
theorem consecutive {q : ℝ} (hq : 0<q) {n : ℕ} (hn : 3≤n) :
    ∃ r : SimpleRoots (brenti q n) n, ∃ s : SimpleRoots (brenti q (n+1)) (n+1),
      strictlyAlternates r s := by
  obtain ⟨k,h⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm] at h
  subst n
  rw [brenti_row hq (k+1),brenti_row hq (k+2)]
  obtain ⟨r⟩ := ranks_simple hq k
  exact ⟨r,step hq k r⟩

theorem initial_strict {q : ℝ} (hq : 0<q) (hne : q≠1) :
    ∃ r : SimpleRoots (brenti q 2) 2, ∃ s : SimpleRoots (brenti q 3) 3, strictlyAlternates r s := by
  rw [brenti_row (k:=0) hq,brenti_row (k:=1) hq]
  exact rank_two_three hq hne

theorem initial_exception :
    brenti 1 2=(X+1)^2 ∧ ∃ s : SimpleRoots (brenti 1 3) 3, s.root 1=(-1) := by
  rw [brenti_row (k:=0) zero_lt_one,brenti_row (k:=1) zero_lt_one]
  exact exceptional

end
end TypeDEulerian

end
