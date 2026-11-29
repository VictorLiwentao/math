module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.List.TakeDrop
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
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
