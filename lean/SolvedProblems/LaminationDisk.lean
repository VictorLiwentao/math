module

public import SolvedProblems.LaminationRows

@[expose] public section
namespace Lamination

/-- Place the source of the target arc first in cyclic vertex order. The
vertices cut off from it by the lamination form a boundary interval. -/
def side (lo hi x : ℕ) := decide (lo≤x ∧ x≤hi)

inductive Strip : ℕ → ℕ → Type where
  | left {l r} : Strip l r
  | right {l r} : Strip l r
  | keepLeft {l r} (w : ℕ) (hl : l<w) (hr : w<r) (rest : Strip l w) : Strip l r
  | keepRight {l r} (w : ℕ) (hl : l<w) (hr : w<r) (rest : Strip w r) : Strip l r

/-- Integer intersection number with the lamination on an edge. -/
def delta (a b : Bool) : ℤ := if a=b then 0 else 1
def power (e w f : Bool) := (delta false w + delta e f - delta false e - delta f w)/2

/-- Normalized Ptolemy in triangle efw, with root p on side A. The
powers of q are computed from the four tropical lambda lengths. -/
def ptolemy (e w f : Bool) (u v : Poly) : Poly := fun j =>
  u (j-power e w f) + v (j-power f w e)

theorem pt_same (e w) (h : e=true → w=true) (u v : Poly) :
    ptolemy e w e u v = add u v := by
  funext j
  cases e <;> cases w <;> simp_all [ptolemy,power,delta,add]

theorem pt_fresh (w) (u v : Poly) : ptolemy false w false u v = add u v :=
  pt_same _ _ (by simp) _ _

theorem pt_ff (u v : Poly) : ptolemy false false true u v = add u v := by
  funext j; simp [ptolemy,power,delta,add]
theorem pt_ft (u v : Poly) : ptolemy false true true u v = add (timesX u) v := by
  funext j; simp [ptolemy,power,delta,add,timesX]
theorem pt_tf (u v : Poly) : ptolemy true false false v u = add u v := by
  funext j; simp [ptolemy,power,delta,add,Nat.add_comm]
theorem pt_tt (u v : Poly) : ptolemy true true false v u = add (timesX u) v := by
  funext j; simp [ptolemy,power,delta,add,timesX,Nat.add_comm]

/-- Traverse the triangle strip cut by the target, retaining the two
endpoints of the next diagonal in boundary order. -/
def evaluate (lo hi : ℕ) {l r : ℕ} : Strip l r → Poly → Poly → Poly
  | .left, u, _ => u
  | .right, _, v => v
  | .keepLeft w _ _ t, u, v => evaluate lo hi t u (ptolemy (side lo hi l) (side lo hi w) (side lo hi r) u v)
  | .keepRight w _ _ t, u, v => evaluate lo hi t (ptolemy (side lo hi l) (side lo hi w) (side lo hi r) u v) v

def InBand (lo hi l r : ℕ) (b : Bool) := ∀ x, l≤x → x≤r → side lo hi x=b

def good (u v : Poly) := TP u v ∨ TP v u

theorem comm_add (u v : Poly) : add u v = add v u := funext fun j => Nat.add_comm (u j) (v j)
theorem mono_left {u v} (h : good u v) : good u (add u v) := by
  rcases h with f|f
  · exact Or.inl (add_right f)
  · exact Or.inr (comm_add v u ▸ add_left f)

theorem mono_right {u v} (h : good u v) : good (add u v) v := by
  rcases h with f|f
  · exact Or.inl (add_left f)
  · exact Or.inr (comm_add v u ▸ add_right f)

theorem mono_strip (lo hi : ℕ) {l r} (s : Strip l r) {b} (lr : l≤r)
    (same : InBand lo hi l r b) (u v) (h : good u v) : LC (evaluate lo hi s u v) := by
  induction s generalizing u v with
  | left => exact h.elim lc_left lc_right
  | right => exact h.elim lc_right lc_left
  | @keepLeft l r w lw wr t ih =>
    simp only [evaluate, same l le_rfl lr, same w lw.le wr.le, same r lr le_rfl, pt_same b b id]
    exact ih lw.le (fun x hx h' => same x hx (h'.trans wr.le)) _ _ (mono_left h)
  | @keepRight l r w lw wr t ih =>
    simp only [evaluate, same l le_rfl lr, same w lw.le wr.le, same r lr le_rfl, pt_same b b id]
    exact ih wr.le (fun x hx h' => same x (lw.le.trans hx) h') _ _ (mono_right h)

/-- If two consecutive retained endpoints are on the same side after
a mixed edge, all vertices between them are on that side. -/
theorem exit_left {lo hi l w r} (lw : l<w) (wr : w<r)
    (e : side lo hi l = side lo hi w) (m : side lo hi l ≠ side lo hi r) :
    InBand lo hi l w (side lo hi l) := by
  intro x hx hx'
  simp only [side,ne_eq,decide_eq_decide] at *
  by_cases hl : lo≤l ∧ l≤hi <;> by_cases hw : lo≤w ∧ w≤hi <;> by_cases hr : lo≤r ∧ r≤hi <;> omega

theorem exit_right {lo hi l w r} (lw : l<w) (wr : w<r)
    (e : side lo hi w = side lo hi r) (m : side lo hi l ≠ side lo hi r) :
    InBand lo hi w r (side lo hi r) := by
  intro x hx hx'
  simp only [side,ne_eq,decide_eq_decide] at *
  by_cases hl : lo≤l ∧ l≤hi <;> by_cases hw : lo≤w ∧ w≤hi <;> by_cases hr : lo≤r ∧ r≤hi <;> omega

def oriented (a : Bool) (u v : Poly) := if a then TP v u else TP u v

theorem mixed_strip (lo hi : ℕ) {l r} (s : Strip l r)
    (mix : side lo hi l ≠ side lo hi r) (u v) (h : oriented (side lo hi l) u v) :
    LC (evaluate lo hi s u v) := by
  induction s generalizing u v with
  | @left l r => cases e : side lo hi l <;> simp_all [oriented,evaluate] <;> first | exact lc_left h | exact lc_right h
  | @right l r => cases e : side lo hi l <;> simp_all [oriented,evaluate] <;> first | exact lc_left h | exact lc_right h
  | @keepLeft l r w lw wr t ih =>
    cases el : side lo hi l <;> cases er : side lo hi r <;> try exact False.elim (mix (el.trans er.symm))
    all_goals cases ew : side lo hi w
    all_goals simp only [evaluate,el,ew,er,pt_ff,pt_ft,pt_tf,pt_tt]
    all_goals simp only [oriented,el,Bool.false_eq_true,ite_false,ite_true] at h
    · apply mono_strip lo hi t lw.le (exit_left lw wr (el.trans ew.symm) mix)
      exact Or.inl (add_right h)
    · exact ih (by simp [el,ew]) _ _ (by simpa [oriented,el] using mixed_right h)
    · exact ih (by simp [el,ew]) _ _ (by simpa [oriented,el] using add_left h)
    · apply mono_strip lo hi t lw.le (exit_left lw wr (el.trans ew.symm) mix)
      exact Or.inl (by rw [comm_add (timesX v) u]; exact add_right (turn h))
  | @keepRight l r w lw wr t ih =>
    cases el : side lo hi l <;> cases er : side lo hi r <;> try exact False.elim (mix (el.trans er.symm))
    all_goals cases ew : side lo hi w
    all_goals simp only [evaluate,el,ew,er,pt_ff,pt_ft,pt_tf,pt_tt]
    all_goals simp only [oriented,el,Bool.false_eq_true,ite_false,ite_true] at h
    · exact ih (by simp [ew,er]) _ _ (by simpa [oriented,ew] using add_left h)
    · apply mono_strip lo hi t wr.le (exit_right lw wr (ew.trans er.symm) mix)
      exact Or.inr (by rw [comm_add (timesX u) v]; exact add_right (turn h))
    · apply mono_strip lo hi t wr.le (exit_right lw wr (ew.trans er.symm) mix)
      exact Or.inr (add_right h)
    · exact ih (by simp [ew,er]) _ _ (by simpa [oriented,ew] using mixed_right h)

theorem const_add (a b : ℕ) : add (const a) (const b) = const (a+b) := by
  funext j; by_cases h : j=0 <;> simp [add,const,h]

/-- The two initial values at diagonals from the source are one. More
generally any positive constant initialization gives log-concavity. -/
theorem strip_logconcave (lo hi : ℕ) {l r} (s : Strip l r) (a b : ℕ) :
    LC (evaluate lo hi s (const a) (const b)) := by
  induction s generalizing a b with
  | left => exact lc_left (tp_const a b)
  | right => exact lc_right (tp_const a b)
  | @keepLeft l r w lw wr t ih =>
    by_cases mix : side lo hi l ≠ side lo hi r
    · apply mixed_strip _ _ _ mix
      cases e : side lo hi l <;> simp [oriented,tp_const]
    · have e := not_not.mp mix
      have eq : side lo hi l=true → side lo hi w=true := by
        simp only [side,decide_eq_true_eq] at e ⊢
        intro hl
        have hr : lo≤r ∧ r≤hi := of_decide_eq_true (e ▸ decide_eq_true hl)
        omega
      simpa only [evaluate,← e,pt_same _ _ eq,const_add] using ih a (a+b)
  | @keepRight l r w lw wr t ih =>
    by_cases mix : side lo hi l ≠ side lo hi r
    · apply mixed_strip _ _ _ mix
      cases e : side lo hi l <;> simp [oriented,tp_const]
    · have e := not_not.mp mix
      have eq : side lo hi l=true → side lo hi w=true := by
        simp only [side,decide_eq_true_eq] at e ⊢
        intro hl
        have hr : lo≤r ∧ r≤hi := of_decide_eq_true (e ▸ decide_eq_true hl)
        omega
      simpa only [evaluate,← e,pt_same _ _ eq,const_add] using ih (a+b) b

end Lamination
