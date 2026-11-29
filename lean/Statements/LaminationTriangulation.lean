module

public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

section

namespace Lamination
/-- A finite polynomial is stored by its integer-indexed coefficient sequence,
extended by zero in negative degree. The recursions below begin at constants. -/
abbrev Poly := ℤ → ℕ
def const (n : ℕ) : Poly := fun i => if i=0 then n else 0
def add (u v : Poly) : Poly := fun i => u i+v i
def timesX (u : Poly) : Poly := fun i => u (i-1)
def LC (u : Poly) : Prop := ∀ j, u (j-1)*u (j+1) ≤ u j * u j
abbrev Tag := ℤ × Bool
def idx (r : Tag) : ℤ := 2*r.1 + (if r.2 then 1 else 0)
def row (u v : Poly) (r : Tag) (j : ℤ) :=
  (if r.2 then v else u) (j-r.1)
def succ (r : Tag) : Tag := if r.2 then (r.1+1,false) else (r.1,true)
def prev (r : Tag) : Tag := if r.2 then (r.1,false) else (r.1-1,true)
theorem idx_succ (r : Tag) : idx (succ r) = idx r + 1 := by rcases r with ⟨m,b⟩; cases b <;> simp [idx,succ] <;> omega
theorem idx_prev (r : Tag) : idx (prev r) = idx r - 1 := by rcases r with ⟨m,b⟩; cases b <;> simp [idx,prev] <;> omega
theorem idx_inj {r s : Tag} (h : idx r = idx s) : r=s := by
  rcases r with ⟨m,b⟩; rcases s with ⟨n,c⟩; cases b <;> cases c <;> simp_all [idx] <;> omega

def TP (u v : Poly) : Prop := ∀ r s, idx r ≤ idx s → ∀ i j : ℤ, i≤j →
  row u v r j * row u v s i ≤ row u v r i * row u v s j

theorem tp_const (a b : ℕ) : TP (const a) (const b) := by
  intro ⟨m,c⟩ ⟨n,d⟩ h i j hij
  have mn : m≤n := by cases c <;> cases d <;> simp [idx] at h <;> omega
  by_cases e : i=j
  · subst j; exact le_rfl
  by_cases e' : j=m ∧ i=n
  · omega
  rcases not_and_or.mp e' with hm|hn
  · cases c <;> simp [row,const,sub_ne_zero.mpr hm]
  · cases d <;> simp [row,const,sub_ne_zero.mpr hn]

/-- Replacing selected rows by their sum with the following row preserves
all ordered two-by-two minor inequalities. -/
theorem next_step {u v p q : Poly} (h : TP u v) (a : Tag → ℕ)
    (rule : ∀ r j, row p q r j = row u v r j + a r * row u v (succ r) j) : TP p q := by
  intro r s rs i j ij
  rcases eq_or_lt_of_le rs with eq | lt
  · obtain rfl := idx_inj eq; exact le_of_eq (Nat.mul_comm ..)
  have h00 := h r s rs i j ij
  have h01 := h r (succ s) (by rw [idx_succ]; omega) i j ij
  have h10 := h (succ r) s (by rw [idx_succ]; omega) i j ij
  have h11 := h (succ r) (succ s) (by rw [idx_succ,idx_succ]; omega) i j ij
  simp only [rule]
  nlinarith [Nat.mul_le_mul_left (a s) h01,Nat.mul_le_mul_left (a r) h10,Nat.mul_le_mul_left (a r*a s) h11]

theorem prev_step {u v p q : Poly} (h : TP u v) (a : Tag → ℕ)
    (rule : ∀ r j, row p q r j = row u v r j + a r * row u v (prev r) j) : TP p q := by
  intro r s rs i j ij
  rcases eq_or_lt_of_le rs with eq | lt
  · obtain rfl := idx_inj eq; exact le_of_eq (Nat.mul_comm ..)
  have h00 := h r s rs i j ij
  have h01 := h r (prev s) (by rw [idx_prev]; omega) i j ij
  have h10 := h (prev r) s (by rw [idx_prev]; omega) i j ij
  have h11 := h (prev r) (prev s) (by rw [idx_prev,idx_prev]; omega) i j ij
  simp only [rule]
  nlinarith [Nat.mul_le_mul_left (a s) h01,Nat.mul_le_mul_left (a r) h10,Nat.mul_le_mul_left (a r*a s) h11]

theorem add_left {u v} (h : TP u v) : TP (add u v) v := by
  apply next_step h (fun r => if r.2 then 0 else 1)
  rintro ⟨m,b⟩ j; cases b <;> simp [row,add,succ]

theorem add_right {u v} (h : TP u v) : TP u (add u v) := by
  apply prev_step h (fun r => if r.2 then 1 else 0)
  rintro ⟨m,b⟩ j; cases b <;> simp [row,add,prev,Nat.add_comm]

theorem mixed_right {u v} (h : TP u v) : TP u (add (timesX u) v) := by
  apply next_step h (fun r => if r.2 then 1 else 0)
  rintro ⟨m,b⟩ j
  have eq : j-m-1 = j-(m+1) := by omega
  cases b <;> simp [row,add,timesX,succ,Nat.add_comm,eq]

theorem turn {u v} (h : TP u v) : TP v (timesX u) := by
  have rule (r : Tag) (j : ℤ) : row v (timesX u) r j = row u v (succ r) j := by
    rcases r with ⟨m,b⟩; cases b <;> simp [row,succ,timesX] <;> congr 1 <;> omega
  intro r s rs i j ij
  simp only [rule]
  exact h _ _ (by rw [idx_succ,idx_succ]; omega) _ _ ij

theorem lc_left {u v} (h : TP u v) : LC u := by
  intro j
  have hh := h (0,false) (1,false) (by decide) j (j+1) (by omega)
  simpa [row,Nat.mul_comm] using hh

theorem lc_right {u v} (h : TP u v) : LC v := lc_left (turn h)

end Lamination

end

section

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

end

section

namespace Lamination

/-- A triangulation of a polygon interval, decomposed at the unique
triangle containing the distinguished boundary edge (l,r). Its third
vertex w splits the remaining polygon into two independently triangulated
intervals. Consecutive vertices form the base (one boundary edge). -/
inductive Tri : ℕ → ℕ → Type where
  | edge (l : ℕ) : Tri l (l+1)
  | vertex {l r} (w : ℕ) (hl : l<w) (hr : w<r) (left : Tri l w) (right : Tri w r) : Tri l r

/-- The target vertex determines the sequence of triangles crossed on
entering a triangulated polygon through its base. -/
def path {l r} (T : Tri l r) (target : ℕ) : Strip l r :=
  match T with
  | .edge l => if target=l then .left else .right
  | .vertex w hl hr L R =>
    if target=l then .left
    else if target=r then .right
    else if target≤w then .keepLeft w hl hr (path L target)
    else .keepRight w hl hr (path R target)

/-- Specialization by normalized Ptolemy. Root the cyclic vertex labels at
the first endpoint of the arc. If the next triangle still contains that
endpoint, keep its subpolygon. Otherwise the opposite side is the first
crossed diagonal and its two initial endpoint values are both one. -/
def variableAt {l r} (T : Tri l r) (lo hi target : ℕ) : Poly :=
  match T with
  | .edge _ => const 1
  | .vertex w _ _ L R =>
    if target≤w then variableAt L lo hi target
    else evaluate lo hi (path R target) (const 1) (const 1)

/-- The one-lamination disk specialization has log-concave coefficients
for every triangulation, arc, and interval cut off by the curve. -/
theorem disk_log_concave {p n} (T : Tri p n) (lo hi target : ℕ)
    (_arc : p<target ∧ target≤n) (_lamination : p<lo ∧ lo≤hi ∧ hi≤n) :
    ∀ j : ℤ, variableAt T lo hi target (j-1)*variableAt T lo hi target (j+1) ≤
      variableAt T lo hi target j ^ 2 := by
  suffices general : ∀ {a b} (R : Tri a b), LC (variableAt R lo hi target) by
    simpa [LC,pow_two] using general T
  intro a b R
  induction R with
  | edge => exact lc_left (tp_const 1 1)
  | vertex w _ _ L R left _ =>
    simp only [variableAt]
    split
    · exact left
    · exact strip_logconcave _ _ _ _ _

end Lamination

end
