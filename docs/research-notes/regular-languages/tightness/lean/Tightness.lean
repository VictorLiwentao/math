module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Fintype.Powerset

/-! A parity invariant for Conjecture 26, arXiv:2501.14899v1.
    Products of transformations are in reading order. -/
@[expose] public section
open scoped Pointwise
namespace Tightness

abbrev Q := Option (Fin 6 × Bool)
def wt : Q → Nat
  | none => 0
  | some (k,_) => k.val + 1

structure M where
  mark : Bool
  odd : Bool
  run : Q → Q
  plain : mark = false → odd = false
  fall : ∀ q, wt (run q) ≤ wt q
  step : mark = true → ∀ q, 0 < wt (run q) → wt (run q) < wt q

theorem ext {x y : M} (hm : x.mark = y.mark) (ho : x.odd = y.odd)
    (hr : x.run = y.run) : x = y := by
  cases x; cases y; congr

instance : Finite M :=
  Finite.of_injective (fun x : M => (x.mark, x.odd, x.run)) (by
    intro x y h
    simp only [Prod.mk.injEq] at h
    exact ext h.1 h.2.1 h.2.2)

def compose (x y : M) : M where
  mark := x.mark || y.mark
  odd := x.odd ^^ y.odd
  run q := y.run (x.run q)
  plain := by
    intro h
    simp at h
    simp [x.plain h.1, y.plain h.2]
  fall q := le_trans (y.fall _) (x.fall q)
  step := by
    intro h q hq
    have a := x.fall q
    have b := y.fall (x.run q)
    simp only [Bool.or_eq_true] at h
    rcases h with hx|hy
    · exact lt_of_le_of_lt b (x.step hx q (lt_of_lt_of_le hq b))
    · exact lt_of_lt_of_le (y.step hy _ hq) a

instance : Monoid M where
  one := ⟨false,false,id,by simp,by simp,by simp⟩
  mul := compose
  one_mul x := ext (by change (false || x.mark) = _; simp)
    (by change (false ^^ x.odd) = _; simp) rfl
  mul_one x := ext (by change (x.mark || false) = _; simp)
    (by change (x.odd ^^ false) = _; simp) rfl
  mul_assoc x y z := ext (Bool.or_assoc _ _ _) (Bool.xor_assoc _ _ _) rfl

@[simp] lemma mark_mul (x y : M) : (x*y).mark = (x.mark || y.mark) := rfl
@[simp] lemma odd_mul (x y : M) : (x*y).odd = (x.odd ^^ y.odd) := rfl
@[simp] lemma run_mul (x y : M) (q : Q) : (x*y).run q = y.run (x.run q) := rfl

def flipQ : Q → Q := Option.map fun (k,b) => (k,!b)
def takeQ : Q → Q
  | some (k,true) => if h : k.val = 0 then none else some (⟨k.val - 1,by omega⟩,false)
  | _ => none

def a : M := ⟨false,false,flipQ,by decide,by decide,by decide⟩
def c : M := ⟨true,true,takeQ,by decide,by decide,by decide⟩
def e := a*a
def m := c*e*c
def f := c*(e*a*e)*c
def n := a*c*a
lemma e_idem : e*e=e := ext rfl rfl (funext (by
  change ∀ q, flipQ (flipQ (flipQ (flipQ q))) = flipQ (flipQ q)
  decide))
lemma m_idem : m*m=m := ext rfl rfl (funext (by
  simp only [m,e,run_mul]
  change ∀ q, takeQ (flipQ (flipQ (takeQ (takeQ (flipQ (flipQ (takeQ q))))))) =
    takeQ (flipQ (flipQ (takeQ q)))
  decide))

def Live (x : M) : Prop := ∃ q, 0 < wt (x.run q)
def Good (x y : M) : Prop := x.mark = y.mark ∧ (Live y → x.odd = y.odd)
lemma bad : ¬ Good m (f*n*f) := by
  intro h
  have eq := h.2 ⟨some (5,true), by decide⟩
  exact Bool.false_ne_true eq

lemma good_mul {x y x' y' : M} (h : Good x y) (k : Good x' y') :
    Good (x*x') (y*y') := by
  refine ⟨by simp [h.1,k.1], ?_⟩
  rintro ⟨q,hq⟩
  have h1 : Live y := ⟨q,lt_of_lt_of_le hq (y'.fall (y.run q))⟩
  have h2 : Live y' := ⟨y.run q,hq⟩
  simp [h.2 h1,k.2 h2]

lemma dead {E : Set M} (he : E*E=E) (hm : ∀ b ∈ E, b.mark=true) :
    ∀ b ∈ E, ¬ Live b := by
  have bound (k : Nat) : ∀ b ∈ E, ∀ q, 0 < wt (b.run q) →
      wt (b.run q) + k ≤ wt q := by
    induction k with
    | zero => exact fun b _ q _ => b.fall q
    | succ k ih =>
      intro b hb q hq
      have hh : b ∈ E*E := he.symm ▸ hb
      obtain ⟨u,hu,v,hv,rfl⟩ := Set.mem_mul.mp hh
      simp only [run_mul] at hq ⊢
      have hp := u.step (hm u hu) q (lt_of_lt_of_le hq (v.fall _))
      have hh' := ih v hv (u.run q) hq
      omega
  rintro b hb ⟨q,hq⟩
  have h := bound (wt q) b hb q hq
  omega

/-- The free SL quotient records the set of letters. -/
def Same {T : Type} (u v : List T) : Prop := ∀ b, b ∈ u ↔ b ∈ v
def Pair {T : Type} [Monoid T] (x y : T) : Prop :=
  ∃ u v : List T, Same u v ∧ u.prod = x ∧ v.prod = y

abbrev Entry := M × Set M
abbrev Pool := Set Entry

/-- Nonempty equal-content words over P compute the pairs used at an update.
    An adjoined neutral letter can be deleted from both words. -/
def Related (P : Pool) (x y : Entry) : Prop :=
  ∃ u v : List Entry, u ≠ [] ∧ v ≠ [] ∧ (∀ z ∈ u, z ∈ P) ∧
    Same u v ∧ u.prod = x ∧ v.prod = y

def MaxAt (P : Pool) (x : Entry) : Prop :=
  x ∈ P ∧ ∀ F, (x.1,F) ∈ P → x.2 ⊆ F → F ⊆ x.2

def update (P : Pool) (x : Entry) : Entry :=
  (x.1, {z | z ∈ x.2 ∨ (x*x=x ∧
    ∃ y b d, Related P x y ∧ b ∈ x.2 ∧ d ∈ x.2 ∧ z = b*y.1*d)})

inductive Generated (P : Pool) : Entry → Prop
  | start {x} (hx : MaxAt P x) : Generated P (update P x)
  | mul {x y} : Generated P x → Generated P y → Generated P (x*y)

def stages : Nat → Pool
  | 0 => {x | x.2 = {x.1}}
  | i+1 => {x | Generated (stages i) x}

def graph (P : Pool) (s b : M) : Prop := ∃ E, (s,E) ∈ P ∧ b ∈ E

def Tight (P : Pool) : Prop :=
  ∀ s t b d : M, s*s=s → Pair s t → graph P s b → graph P s d → graph P s (b*t*d)

lemma hit (w : List Entry) :
    w.prod.1.mark = true ↔ ∃ b ∈ w, b.1.mark = true := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.prod_cons]
    change (a.1 * w.prod.1).mark = true ↔ _
    simp [ih]

lemma mark_related {P : Pool} {x y : Entry} (h : Related P x y) :
    x.1.mark = y.1.mark := by
  obtain ⟨u,v,_,_,_,same,rfl,rfl⟩ := h
  apply Bool.eq_iff_iff.mpr
  rw [hit,hit]
  exact ⟨fun ⟨z,hz,hh⟩ => ⟨z,(same z).mp hz,hh⟩,fun ⟨z,hz,hh⟩ => ⟨z,(same z).mpr hz,hh⟩⟩

lemma good_update {P : Pool} (h : ∀ x ∈ P, ∀ b ∈ x.2, Good x.1 b)
    {x} (hx : MaxAt P x) : ∀ z ∈ (update P x).2, Good (update P x).1 z := by
  rintro z (hz|⟨hi,y,b,d,hr,hb,hd,rfl⟩)
  · exact h x hx.1 z hz
  have h1 := h x hx.1 b hb
  have h2 := h x hx.1 d hd
  have eq := mark_related hr
  change Good x.1 (b*y.1*d)
  refine ⟨by simp [← h1.1,← h2.1,← eq], ?_⟩
  intro hl
  cases hm : x.1.mark with
  | false =>
    simp [x.1.plain hm,b.plain (h1.1.symm.trans hm),d.plain (h2.1.symm.trans hm),
          y.1.plain (eq.symm.trans hm)]
  | true =>
    have ed : x.2 * x.2 = x.2 := congrArg Prod.snd hi
    have hb' := dead ed (fun u hu => (h x hx.1 u hu).1.symm.trans hm) b hb
    obtain ⟨q,hq⟩ := hl
    exact False.elim (hb' ⟨q,lt_of_lt_of_le hq (le_trans (d.fall _) (y.1.fall (b.run q)))⟩)

lemma invariant (i : Nat) : ∀ x ∈ stages i, ∀ b ∈ x.2, Good x.1 b := by
  induction i with
  | zero =>
    intro x h b hb
    change x.2 = {x.1} at h
    rw [h] at hb
    obtain rfl : b = x.1 := hb
    exact ⟨rfl,fun _ => rfl⟩
  | succ i ih =>
    intro x hx
    change Generated (stages i) x at hx
    induction hx with
    | start h => exact good_update ih h
    | @mul u v _ _ hu hv =>
      intro b hb
      obtain ⟨p,hp,q,hq,rfl⟩ := Set.mem_mul.mp (show b ∈ u.2 * v.2 from hb)
      exact good_mul (hu p hp) (hv q hq)

lemma diagonal (i : Nat) (s : M) : graph (stages i) s s := by
  induction i with
  | zero => exact ⟨{s},rfl,rfl⟩
  | succ i ih =>
    obtain ⟨E,hE,hs⟩ := ih
    let T : Set (Set M) := {F | (s,F) ∈ stages i ∧ E ⊆ F}
    classical
    let _ : Fintype M := Fintype.ofFinite M
    have ht : T.Nonempty := ⟨E,hE,Set.Subset.rfl⟩
    obtain ⟨F,⟨hf,hEF⟩,hmax⟩ := (Set.toFinite T).exists_maximal ht
    have hF : MaxAt (stages i) (s,F) :=
      ⟨hf,fun G hg hfg => hmax ⟨hg,Set.Subset.trans hEF hfg⟩ hfg⟩
    exact ⟨(update (stages i) (s,F)).2,Generated.start hF,Or.inl (hEF hs)⟩

lemma mult {i : Nat} {s t b d : M} (h : graph (stages i) s b)
    (k : graph (stages i) t d) : graph (stages i) (s*t) (b*d) := by
  obtain ⟨E,hE,hb⟩ := h
  obtain ⟨F,hF,hd⟩ := k
  refine ⟨E * F,?_,Set.mem_mul.mpr ⟨b,hb,d,hd,rfl⟩⟩
  cases i with
  | zero =>
    change E = {s} at hE
    change F = {t} at hF
    change E * F = {s*t}
    simp [hE,hF]
  | succ i => exact Generated.mul (x:=(s,E)) (y:=(t,F)) hE hF

lemma first_pair : Pair e a := by
  refine ⟨[a,a],[a],?_,by simp [e],by simp⟩
  intro b; simp

lemma second_pair : Pair m n := by
  refine ⟨[c,a,a,c],[a,c,a],?_,by simp [m,e,mul_assoc],by simp [n,mul_assoc]⟩
  intro b; simp only [List.mem_cons,List.not_mem_nil]; tauto

theorem never_tight (i : Nat) : ¬ Tight (stages i) := by
  intro h
  have p := h e a e e e_idem first_pair (diagonal i e) (diagonal i e)
  have q : graph (stages i) m f := mult (mult (diagonal i c) p) (diagonal i c)
  obtain ⟨E,hE,hb⟩ := h m n f f m_idem second_pair q q
  exact bad (invariant i (m,E) hE (f*n*f) hb)

end Tightness
