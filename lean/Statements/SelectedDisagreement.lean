module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Basic.Real.Basic
public import Std

@[expose] public section
namespace SelectedDisagreement

/-- Ordinary points are natural numbers. Each marker names a finite subset by its binary mask. -/
inductive Point
  | ordinary (i : Nat)
  | marker (a : Nat)
  deriving DecidableEq

/-- The central and fallback hypotheses together with one hypothesis per binary mask. -/
inductive Hyp
  | central
  | fallback
  | named (a : Nat)
  deriving DecidableEq

/-- Zero is shared. Each other label identifies its unique owner. -/
def label : Hyp → Point → Nat
  | .central, _ => 0
  | .fallback, .ordinary _ => 0
  | .fallback, .marker _ => 1
  | .named a, .ordinary i => if a.testBit i then a + 2 else 0
  | .named a, .marker b => if a = b then 0 else a + 2

/-- Agreement with the labels on a finite sample. -/
def fits (g : Hyp) (s : List (Point × Nat)) := ∀ x y, (x,y) ∈ s → label g x = y

/-- The learner prefers the fallback when possible, then a consistent named hypothesis,
and finally the central hypothesis. On realizable samples the named choice, when needed, is unique. -/
noncomputable def select (s : List (Point × Nat)) : Hyp := by
  classical
  exact if fits .fallback s then .fallback else
    if h : ∃ a, fits (.named a) s then .named h.choose else .central

/-- Label the sample using the specified target hypothesis. -/
def observe (t : Hyp) (s : List Point) := s.map fun x => (x, label t x)

end SelectedDisagreement

end

@[expose] public section
namespace SelectedDisagreement

theorem distinct_hypotheses : ∀ ⦃g h : Hyp⦄, label g = label h → g = h := by
  intro g h eq
  have atPoint (x : Point) := congrFun eq x
  cases g <;> cases h
  all_goals try rfl
  case central.fallback => have := atPoint (.marker 0); simp [label] at this
  case fallback.central => have := atPoint (.marker 0); simp [label] at this
  case central.named a => have := atPoint (.marker (a+1)); simp [label] at this
  case named.central a => have := atPoint (.marker (a+1)); simp [label] at this
  case fallback.named a => have := atPoint (.marker a); simp [label] at this
  case named.fallback a => have := atPoint (.marker a); simp [label] at this
  case named.named a b =>
    have := atPoint (.marker a)
    by_cases hab : a = b
    · rw [hab]
    · simp [label, Ne.symm hab] at this

theorem observe_fits (g t : Hyp) (s : List Point) :
    fits g (observe t s) ↔ ∀ x ∈ s, label g x = label t x := by
  constructor
  · intro h x hx
    exact h x _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
  · intro h x y hxy
    obtain ⟨z,hz,eq⟩ := List.mem_map.mp hxy
    cases eq
    exact h _ hz

theorem select_fits (s) (t : Hyp) (ok : fits t s) : fits (select s) s := by
  classical
  unfold select
  split
  · assumption
  · split
    · exact Exists.choose_spec ‹∃ a, fits (.named a) s›
    · cases t with
      | central => exact ok
      | fallback => contradiction
      | named a => exact False.elim (‹¬ ∃ a, fits (.named a) s› ⟨a,ok⟩)

theorem named_unique {s a b} (hf : ¬ fits .fallback s) (ha : fits (.named a) s)
    (hb : fits (.named b) s) : a = b := by
  apply Classical.byContradiction
  intro ne
  apply hf
  intro x y hm
  have ea := ha x y hm
  have eb := hb x y hm
  cases x with
  | ordinary i => simp [label] at ea eb ⊢; split at ea <;> split at eb <;> omega
  | marker i => simp [label] at ea eb ⊢; split at ea <;> split at eb <;> omega

theorem named_marker {a t s} (sel : select (observe t s) = .named a) (wrong : t ≠ .named a) :
    Point.marker a ∈ s := by
  classical
  have h := (observe_fits _ _ _).mp (select_fits _ t ((observe_fits t t s).mpr (fun _ _ => rfl)))
  rw [sel] at h
  have hf : ¬ fits .fallback (observe t s) := by
    intro hf
    simp [select,hf] at sel
  rw [observe_fits] at hf
  simp only [Classical.not_forall] at hf
  obtain ⟨x,hx,ne⟩ := hf
  have eq := h x hx
  cases t with
  | central =>
    cases x with
    | ordinary i => simp [label] at ne
    | marker b => simp [label] at eq; simpa [eq] using hx
  | fallback => contradiction
  | named b =>
    have ab : a ≠ b := by rintro rfl; exact wrong rfl
    cases x with
    | ordinary i => simp [label] at ne; simp [label, ne] at eq; split at eq <;> omega
    | marker b' => simp [label] at eq; split at eq <;> split at eq <;> simp_all

theorem select_marker (a : Nat) : select (observe .central [.marker a]) = .named a := by
  classical
  have h (g : Hyp) : fits g (observe .central [.marker a]) ↔ label g (.marker a) = 0 := by
    rw [observe_fits]
    simp [label]
  have hf : ¬ fits .fallback (observe .central [.marker a]) := by simp [h, label]
  have ha : fits (.named a) (observe .central [.marker a]) := by simp [h,label]
  have ex : ∃ b, fits (.named b) (observe .central [.marker a]) := ⟨a,ha⟩
  simp only [select, ite_eq_right hf, dite_eq_left ex]
  rw [named_unique hf ex.choose_spec ha]

private theorem bits (n : Nat) (v : Nat → Bool) :
    ∃ a : Nat, ∀ i < n, a.testBit i = v i := by
  induction n with
  | zero => exact ⟨0, by omega⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨if v n then a ||| 2^n else a &&& (2^n-1),?_⟩
    intro i hi
    by_cases eq : i = n
    · subst i
      cases v n <;> simp [Nat.testBit_two_pow_self]
    · have ilt : i < n := by omega
      cases v n <;> simp [ne_comm.mp eq, ilt,ha i ilt]

/-- Every labelling of the first n ordinary points occurs as the disagreement
with the central hypothesis of a hypothesis actually selected on central-target data. -/
theorem shatters (n : Nat) (v : Nat → Bool) : ∃ s : List Point,
    ∀ i < n, (label (select (observe .central s)) (.ordinary i) ≠ label .central (.ordinary i)
      ↔ v i = true) := by
  obtain ⟨a,ha⟩ := bits n v
  refine ⟨[.marker a],?_⟩
  intro i hi
  rw [select_marker]
  cases h : v i <;> simp [label,ha i hi,h]

end SelectedDisagreement

end

@[expose] public section
namespace SelectedDisagreement

/-- A nonnegative preference, ordered as fallback, named hypotheses by their binary mask, central. -/
noncomputable def pref : Hyp → ℝ
  | .fallback => 0
  | .central => 3
  | .named a => 2 - 1 / ((a : ℝ) + 1)

/-- Sum the weighted test over the first k ordinary points and the first k markers. -/
noncomputable def weight (p : Point → ℝ) (k : Nat) (f : Point → ℝ) : ℝ :=
  Nat.rec 0 (fun i r => r + p (.ordinary i) * f (.ordinary i) + p (.marker i) * f (.marker i)) k

/-- A discrete probability law has nonnegative atom masses with partial sums increasing to one. -/
def Law (p : Point → ℝ) :=
  (∀ x, 0 ≤ p x) ∧ (∀ k, weight p k (fun _ => 1) ≤ 1) ∧
    ∀ r : ℝ, r < 1 → ∃ k, r < weight p k (fun _ => 1)

/-- Integrate over m independent draws, restricting each coordinate to the first k pairs of atoms.
These finite products exhaust the countable sample space as k increases. -/
noncomputable def iid (p : Point → ℝ) (k m : Nat) (f : List Point → ℝ) : ℝ :=
  Nat.rec (motive := fun _ => (List Point → ℝ) → ℝ) (fun h => h [])
    (fun _ ih h => weight p k (fun x => ih (fun s => h (x :: s)))) m f

/-- Indicator of disagreement with the target at one point. -/
noncomputable def miss (t g : Hyp) (x : Point) : ℝ := if label t x = label g x then 0 else 1

/-- The true disagreement probability exceeds e when some finite partial sum already exceeds it. -/
def bad (p : Point → ℝ) (t g : Hyp) (e : ℝ) := ∃ k, e < weight p k (miss t g)

/-- Indicator that the hypothesis selected on this target-labelled sample has true loss above e. -/
noncomputable def event (p : Point → ℝ) (t : Hyp) (e : ℝ) (s : List Point) : ℝ := by
  classical
  exact if bad p t (select (observe t s)) e then 1 else 0

end SelectedDisagreement

end

@[expose] public section
namespace SelectedDisagreement

private theorem weight_zero (p : Point → ℝ) (f) : weight p 0 f = 0 := rfl
private theorem weight_step (p : Point → ℝ) (k : Nat) (f) : weight p (k+1) f =
    weight p k f + p (.ordinary k) * f (.ordinary k) + p (.marker k) * f (.marker k) := rfl

theorem wmono {p : Point → ℝ} (hp : ∀ x, 0 ≤ p x) (k : Nat) {f g : Point → ℝ}
    (h : ∀ x, f x ≤ g x) : weight p k f ≤ weight p k g := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [weight_step, weight_step]
    exact add_le_add (add_le_add ih (mul_le_mul_of_nonneg_left (h _) (hp _)))
      (mul_le_mul_of_nonneg_left (h _) (hp _))

theorem wadd (p : Point → ℝ) (k) (f g : Point → ℝ) :
    weight p k (fun x => f x + g x) = weight p k f + weight p k g := by
  induction k with
  | zero => simp [weight_zero]
  | succ k ih => simp only [weight_step, ih, mul_add]; ac_rfl

theorem wscale (p : Point → ℝ) (k) (c : ℝ) (f : Point → ℝ) :
    weight p k (fun x => c * f x) = c * weight p k f := by
  induction k with
  | zero => simp [weight_zero]
  | succ k ih => simp only [weight_step, ih, mul_add]; ac_rfl

theorem wconst (p : Point → ℝ) (k) (c : ℝ) :
    weight p k (fun _ => c) = c * weight p k (fun _ => 1) := by
  simpa using wscale p k c (fun _ => 1)

theorem wpos {p : Point → ℝ} (hp : ∀ x, 0 ≤ p x) (k) {f : Point → ℝ}
    (h : ∀ x, 0 ≤ f x) : 0 ≤ weight p k f := by
  have le := wmono hp k h
  rwa [wconst, zero_mul] at le

theorem wlength {p : Point → ℝ} (hp : ∀ x, 0 ≤ p x) {f : Point → ℝ} (h : ∀ x, 0 ≤ f x)
    {j k : Nat} (hle : j ≤ k) : weight p j f ≤ weight p k f := by
  induction hle with
  | refl => exact le_rfl
  | step _ ih =>
    rw [weight_step]
    exact le_trans (le_trans ih (le_add_of_nonneg_right (mul_nonneg (hp _) (h _))))
      (le_add_of_nonneg_right (mul_nonneg (hp _) (h _)))

private theorem wexchange (p : Point → ℝ) (j k) (f : Point → Point → ℝ) :
    weight p j (fun x => weight p k (f x)) = weight p k (fun y => weight p j (fun x => f x y)) := by
  induction k with
  | zero => simp only [weight_zero]; rw [wconst, zero_mul]
  | succ k ih =>
    simp only [weight_step, wadd, wscale, ih]

private theorem izero (p : Point → ℝ) (k) (f) : iid p k 0 f = f [] := rfl
private theorem istep (p : Point → ℝ) (k m) (f) :
    iid p k (m+1) f = weight p k (fun x => iid p k m (fun s => f (x::s))) := rfl

theorem imono {p : Point → ℝ} (hp : ∀ x, 0 ≤ p x) (k m) {f g : List Point → ℝ}
    (h : ∀ s, f s ≤ g s) : iid p k m f ≤ iid p k m g := by
  induction m generalizing f g with
  | zero => exact h []
  | succ m ih => rw [istep,istep]; exact wmono hp k (fun x => ih (fun s => h (x::s)))

theorem iadd (p : Point → ℝ) (k m) (f g : List Point → ℝ) :
    iid p k m (fun s => f s + g s) = iid p k m f + iid p k m g := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih => simp only [istep, ih, wadd]

theorem iscale (p : Point → ℝ) (k m) (c : ℝ) (f : List Point → ℝ) :
    iid p k m (fun s => c * f s) = c * iid p k m f := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih => simp only [istep, ih, wscale]

/-- Sum a test over all distinguished sample positions, giving it the point there and the
remaining sample in its original order. -/
noncomputable def nominations (f : Point → List Point → ℝ) : List Point → ℝ
  | [] => 0
  | x::s => f x s + nominations (fun y t => f y (x::t)) s

theorem nominations_nonneg {f : Point → List Point → ℝ} (h : ∀ x s, 0 ≤ f x s) (s) :
    0 ≤ nominations f s := by
  induction s generalizing f with
  | nil => exact le_rfl
  | cons x s ih => exact add_nonneg (h x s) (ih (fun y t => h y (x::t)))

theorem nomination_mem {f : Point → List Point → ℝ} (h : ∀ x s, 0 ≤ f x s)
    {x : Point} {s : List Point} (hx : x ∈ s) (w : ∀ u, (∀ y ∈ u, y ∈ s) → 1 ≤ f x u) :
    1 ≤ nominations f s := by
  induction s generalizing f with
  | nil => simp at hx
  | cons y s ih =>
    rw [nominations]
    rcases List.mem_cons.mp hx with rfl | hm
    · exact le_add_of_le_of_nonneg (w _ (by simp_all)) (nominations_nonneg (fun z t => h z (x::t)) _)
    · apply le_add_of_nonneg_of_le (h _ _)
      apply ih (fun z t => h z (y::t)) hm
      intro u hu
      apply w
      simp only [List.mem_cons]
      exact fun z hz => hz.imp id (hu z)

theorem iid_nominations (p : Point → ℝ) (k m) (f : Point → List Point → ℝ) :
    iid p k (m+1) (nominations f) =
      (m+1 : Nat) * weight p k (fun x => iid p k m (f x)) := by
  induction m generalizing f with
  | zero => simp only [istep, izero, nominations, add_zero, Nat.zero_add, Nat.cast_one, one_mul]
  | succ m ih =>
    have term (x : Point) : iid p k (m+1) (fun s => nominations f (x::s)) =
        iid p k (m+1) (f x) + (m+1 : Nat) *
          weight p k (fun y => iid p k m (fun s => f y (x::s))) := by
      change iid p k (m+1) (fun s => f x s + nominations (fun y u => f y (x::u)) s) = _
      rw [iadd, ih]
    change weight p k (fun x => iid p k (m+1) (fun s => nominations f (x::s))) = _
    simp only [term, wadd, wscale]
    rw [wexchange p k k (fun x y => iid p k m (fun t => f y (x::t)))]
    change _ + _ * weight p k (fun x => iid p k (m+1) (f x)) = _
    simp only [Nat.cast_succ, add_mul, one_mul]
    ac_rfl

end SelectedDisagreement

end

@[expose] public section
namespace SelectedDisagreement

private noncomputable def agree (t g : Hyp) (x : Point) : ℝ :=
  if label t x = label g x then 1 else 0

private theorem agreement_bound {p : Point → ℝ} (hp : Law p) {t g e} (he : bad p t g e) (k) :
    weight p k (agree t g) ≤ 1 - e := by
  obtain ⟨j, hj⟩ := he
  let n := max j k
  have ha := wlength hp.1 (f := agree t g)
    (fun x => by unfold agree; split <;> simp) (Nat.le_max_right j k)
  have hd := wlength hp.1 (f := miss t g)
    (fun x => by unfold miss; split <;> simp) (Nat.le_max_left j k)
  apply le_sub_iff_add_le.mpr
  calc
    _ ≤ weight p n (agree t g) + weight p n (miss t g) := add_le_add ha (le_trans hj.le hd)
    _ = weight p n (fun _ => 1) := by
      rw [← wadd]
      congr 1
      funext x
      by_cases h : label t x = label g x <;> simp [agree,miss,h]
    _ ≤ 1 := hp.2.1 _

private noncomputable def agreementProduct (t g : Hyp) : List Point → ℝ
  | [] => 1
  | x::s => agree t g x * agreementProduct t g s

private theorem agreementProduct_pos (t g s) : 0 ≤ agreementProduct t g s := by
  induction s with
  | nil => exact zero_le_one
  | cons x s ih => exact mul_nonneg (by unfold agree; split <;> simp) ih

private theorem agreementProduct_one {t g s} (h : ∀ x ∈ s, label g x = label t x) : agreementProduct t g s = 1 := by
  induction s with
  | nil => rfl
  | cons x s ih => simp [agreementProduct, agree, (h x (by simp)).symm, ih (fun y hy => h y (by simp [hy]))]

private theorem agreementProduct_iid (p : Point → ℝ) (k t g m) :
    iid p k m (agreementProduct t g) = (weight p k (agree t g)) ^ m := by
  induction m with
  | zero => simp [iid, agreementProduct]
  | succ m ih =>
    change weight p k (fun x => iid p k m (fun s => agree t g x * agreementProduct t g s)) = _
    simp only [iscale, ih, pow_succ]
    rw [← wscale]
    congr 1
    funext x
    exact mul_comm _ _

private noncomputable def badFit (p : Point → ℝ) (t g : Hyp) (e : ℝ) (s : List Point) : ℝ := by
  classical
  exact if bad p t g e then agreementProduct t g s else 0

private theorem badFit_pos (p t g e s) : 0 ≤ badFit p t g e s := by
  unfold badFit
  split
  · exact agreementProduct_pos _ _ _
  · exact le_rfl

private theorem zero_iid (p : Point → ℝ) (k m) : iid p k m (fun _ => 0) = 0 := by
  simpa using iscale p k m 0 (fun _ => 1)

private theorem fixed_bound {p : Point → ℝ} (hp : Law p) (t g e) (ee : e ≤ 1) (k m) :
    iid p k m (badFit p t g e) ≤ (1-e)^m := by
  classical
  by_cases h : bad p t g e
  · have eq : badFit p t g e = agreementProduct t g := by funext s; simp [badFit,h]
    rw [eq, agreementProduct_iid]
    exact pow_le_pow_left₀ (wpos hp.1 k (fun x => by unfold agree; split <;> simp))
      (agreement_bound hp h k) _
  · have eq : badFit p t g e = fun _ => 0 := by funext s; simp [badFit,h]
    rw [eq, zero_iid]
    exact pow_nonneg (sub_nonneg.mpr ee) _

private noncomputable def nominate (p : Point → ℝ) (t : Hyp) (e : ℝ) :
    Point → List Point → ℝ
  | .ordinary _ => fun _ => 0
  | .marker a => badFit p t (.named a) e

private theorem nominate_pos (p t e x s) : 0 ≤ nominate p t e x s := by
  cases x with
  | ordinary _ => exact le_rfl
  | marker a => exact badFit_pos p t (.named a) e s

private theorem bad_ne {p t g e} (h : bad p t g e) (he : 0 < e) : t ≠ g := by
  rintro rfl
  obtain ⟨k,hk⟩ := h
  have same : miss t t = fun _ => 0 := by funext x; simp [miss]
  rw [same,wconst,zero_mul] at hk
  exact (lt_asymm he hk)

private theorem envelope {p : Point → ℝ} (t : Hyp) {e : ℝ} (he : 0 < e) (s : List Point) :
    event p t e s ≤ (badFit p t .central e s + badFit p t .fallback e s) +
      nominations (nominate p t e) s := by
  classical
  have fits0 := (observe_fits _ _ _).mp
    (select_fits (observe t s) t ((observe_fits t t s).mpr (fun _ _ => rfl)))
  have hbase := add_nonneg (badFit_pos p t .central e s) (badFit_pos p t .fallback e s)
  have hn := nominations_nonneg (nominate_pos p t e) s
  unfold event
  split
  next h =>
    cases sel : select (observe t s) with
    | central =>
      rw [sel] at fits0 h
      have hc : badFit p t .central e s = 1 := by simp [badFit,h,agreementProduct_one fits0]
      rw [hc]
      exact le_trans (le_add_of_nonneg_right (badFit_pos ..)) (le_add_of_nonneg_right hn)
    | fallback =>
      rw [sel] at fits0 h
      have hf : badFit p t .fallback e s = 1 := by simp [badFit,h,agreementProduct_one fits0]
      rw [hf]
      exact le_trans (le_add_of_nonneg_left (badFit_pos ..)) (le_add_of_nonneg_right hn)
    | named a =>
      rw [sel] at fits0 h
      apply le_add_of_nonneg_of_le hbase
      apply nomination_mem (nominate_pos p t e) (named_marker sel (bad_ne h he))
      intro u hu
      have eq := agreementProduct_one (fun x hx => fits0 x (hu x hx))
      simp [nominate,badFit,h,eq]
  next _ => exact add_nonneg hbase hn

private theorem pac {p : Point → ℝ} (hp : Law p) (t m e) (hm : 1 ≤ m)
    (e0 : 0 < e) (e1 : e < 1) (k) :
    iid p k m (event p t e) ≤ 2*(1-e)^m + (m:ℝ)*(1-e)^(m-1) := by
  cases m with
  | zero => omega
  | succ m =>
    have qpos : 0 ≤ (1-e)^m := pow_nonneg (sub_nonneg.mpr e1.le) _
    have hb (x : Point) : iid p k m (nominate p t e x) ≤ (1-e)^m := by
      cases x with
      | ordinary _ => simpa [nominate,zero_iid] using qpos
      | marker a => exact fixed_bound hp t _ e e1.le k m
    have hsum : weight p k (fun x => iid p k m (nominate p t e x)) ≤ (1-e)^m := by
      calc
        _ ≤ weight p k (fun _ => (1-e)^m) := wmono hp.1 k hb
        _ = _ := wconst p k _
        _ ≤ _ := (mul_le_mul_of_nonneg_left (hp.2.1 k) qpos).trans (by simp)
    apply le_trans (imono hp.1 k (m+1) (envelope t e0))
    rw [iadd, iadd, iid_nominations, two_mul]
    exact add_le_add (add_le_add (fixed_bound hp t _ e e1.le k _)
      (fixed_bound hp t _ e e1.le k _)) (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))

private theorem two_lt_three_real : (2 : ℝ) < 3 := by
  exact_mod_cast (show (2 : Nat) < 3 by decide)

private theorem pref_bounds (a : Nat) : 0 < pref (.named a) ∧ pref (.named a) < 3 := by
  have ha : 0 ≤ (a : ℝ) := Nat.cast_nonneg _
  have ha1 : 0 < (a : ℝ) + 1 := add_pos_of_nonneg_of_pos ha zero_lt_one
  have lo : 0 ≤ (1 : ℝ) / ((a : ℝ)+1) := div_nonneg zero_le_one ha1.le
  have hi : (1 : ℝ) / ((a : ℝ)+1) ≤ 1 :=
    (div_le_iff₀ ha1).mpr (by simp)
  change 0 < 2 - _ ∧ 2 - _ < 3
  exact ⟨sub_pos.mpr (lt_of_le_of_lt hi one_lt_two),
    lt_of_le_of_lt (sub_le_self _ lo) two_lt_three_real⟩

private theorem pref_inj : Function.Injective pref := by
  intro g h eq
  have z3 : (0:ℝ) < 3 := lt_trans zero_lt_one (lt_trans one_lt_two two_lt_three_real)
  cases g <;> cases h
  all_goals try rfl
  case central.fallback => exact False.elim (z3.ne' eq)
  case fallback.central => exact False.elim (z3.ne eq)
  case central.named a => exact False.elim ((pref_bounds a).2.ne' eq)
  case named.central a => exact False.elim ((pref_bounds a).2.ne eq)
  case fallback.named a => exact False.elim ((pref_bounds a).1.ne eq)
  case named.fallback a => exact False.elim ((pref_bounds a).1.ne' eq)
  case named.named a b =>
    change 2 - 1 / ((a:ℝ)+1) = 2 - 1 / ((b:ℝ)+1) at eq
    have invEq := sub_right_injective eq
    simpa using invEq

private theorem minimal (s) (g) (ok : fits g s) :
    pref (select s) ≤ pref g := by
  classical
  unfold select
  split
  next hf =>
    cases g with
    | central => exact (lt_trans zero_lt_one (lt_trans one_lt_two two_lt_three_real)).le
    | fallback => exact le_rfl
    | named a => exact (pref_bounds a).1.le
  next hf =>
    split
    next hn =>
      cases g with
      | central => exact (pref_bounds _).2.le
      | fallback => contradiction
      | named b => rw [named_unique hf hn.choose_spec ok]
    next hn =>
      cases g with
      | central => exact le_rfl
      | fallback => contradiction
      | named b => exact False.elim (hn ⟨b,ok⟩)

/-- This fixed regularizer has a unique consistent minimum on every realizable sample.
Its selected disagreements shatter arbitrarily many ordinary points, and its iid error
probability satisfies the distribution-free bound from the draft. -/
theorem selectedSeparation :
    (∃ enc : Point → Nat, Function.Injective enc) ∧
    (∃ enc : Hyp → Nat, Function.Injective enc) ∧
    Function.Injective label ∧ Function.Injective pref ∧ (∀ g, 0 ≤ pref g) ∧
    (∀ s t, fits t s → fits (select s) s ∧
      ∀ g, fits g s → (g = select s ∨ pref (select s) < pref g)) ∧
    (∀ n : Nat, ∀ v : Nat → Bool, ∃ s : List Point, ∀ i < n,
      (label (select (observe .central s)) (.ordinary i) ≠ label .central (.ordinary i)
        ↔ v i = true)) ∧
    (∀ p : Point → ℝ, Law p → ∀ (t : Hyp) (m : Nat) (e : ℝ),
      1 ≤ m → 0 < e → e < 1 → ∀ k,
      iid p k m (event p t e) ≤ 2 * (1-e)^m + (m:ℝ) * (1-e)^(m-1)) := by
  refine ⟨?_, ?_, distinct_hypotheses, pref_inj, ?_, ?_, shatters, ?_⟩
  · refine ⟨fun | .ordinary i => 2*i | .marker i => 2*i+1, ?_⟩
    intro x y eq
    cases x <;> cases y <;> simp_all <;> omega
  · refine ⟨fun | .central => 0 | .fallback => 1 | .named i => i+2, ?_⟩
    intro x y eq
    cases x <;> cases y <;> simp_all
  · intro g
    cases g with
    | central => exact (lt_trans zero_lt_one (lt_trans one_lt_two two_lt_three_real)).le
    | fallback => exact le_rfl
    | named a => exact (pref_bounds a).1.le
  · intro s t ht
    refine ⟨select_fits s t ht, ?_⟩
    intro g hg
    obtain lt | eq := lt_or_eq_of_le (minimal s g hg)
    · exact Or.inr lt
    · exact Or.inl (pref_inj eq.symm)
  · intro p hp t m e hm e0 e1 k
    exact pac hp t m e hm e0 e1 k

end SelectedDisagreement

end

@[expose] public section
namespace SelectedRate

/-- For positive accuracy and confidence parameters, the selected-disagreement
sample bound is eventually below the confidence parameter. -/
theorem decays {ε δ : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hδ : 0 < δ) :
    ∃ N : Nat, ∀ m ≥ N, 2 * (1-ε)^m + (m : ℝ) * (1-ε)^(m-1) < δ := by
  -- Bernoulli bounds ε/2 times the sample bound by the geometric sequence (1 − ε/2)^m.
  let q : ℝ := 1-ε
  let b : ℝ := ε/2
  have hq : 0 ≤ q := (sub_pos.mpr hε').le
  have hb : 0 < b := half_pos hε
  have hsmall : q+b < 1 := by
    calc
      q+b < q+ε := add_lt_add_right (half_lt_self hε) _
      _ = 1 := sub_add_cancel _ _
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (mul_pos hδ hb) hsmall
  refine ⟨N, fun m hm => ?_⟩
  have hpower := pow_le_pow_of_le_one (add_nonneg hq hb.le) hsmall.le hm
  have hbern := pow_add_mul_le_add_pow hq (add_nonneg (mul_nonneg (zero_le_two) hq) hb.le) m
  have hfirst : (2 * q^m) * b ≤ q^m := by
    calc
      (2 * q^m) * b = (b+b) * q^m := by
        rw [← two_mul]
        ac_rfl
      _ = ε * q^m := by rw [show b+b = ε from add_halves ε]
      _ ≤ 1 * q^m := mul_le_mul_of_nonneg_right hε'.le (pow_nonneg hq _)
      _ = q^m := one_mul _
  apply lt_of_mul_lt_mul_right _ hb.le
  change (2 * q^m + (m : ℝ) * q^(m-1)) * b < δ*b
  rw [add_mul]
  exact ((add_le_add_left hfirst _).trans hbern).trans_lt (hpower.trans_lt hN)

end SelectedRate

end

@[expose] public section
namespace SelectedDisagreement

/-- Probability of selecting a hypothesis with disagreement mass greater than ε after m IID
draws. The increasing finite sample cubes exhaust all ordered m-tuples of this countable domain. -/
noncomputable def errorProbability (p : Point → ℝ) (t : Hyp) (m : Nat) (ε : ℝ) : ℝ :=
  sSup (Set.range (fun k => iid p k m (event p t ε)))

/-- The full IID error probability obeys the sample bound. A single sample threshold
works for every distribution and every target at the given accuracy and confidence. -/
theorem pacProbability {ε : ℝ} (positive : 0 < ε) (small : ε < 1) :
    (∀ p, Law p → ∀ t m, 1 ≤ m → errorProbability p t m ε ≤
      2 * (1-ε)^m + (m : ℝ) * (1-ε)^(m-1)) ∧
    (∀ δ : ℝ, 0 < δ → ∃ N : Nat, ∀ m ≥ N, ∀ p, Law p → ∀ t, errorProbability p t m ε < δ) := by
  obtain ⟨_, _, _, _, _, _, _, finiteBound⟩ := selectedSeparation
  have bound (p) (law : Law p) (t m) (hm : 1 ≤ m) :
      errorProbability p t m ε ≤ 2 * (1-ε)^m + (m : ℝ) * (1-ε)^(m-1) := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨k, rfl⟩
    exact finiteBound p law t m ε hm positive small k
  refine ⟨bound, ?_⟩
  intro δ hd
  obtain ⟨N, eventually⟩ := SelectedRate.decays positive small hd
  refine ⟨max 1 N, ?_⟩
  intro m hm p law t
  exact (bound p law t m ((Nat.le_max_left ..).trans hm)).trans_lt
    (eventually m ((Nat.le_max_right ..).trans hm))

end SelectedDisagreement

end
