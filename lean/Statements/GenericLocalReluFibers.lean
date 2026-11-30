module
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Topology.Order.MonotoneContinuity
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Analysis.Normed.Group.Constructions
@[expose] public section
open Set Filter
open scoped Topology
namespace ReluStability
def middle (a b c : ℝ) : ℝ := max (min a b) (min (max a b) c)
theorem middle_left (a b : ℝ) : middle a b a = a := by
  unfold middle
  rcases le_total a b with h|h <;> simp [h]
theorem middle_right (a b : ℝ) : middle a b b = b := by
  unfold middle
  rcases le_total a b with h|h <;> simp [h]
theorem middle_self (a c : ℝ) : middle a a c = a := by simp [middle]
theorem middle_bounds (a b c : ℝ) :
    min a b ≤ middle a b c ∧ middle a b c ≤ max a b :=
  ⟨le_max_left ..,max_le ((min_le_left ..).trans (le_max_left ..)) (min_le_left ..)⟩
theorem middle_abs (a b c : ℝ) : |middle a b c - a| ≤ |b-a| := by
  obtain ⟨hl,hr⟩ := middle_bounds a b c
  rcases le_total a b with h|h <;> simp [h] at hl hr <;> rw [abs_le] <;> simp [abs_of_nonneg,abs_of_nonpos,h] <;> constructor <;> linarith
theorem middle_strict {a b c d e f : ℝ} (hab : a < b) (hcd : c < d) (hef : e < f) :
    middle a c e < middle b d f := by
  unfold middle
  exact max_lt_max (min_lt_min hab hcd) (min_lt_min (max_lt_max hab hcd) hef)
theorem middle_continuous {B : Type*} [TopologicalSpace B] {a b c : B → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous fun t => middle (a t) (b t) (c t) :=
  (ha.min hb).max ((ha.max hb).min hc)
def SameSide (t u s : ℝ) : Prop := (t<s ↔ u<s) ∧ (t=s ↔ u=s)
noncomputable def oneMove (t u s z : ℝ) : ℝ :=
  middle z (z+(u-t)) (s + ((u-s)/(t-s))*(z-s))
theorem oneMove_start (t u s : ℝ) (h : SameSide t u s) : oneMove t u s t = u := by
  by_cases he : t = s
  · have he' := h.2.mp he
    subst s; subst u; simp [oneMove,middle]
  rw [oneMove,div_mul_cancel₀ _ (sub_ne_zero.mpr he)]
  rw [show s+(u-s)=u by ring,show t+(u-t)=u by ring,middle_right]
theorem oneMove_fixed (t u s : ℝ) : oneMove t u s s = s := by simp [oneMove,middle_left]
theorem oneMove_abs (t u s z : ℝ) : |oneMove t u s z-z| ≤ |u-t| := by
  simpa [oneMove] using middle_abs z (z+(u-t)) (s+((u-s)/(t-s))*(z-s))
theorem oneMove_mono {t u s : ℝ} (h : SameSide t u s) : StrictMono (oneMove t u s) := by
  by_cases he : t=s
  · have he' := h.2.mp he
    subst s; subst u
    intro a b hlt
    simpa [oneMove,middle_self] using hlt
  have hu : u ≠ s := mt h.2.mpr he
  have hp : 0 < (u-s)/(t-s) := by
    rcases lt_or_gt_of_ne he with hl|hr
    · exact div_pos_of_neg_of_neg (sub_neg.mpr (h.1.mp hl)) (sub_neg.mpr hl)
    · exact div_pos (sub_pos.mpr (lt_of_le_of_ne (le_of_not_gt (mt h.1.mpr hr.not_gt)) hu.symm)) (sub_pos.mpr hr)
  intro a b hab
  exact middle_strict hab (by linarith) (by nlinarith only [mul_pos hp (sub_pos.mpr hab)])
theorem oneMove_continuous {B : Type*} [TopologicalSpace B] {t u s z : B → ℝ}
    (ht : Continuous t) (hu : Continuous u) (hs : Continuous s) (hz : Continuous z)
    (h : ∀ b, SameSide (t b) (u b) (s b)) :
    Continuous fun b => oneMove (t b) (u b) (s b) (z b) := by
  apply continuous_iff_continuousAt.mpr
  intro b
  by_cases he : t b = s b
  · have hu' : u b - t b = 0 := sub_eq_zero.mpr ((h b).2.mp he |>.trans he.symm)
    have hlim : Tendsto (fun v => oneMove (t v) (u v) (s v) (z v) - z v) (𝓝 b) (𝓝 0) := by
      apply squeeze_zero_norm (fun v => oneMove_abs ..)
      simpa [hu'] using ((hu.sub ht).abs.continuousAt (x:=b)).tendsto
    have hv : oneMove (t b) (u b) (s b) (z b) = z b := by simp [oneMove,hu',middle_self]
    rw [ContinuousAt,hv]
    simpa only [sub_add_cancel,zero_add] using hlim.add (hz.continuousAt (x:=b)).tendsto
  · apply ((hz.continuousAt.min (hz.add (hu.sub ht)).continuousAt).max
      ((hz.continuousAt.max (hz.add (hu.sub ht)).continuousAt).min ?_))
    exact hs.continuousAt.add (((hu.sub hs).continuousAt.div (ht.sub hs).continuousAt (sub_ne_zero.mpr he)).mul (hz.sub hs).continuousAt)
end ReluStability
open Set Filter
open scoped Topology
namespace ReluStability
noncomputable def move (t u : ℝ) : List ℝ → ℝ → ℝ
  | [], z => z + (u-t)
  | s :: ss, z => middle (move t u ss z) (oneMove t u s z) z
theorem move_abs (t u : ℝ) (ss : List ℝ) (z : ℝ) : |move t u ss z - z| ≤ |u-t| := by
  induction ss with
  | nil => simp [move]
  | cons s ss ih =>
    obtain ⟨hl,hr⟩ := middle_bounds (move t u ss z) (oneMove t u s z) z
    obtain ⟨ha,hb⟩ := abs_le.mp ih
    obtain ⟨hc,hd⟩ := abs_le.mp (oneMove_abs t u s z)
    apply abs_le.mpr
    change min _ _ ≤ move t u (s::ss) z at hl
    change move t u (s::ss) z ≤ max _ _ at hr
    constructor
    · have := (le_min (show z-|u-t| ≤ move t u ss z by linarith) (by linarith : z-|u-t| ≤ oneMove t u s z)).trans hl
      linarith
    · have := hr.trans (max_le (show move t u ss z ≤ z+|u-t| by linarith) (by linarith : oneMove t u s z ≤ z+|u-t|))
      linarith
theorem move_start (t u : ℝ) (ss : List ℝ) (h : ∀ s ∈ ss, SameSide t u s) : move t u ss t = u := by
  induction ss with
  | nil => simp [move]
  | cons s ss ih => rw [move,ih (fun l hl => h l (List.mem_cons_of_mem _ hl)),oneMove_start _ _ _ (h s (by simp)),middle_self]
theorem move_fixed (t u : ℝ) (ss : List ℝ) {s : ℝ} (hs : s ∈ ss) : move t u ss s = s := by
  induction ss with
  | nil => simp at hs
  | cons k ks ih =>
    rcases List.mem_cons.mp hs with rfl | hs
    · rw [move,oneMove_fixed,middle_right]
    · rw [move,ih hs,middle_left]
theorem move_mono {t u : ℝ} (ss : List ℝ) (h : ∀ s ∈ ss, SameSide t u s) : StrictMono (move t u ss) := by
  induction ss with
  | nil => intro x y hxy; change x+(u-t) < y+(u-t); linarith
  | cons s ss ih =>
    intro a b hxy
    exact middle_strict
      (ih (fun l hl => h l (List.mem_cons_of_mem _ hl)) hxy)
      (oneMove_mono (h s (by simp)) hxy) hxy
theorem move_same (t : ℝ) (ss : List ℝ) (z : ℝ) : move t t ss z = z := by
  have h := move_abs t t ss z
  simpa only [sub_self,abs_zero,abs_nonpos_iff,sub_eq_zero] using h
theorem move_continuous {B : Type*} [TopologicalSpace B] {t u z : B → ℝ} (ss : List (B → ℝ))
    (ht : Continuous t) (hu : Continuous u) (hz : Continuous z)
    (hs : ∀ s ∈ ss, Continuous s) (h : ∀ b s, s ∈ ss → SameSide (t b) (u b) (s b)) :
    Continuous fun b => move (t b) (u b) (ss.map (fun s => s b)) (z b) := by
  induction ss with
  | nil => exact hz.add (hu.sub ht)
  | cons s ss ih =>
    exact middle_continuous
      (ih (fun k hk => hs k (List.mem_cons_of_mem _ hk)) (fun b k hk => h b k (List.mem_cons_of_mem _ hk)))
      (oneMove_continuous ht hu (hs s (by simp)) hz (fun b => h b s (by simp))) hz
theorem move_surjective {t u : ℝ} (ss : List ℝ) (h : ∀ s ∈ ss, SameSide t u s) : Function.Surjective (move t u ss) := by
  have hc : Continuous (move t u ss) := by
    have hh := move_continuous (ss.map fun s => fun _ : ℝ => s) (t:=fun _ => t) (u:=fun _ => u) (z:=id)
      continuous_const continuous_const continuous_id (by simp only [List.mem_map,forall_exists_index,and_imp]; rintro _ s _ rfl; exact continuous_const) (by simpa using fun (_ : ℝ) => h)
    simpa [List.map_map,Function.comp_def] using hh
  intro y
  let low := y-|u-t|
  let high := y+|u-t|
  have h₁ := (abs_le.mp (move_abs t u ss low)).2
  have h₂ := (abs_le.mp (move_abs t u ss high)).1
  have hl : move t u ss low ≤ y := by dsimp [low] at *; linarith
  have hr : y ≤ move t u ss high := by dsimp [high] at *; linarith
  exact intermediate_value_univ low high hc ⟨hl,hr⟩
theorem ordered_transport {B : Type*} [TopologicalSpace B] (xs : List ((B → ℝ) × (B → ℝ)))
    (hc : ∀ f ∈ xs, Continuous f.1 ∧ Continuous f.2)
    (ho : ∀ b, ∀ f ∈ xs, ∀ g ∈ xs, (f.1 b < g.1 b ↔ f.2 b < g.2 b) ∧ (f.1 b = g.1 b ↔ f.2 b = g.2 b)) :
    ∃ F : B → ℝ ≃o ℝ, Continuous (fun z : B×ℝ => F z.1 z.2) ∧
      (∀ b, ∀ f ∈ xs, F b (f.1 b) = f.2 b) ∧ (∀ b, (∀ f ∈ xs, f.1 b = f.2 b) → ∀ x, F b x = x) := by
  induction xs with
  | nil => exact ⟨fun _ => OrderIso.refl _,continuous_snd,by simp,by simp⟩
  | cons f xs ih =>
    have hin (g) (hg : g ∈ xs) := List.mem_cons_of_mem f hg
    obtain ⟨F,hF,hland,hid⟩ := ih (fun g hg => hc g (hin g hg)) (fun b g hg k hk => ho b g (hin _ hg) k (hin _ hk))
    let t := fun b => F b (f.1 b)
    let u := f.2
    let old := xs.map Prod.snd
    have same (b) (g) (hg : g ∈ xs) : SameSide (t b) (u b) (g.2 b) := by
      obtain ⟨hl,he⟩ := ho b f (by simp) g (hin _ hg)
      have hlt : t b < g.2 b ↔ f.1 b < g.1 b := by rw [←hland b g hg]; exact (F b).lt_iff_lt
      have heq : t b = g.2 b ↔ f.1 b = g.1 b := by rw [←hland b g hg]; exact (F b).injective.eq_iff
      exact ⟨hlt.trans hl,heq.trans he⟩
    have oldSide b : ∀ s ∈ old.map (fun s => s b), SameSide (t b) (u b) s := by
      simp only [old,List.map_map,List.mem_map,forall_exists_index,and_imp,Function.comp_apply]
      rintro _ g hg rfl
      exact same b g hg
    let G (b : B) : ℝ ≃o ℝ := (F b).trans
      ((move_mono _ (oldSide b)).orderIsoOfSurjective _ (move_surjective _ (oldSide b)))
    refine ⟨G,?_,?_,?_⟩
    · let Y := xs.map (fun g => fun z : B×ℝ => g.2 z.1)
      have ht : Continuous t := hF.comp (continuous_id.prodMk (hc f (by simp)).1)
      have hY : ∀ s ∈ Y, Continuous s := by
        simp only [Y,List.mem_map,forall_exists_index,and_imp]
        rintro _ g hg rfl
        exact (hc g (hin _ hg)).2.comp continuous_fst
      have hY' (z : B×ℝ) : ∀ s ∈ Y, SameSide (t z.1) (u z.1) (s z) := by
        simp only [Y,List.mem_map,forall_exists_index,and_imp]
        rintro _ g hg rfl
        exact same _ _ hg
      have HH := move_continuous Y (ht.comp continuous_fst) ((hc f (by simp)).2.comp continuous_fst) hF hY (fun z s hs => hY' z s hs)
      simpa only [G,OrderIso.trans_apply,StrictMono.coe_orderIsoOfSurjective,old,List.map_map,Y,Function.comp_def] using HH
    · intro b k hk
      rcases List.mem_cons.mp hk with rfl|hk
      · exact move_start _ _ _ (oldSide b)
      · change move _ _ _ (F b (k.1 b)) = k.2 b
        rw [hland b k hk]
        exact move_fixed _ _ _ (List.mem_map.mpr ⟨k.2,List.mem_map.mpr ⟨k,hk,rfl⟩,rfl⟩)
    · intro b h x
      have hh := hid b (fun g hg => h g (hin _ hg))
      change move (F b (f.1 b)) (f.2 b) _ (F b x) = x
      rw [hh,hh,h f (by simp),move_same]
end ReluStability
open Set
namespace ReluStability
abbrev Input (d : ℕ) := Fin d → ℝ
structure Family (B X : Type*) [TopologicalSpace B] [TopologicalSpace X] where
  map : B → X ≃ₜ X
  forward : Continuous (fun z : B×X => map z.1 z.2)
  backward : Continuous (fun z : B×X => (map z.1).symm z.2)
def Family.identity (B X : Type*) [TopologicalSpace B] [TopologicalSpace X] : Family B X :=
  ⟨fun _ => Homeomorph.refl _,continuous_snd,continuous_snd⟩
theorem inverse_continuous {B : Type*} [TopologicalSpace B] (G : B → ℝ ≃o ℝ)
    (hg : Continuous (fun z : B×ℝ => G z.1 z.2)) :
    Continuous (fun z : B×ℝ => (G z.1).symm z.2) := by
  apply OrderTopology.continuous_iff.mpr
  intro a
  have hf : Continuous (fun z : B×ℝ => G z.1 a) := hg.comp (continuous_fst.prodMk continuous_const)
  constructor
  · convert isOpen_lt hf continuous_snd using 1
    ext z
    exact (G z.1).lt_symm_apply
  · convert isOpen_lt continuous_snd hf using 1
    ext z
    exact (G z.1).symm_apply_lt
theorem continuous_cons {B : Type*} [TopologicalSpace B] {d : ℕ} {f : B → ℝ} {g : B → Input d}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun z => Fin.cons (α:=fun _ => ℝ) (f z) (g z)) := by
  apply continuous_pi
  intro j
  induction j using Fin.cases with
  | zero => exact hf
  | succ i => exact (continuous_apply i).comp hg
theorem continuous_tail {d : ℕ} : Continuous (Fin.tail (α:=fun _ => ℝ) : Input (d+1) → Input d) :=
  continuous_pi fun i => continuous_apply i.succ
noncomputable def liftForward {B : Type*} [TopologicalSpace B] {d : ℕ} (H : Family B (Input d))
    (G : B×Input d → ℝ ≃o ℝ) (b : B) (x : Input (d+1)) : Input (d+1) :=
  Fin.cons (G (b,Fin.tail x) (x 0)) (H.map b (Fin.tail x))
noncomputable def liftBackward {B : Type*} [TopologicalSpace B] {d : ℕ} (H : Family B (Input d))
    (G : B×Input d → ℝ ≃o ℝ) (b : B) (x : Input (d+1)) : Input (d+1) :=
  let y := (H.map b).symm (Fin.tail x)
  Fin.cons ((G (b,y)).symm (x 0)) y
theorem liftForward_continuous {B : Type*} [TopologicalSpace B] {d : ℕ} (H : Family B (Input d))
    (G : B×Input d → ℝ ≃o ℝ) (hG : Continuous (fun z : (B×Input d)×ℝ => G z.1 z.2)) :
    Continuous (fun z : B×Input (d+1) => liftForward H G z.1 z.2) := by
  have hy : Continuous (fun z : B×Input (d+1) => (z.1,Fin.tail z.2)) :=
    continuous_fst.prodMk (continuous_tail.comp continuous_snd)
  exact continuous_cons (hG.comp (hy.prodMk ((continuous_apply 0).comp continuous_snd))) (H.forward.comp hy)
theorem liftBackward_continuous {B : Type*} [TopologicalSpace B] {d : ℕ} (H : Family B (Input d))
    (G : B×Input d → ℝ ≃o ℝ) (hG : Continuous (fun z : (B×Input d)×ℝ => G z.1 z.2)) :
    Continuous (fun z : B×Input (d+1) => liftBackward H G z.1 z.2) := by
  have hy : Continuous (fun z : B×Input (d+1) => (H.map z.1).symm (Fin.tail z.2)) :=
    H.backward.comp (continuous_fst.prodMk (continuous_tail.comp continuous_snd))
  exact continuous_cons ((inverse_continuous _ hG).comp ((continuous_fst.prodMk hy).prodMk
    ((continuous_apply 0).comp continuous_snd))) hy
noncomputable def Family.lift {B : Type*} [TopologicalSpace B] {d : ℕ} (H : Family B (Input d))
    (G : B×Input d → ℝ ≃o ℝ) (hG : Continuous (fun z : (B×Input d)×ℝ => G z.1 z.2)) :
    Family B (Input (d+1)) where
  map b :=
    { toFun := liftForward H G b
      invFun := liftBackward H G b
      left_inv := fun x => by simp [liftForward,liftBackward]
      right_inv := fun x => by simp [liftForward,liftBackward]
      continuous_toFun := (liftForward_continuous H G hG).comp (continuous_const.prodMk continuous_id)
      continuous_invFun := (liftBackward_continuous H G hG).comp (continuous_const.prodMk continuous_id) }
  forward := liftForward_continuous H G hG
  backward := liftBackward_continuous H G hG
end ReluStability
open MeasureTheory MeasureTheory.Measure Filter Set
open scoped Topology
namespace ReluStability
abbrev Params (p : ℕ) := Fin p → ℝ
abbrev Coeff (p : ℕ) := MvPolynomial (Fin p) ℝ
theorem ae_polynomial_ne {p : ℕ} (q : Coeff p) (hq : q ≠ 0) :
    ∀ᵐ x : Params p ∂volume, MvPolynomial.eval x q ≠ 0 := by
  induction p with
  | zero =>
    obtain ⟨r,hr⟩ := (MvPolynomial.isEmptyRingEquiv ℝ (Fin 0)).symm.surjective q
    rw [MvPolynomial.isEmptyRingEquiv_symm_apply] at hr
    subst q
    have hr' : r ≠ 0 := fun e => hq (e ▸ map_zero _)
    exact Eventually.of_forall fun x => by simpa using hr'
  | succ p ih =>
    let f := MvPolynomial.finSuccEquiv ℝ p q
    have hf : f ≠ 0 := by simpa [f] using hq
    obtain ⟨i,hi⟩ : ∃ i, f.coeff i ≠ 0 := by
      by_contra! hz
      apply hf
      apply Polynomial.ext
      intro i
      simpa using hz i
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p+1) => ℝ) 0
    have hm : MeasurableSet {u : ℝ × Params p | MvPolynomial.eval (Fin.cons (α:=fun _ => ℝ) u.1 u.2) q ≠ 0} := by
      have hc : Continuous fun u : ℝ × Params p => Fin.cons (α:=fun _ => ℝ) u.1 u.2 := by
        apply continuous_pi
        intro j
        induction j using Fin.cases with
        | zero => exact continuous_fst
        | succ i => exact (continuous_apply i).comp continuous_snd
      exact (isOpen_ne_fun (q.continuous_eval.comp hc) continuous_const).measurableSet
    have hp : ∀ᵐ u : ℝ × Params p ∂volume, MvPolynomial.eval (Fin.cons (α:=fun _ => ℝ) u.1 u.2) q ≠ 0 := by
      apply (ae_prod_iff_ae_ae hm).mpr
      apply (ae_ae_comm (p:=fun z x => MvPolynomial.eval (Fin.cons z x) q ≠ 0) hm).mpr
      filter_upwards [ih _ hi] with x hx
      have hmap : f.map (MvPolynomial.eval x) ≠ 0 := by
        intro he
        apply hx
        simpa using congrArg (fun t : Polynomial ℝ => t.coeff i) he
      have hfin := (Polynomial.finite_setOfPred_isRoot hmap).measure_zero (volume : Measure ℝ)
      rw [ae_iff]
      simpa only [MvPolynomial.eval_eq_eval_mv_eval',not_not,Polynomial.IsRoot,f] using hfin
    have hall := (volume_preserving_piFinSuccAbove (fun _ : Fin (p+1) => ℝ) 0).quasiMeasurePreserving.ae hp
    filter_upwards [hall] with x hx
    convert hx using 3
    ext i
    induction i using Fin.cases with
    | zero => rfl
    | succ j => simp [MeasurableEquiv.piFinSuccAbove,Fin.insertNthEquiv,Fin.tail]
def Good {p : ℕ} (polys : List (Coeff p)) : Set (Params p) :=
  {x | ∀ q ∈ polys, q ≠ 0 → MvPolynomial.eval x q ≠ 0}
theorem good_locus {p : ℕ} (polys : List (Coeff p)) :
    IsOpen (Good polys) ∧ Dense (Good polys) ∧ ∀ᵐ x ∂volume, x ∈ Good polys := by
  have hopen : IsOpen (Good polys) := by
    induction polys with
    | nil => simp [Good]
    | cons q qs ih =>
      by_cases hq : q = 0
      · simpa [Good,hq] using ih
      · have he : Good (q::qs) = {x | MvPolynomial.eval x q ≠ 0} ∩ Good qs := by ext; simp [Good,hq]
        rw [he]
        exact (isOpen_ne_fun q.continuous_eval continuous_const).inter ih
  have hae : ∀ᵐ x ∂volume, x ∈ Good polys := by
    clear hopen
    induction polys with
    | nil => simp [Good]
    | cons q qs ih =>
      by_cases hq : q = 0
      · simpa [Good,hq] using ih
      · filter_upwards [ih,ae_polynomial_ne q hq] with x hx he
        simpa [Good,hq,he] using hx
  exact ⟨hopen,volume.dense_of_ae hae,hae⟩
end ReluStability
open SignType Set Filter
open scoped Topology
namespace ReluStability
structure Form (p d : ℕ) where
  bias : Coeff p
  weight : Fin d → Coeff p
noncomputable def Form.eval {p d : ℕ} (f : Form p d) (θ : Params p) (x : Input d) : ℝ :=
  MvPolynomial.eval θ f.bias + ∑ i, MvPolynomial.eval θ (f.weight i) * x i
theorem Form.continuous_eval {p d : ℕ} (f : Form p d) :
    Continuous (fun z : Params p × Input d => f.eval z.1 z.2) := by
  unfold eval
  exact (f.bias.continuous_eval.comp continuous_fst).add (continuous_finsetSum _ fun j _ =>
    ((f.weight j).continuous_eval.comp continuous_fst).mul ((continuous_apply j).comp continuous_snd))
noncomputable def Form.scale {p d : ℕ} (a : Coeff p) (f : Form p d) : Form p d :=
  ⟨a*f.bias,fun i => a*f.weight i⟩
noncomputable def Form.sub {p d : ℕ} (f g : Form p d) : Form p d :=
  ⟨f.bias-g.bias,fun i => f.weight i-g.weight i⟩
def Form.tail {p d : ℕ} (f : Form p (d+1)) : Form p d :=
  ⟨f.bias,fun i => f.weight i.succ⟩
def Form.lead {p d : ℕ} (f : Form p (d+1)) := f.weight 0
noncomputable def Form.resultant {p d : ℕ} (f g : Form p (d+1)) : Form p d :=
  (g.tail.scale f.lead).sub (f.tail.scale g.lead)
theorem Form.eval_scale {p d : ℕ} (a : Coeff p) (f : Form p d) (θ : Params p) (x : Input d) :
    (f.scale a).eval θ x = MvPolynomial.eval θ a * f.eval θ x := by
  simp [eval,scale,mul_add,Finset.mul_sum,mul_assoc]
theorem Form.eval_sub {p d : ℕ} (f g : Form p d) (θ : Params p) (x : Input d) :
    (f.sub g).eval θ x = f.eval θ x - g.eval θ x := by
  simp only [sub,eval,map_sub,sub_mul,Finset.sum_sub_distrib]
  ring
theorem Form.eval_split {p d : ℕ} (f : Form p (d+1)) (θ : Params p) (x : Input (d+1)) :
    f.eval θ x = MvPolynomial.eval θ f.lead * x 0 + f.tail.eval θ (Fin.tail x) := by
  rw [eval,Fin.sum_univ_succ]
  dsimp [lead,tail,eval,Fin.tail]
  ring
noncomputable def Form.root {p d : ℕ} (f : Form p (d+1)) (θ : Params p) (x : Input d) : ℝ :=
  -f.tail.eval θ x / MvPolynomial.eval θ f.lead
theorem Form.root_sub {p d : ℕ} (f g : Form p (d+1)) (θ : Params p) (x : Input d)
    (hf : MvPolynomial.eval θ f.lead ≠ 0) (hg : MvPolynomial.eval θ g.lead ≠ 0) :
    f.root θ x - g.root θ x = (f.resultant g).eval θ x /
      (MvPolynomial.eval θ f.lead * MvPolynomial.eval θ g.lead) := by
  rw [root,root,resultant,eval_sub,eval_scale,eval_scale]
  field_simp
  ring
theorem Form.eval_from_root {p d : ℕ} (f : Form p (d+1)) (θ : Params p) (x : Input (d+1))
    (hf : MvPolynomial.eval θ f.lead ≠ 0) :
    f.eval θ x = MvPolynomial.eval θ f.lead * (x 0 - f.root θ (Fin.tail x)) := by
  rw [eval_split,root]
  field_simp
  ring
theorem sign_of_inverse (x : ℝ) : sign x⁻¹ = sign x := by
  rcases lt_trichotomy x 0 with h|rfl|h
  · rw [sign_neg h,sign_neg (inv_lt_zero.mpr h)]
  · simp
  · rw [sign_pos h,sign_pos (inv_pos.mpr h)]
theorem sign_quotient (x y : ℝ) : sign (x/y) = sign x * sign y := by
  rw [div_eq_mul_inv,sign_mul,sign_of_inverse]
theorem sign_sub_iff (a b c d : ℝ) :
    sign (a-b) = sign (c-d) ↔ ((a<b ↔ c<d) ∧ (a=b ↔ c=d)) := by
  constructor
  · intro h
    have hl (x y : ℝ) : x<y ↔ sign (x-y) = -1 := (sign_eq_neg_one_iff.trans sub_neg).symm
    have he (x y : ℝ) : x=y ↔ sign (x-y) = 0 := (sign_eq_zero_iff.trans sub_eq_zero).symm
    exact ⟨by rw [hl a b,hl c d,h],by rw [he a b,he c d,h]⟩
  · rintro ⟨hl,he⟩
    rcases lt_trichotomy a b with h|h|h
    · rw [sign_neg (sub_neg.mpr h),sign_neg (sub_neg.mpr (hl.mp h))]
    · rw [h,he.mp h]; simp
    · have h' := lt_of_le_of_ne (le_of_not_gt (mt hl.mpr h.not_gt)) (Ne.symm (mt he.mpr h.ne'))
      rw [sign_pos (sub_pos.mpr h),sign_pos (sub_pos.mpr h')]
noncomputable def projected {p d : ℕ} (fs : List (Form p (d+1))) : List (Form p d) :=
  fs.map Form.tail ++ fs.flatMap (fun f => fs.map (Form.resultant f))
noncomputable def discriminants {p : ℕ} : (d : ℕ) → List (Form p d) → List (Coeff p)
  | 0, fs => fs.map Form.bias
  | d+1, fs => fs.map Form.lead ++ discriminants d (projected fs)
theorem signs_near {p : ℕ} (fs : List (Coeff p)) {θ : Params p} (hθ : θ ∈ Good fs) :
    ∀ᶠ η in 𝓝 θ, ∀ q ∈ fs, sign (MvPolynomial.eval θ q) = sign (MvPolynomial.eval η q) := by
  induction fs with
  | nil => simp
  | cons q qs ih =>
    have htail := ih (fun f hf => hθ f (List.mem_cons_of_mem _ hf))
    by_cases hz : q = 0
    · simpa [hz] using htail
    have hx := hθ q (by simp) hz
    have hh : ∀ᶠ η in 𝓝 θ, sign (MvPolynomial.eval θ q) = sign (MvPolynomial.eval η q) := by
      rcases lt_or_gt_of_ne hx with hn|hp
      · filter_upwards [q.continuous_eval.continuousAt.eventually_lt continuousAt_const hn] with x hx
        rw [sign_neg hn,sign_neg hx]
      · filter_upwards [continuousAt_const.eventually_lt q.continuous_eval.continuousAt hp] with x hx
        rw [sign_pos hp,sign_pos hx]
    filter_upwards [hh,htail] with η h₁ h₂
    simpa [h₁] using h₂
end ReluStability
open SignType Set Filter
open scoped Topology
namespace ReluStability
def Aligns {B : Type*} [TopologicalSpace B] {p d : ℕ} (fs : List (Form p d))
    (θ : Params p) (w : B → Params p) (H : Family B (Input d)) : Prop :=
  ∀ b f, f ∈ fs → ∀ x, sign (f.eval θ x) = sign (f.eval (w b) (H.map b x))
theorem lift_arrangement {B : Type*} [TopologicalSpace B] {p d : ℕ} (fs : List (Form p (d+1)))
    (θ : Params p) (w : B → Params p) (hw : Continuous w)
    (hl : ∀ b f, f ∈ fs → sign (MvPolynomial.eval θ f.lead) = sign (MvPolynomial.eval (w b) f.lead))
    (H : Family B (Input d)) (hh : Aligns (projected fs) θ w H)
    (hid : ∀ b, w b = θ → ∀ x, H.map b x = x) :
    ∃ G : Family B (Input (d+1)), Aligns fs θ w G ∧ ∀ b, w b = θ → ∀ x, G.map b x = x := by
  classical
  let active := fs.filter fun f => MvPolynomial.eval θ f.lead ≠ 0
  let left (f : Form p (d+1)) (z : B×Input d) := f.root θ z.2
  let right (f : Form p (d+1)) (z : B×Input d) := f.root (w z.1) (H.map z.1 z.2)
  let knots := active.map fun f => (left f,right f)
  have nh (b) (f) (hf : f ∈ fs) : MvPolynomial.eval θ f.lead = 0 ↔ MvPolynomial.eval (w b) f.lead = 0 := by
    rw [←sign_eq_zero_iff,←sign_eq_zero_iff (a:=MvPolynomial.eval (w b) f.lead),hl b f hf]
  have hc (k) (hk : k ∈ knots) : Continuous k.1 ∧ Continuous k.2 := by
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hk
    obtain ⟨hfs,hlead⟩ := List.mem_filter.mp hf
    have hne : MvPolynomial.eval θ f.lead ≠ 0 := by simpa using hlead
    refine ⟨(f.tail.continuous_eval.comp (continuous_const.prodMk continuous_snd)).neg.div_const _,?_⟩
    exact ((f.tail.continuous_eval.comp ((hw.comp continuous_fst).prodMk H.forward)).neg).div
      (f.lead.continuous_eval.comp (hw.comp continuous_fst)) (fun z => mt (nh z.1 f hfs).mpr hne)
  have ho (z : B×Input d) (i) (hi : i ∈ knots) (j) (hj : j ∈ knots) :
      (i.1 z < j.1 z ↔ i.2 z < j.2 z) ∧ (i.1 z = j.1 z ↔ i.2 z = j.2 z) := by
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hi
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hj
    obtain ⟨hfs,hnf'⟩ := List.mem_filter.mp hf
    obtain ⟨hgs,hng'⟩ := List.mem_filter.mp hg
    have hnf : MvPolynomial.eval θ f.lead ≠ 0 := by simpa using hnf'
    have hng : MvPolynomial.eval θ g.lead ≠ 0 := by simpa using hng'
    apply (sign_sub_iff ..).mp
    change sign (f.root θ z.2-g.root θ z.2) = sign (f.root _ _ - g.root _ _)
    have hd := hh z.1 (f.resultant g) (by
      apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨f,hfs,List.mem_map.mpr ⟨g,hgs,rfl⟩⟩) z.2
    rw [f.root_sub g _ _ hnf hng,f.root_sub g _ _ (mt (nh _ f hfs).mpr hnf) (mt (nh _ g hgs).mpr hng),
      sign_quotient,sign_quotient,sign_mul,sign_mul,hd,hl _ f hfs,hl _ g hgs]
  obtain ⟨T,hT,hland,htid⟩ := ordered_transport knots hc ho
  refine ⟨H.lift T hT,?_,?_⟩
  · intro b f hf x
    have ht : f.tail ∈ projected fs := List.mem_append_left _ (List.mem_map.mpr ⟨f,hf,rfl⟩)
    change sign (f.eval θ x) = sign (f.eval (w b) (liftForward H T b x))
    by_cases hz : MvPolynomial.eval θ f.lead = 0
    · simpa only [f.eval_split,hz,(nh b f hf).mp hz,zero_mul,zero_add,liftForward,Fin.tail_cons] using
        hh b f.tail ht (Fin.tail x)
    · have hk : (left f,right f) ∈ knots := List.mem_map.mpr ⟨f,List.mem_filter.mpr ⟨hf,by simpa using hz⟩,rfl⟩
      have hm : T (b,Fin.tail x) (left f (b,Fin.tail x)) = right f (b,Fin.tail x) := hland (b,Fin.tail x) (left f,right f) hk
      rw [f.eval_from_root _ _ hz,f.eval_from_root _ _ (mt (nh _ f hf).mpr hz),sign_mul,sign_mul,hl _ f hf]
      congr 1
      simp only [liftForward,Fin.cons_zero,Fin.tail_cons]
      change sign (x 0 - left f (b,Fin.tail x)) = sign (T _ (x 0) - right f (b,Fin.tail x))
      rw [←hm]
      exact (sign_sub_iff ..).mpr ⟨(T _).lt_iff_lt.symm,(T _).injective.eq_iff.symm⟩
  · intro b hb x
    have hkn : ∀ k ∈ knots, k.1 (b,Fin.tail x) = k.2 (b,Fin.tail x) := by
      intro k hk
      obtain ⟨f,_,rfl⟩ := List.mem_map.mp hk
      simp [left,right,hb,hid b hb]
    change Fin.cons (T (b,Fin.tail x) (x 0)) (H.map b (Fin.tail x)) = x
    rw [htid _ hkn,hid _ hb,Fin.cons_self_tail]
theorem sweep {B : Type*} [TopologicalSpace B] {p : ℕ} (d : ℕ) (fs : List (Form p d))
    (θ : Params p) (w : B → Params p) (hw : Continuous w)
    (hs : ∀ b q, q ∈ discriminants d fs → sign (MvPolynomial.eval θ q) = sign (MvPolynomial.eval (w b) q)) :
    ∃ H : Family B (Input d), Aligns fs θ w H ∧ ∀ b, w b = θ → ∀ x, H.map b x = x := by
  induction d with
  | zero =>
    refine ⟨Family.identity _ _,?_,fun _ _ _ => rfl⟩
    intro b f hf x
    simpa [Form.eval] using hs b f.bias (List.mem_map.mpr ⟨f,hf,rfl⟩)
  | succ d ih =>
    obtain ⟨H,hh,hid⟩ := ih (projected fs) (fun b q hq => hs b q (List.mem_append_right _ hq))
    exact lift_arrangement fs θ w hw (fun b f hf => hs b f.lead (List.mem_append_left _ (List.mem_map.mpr ⟨f,hf,rfl⟩))) H hh hid
theorem arrangement_stable {p d : ℕ} (fs : List (Form p d)) :
    let U := Good (discriminants d fs)
    IsOpen U ∧ Dense U ∧ (∀ᵐ θ ∂MeasureTheory.volume, θ ∈ U) ∧
      ∀ θ ∈ U, ∃ V : Set (Params p), IsOpen V ∧ θ ∈ V ∧
        ∃ H : Family V (Input d), Aligns fs θ Subtype.val H ∧ ∀ b : V, b.val = θ → ∀ x, H.map b x = x := by
  refine ⟨(good_locus _).1,(good_locus _).2.1,(good_locus _).2.2,?_⟩
  intro θ hθ
  obtain ⟨V,hsub,hopen,hmem⟩ := mem_nhds_iff.mp (signs_near _ hθ)
  refine ⟨V,hopen,hmem,?_⟩
  exact sweep d fs θ Subtype.val continuous_subtype_val (fun b => hsub b.property)
end ReluStability
open Set Filter MeasureTheory ReluStability
open scoped Topology
noncomputable section
namespace LocalFiber

abbrev Point := ReluStability.Input
abbrev Param := ReluStability.Params
def affine {d : ℕ} (b : ℝ) (w x : Point d) : ℝ := b + ∑ j, w j * x j
theorem affine_shift {d : ℕ} (b : ℝ) (w x : Point d) (j : Fin d) (r : ℝ) :
    affine b w (x + Pi.single j r) = affine b w x + w j * r := by
  classical
  simp only [affine, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_assoc]
  congr 2
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    simp [Pi.single_eq_of_ne hkj]
  · simp

/-- Every open region contains a finite affine interpolation batch. -/
theorem interpolation {d : ℕ} {U : Set (Point d)} (ho : IsOpen U) {x : Point d} (hx : x ∈ U) :
    ∃ Z : Finset (Point d), x ∈ Z ∧ (↑Z : Set (Point d)) ⊆ U ∧
    ∀ b c w v, (∀ z ∈ Z, affine b w z = affine c v z) → ∀ y, affine b w y = affine c v y := by
  classical
  obtain ⟨r,hr,hin⟩ := Metric.isOpen_iff.mp ho x hx
  let shift (j : Fin d) : Point d := x + Pi.single j (r/2)
  let Z := insert x (Finset.univ.image shift)
  have hxZ : x ∈ Z := Finset.mem_insert_self ..
  refine ⟨Z,hxZ,?_,?_⟩
  · intro y hy
    obtain rfl | hy := Finset.mem_insert.mp hy
    · exact hx
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
      apply hin
      simpa [shift,Metric.mem_ball,dist_eq_norm,Pi.norm_single,Real.norm_eq_abs,abs_of_pos hr] using half_lt_self hr
  · intro b c w v he y
    have hw : w = v := by
      ext j
      have eq := he (shift j) (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩))
      dsimp [shift] at eq
      rw [affine_shift,affine_shift,he x hxZ] at eq
      exact (mul_right_cancel₀ (half_pos hr).ne' (add_left_cancel eq))
    subst v
    have hb := he x hxZ
    simpa [affine] using congrArg (fun t => t + ∑ j, w j*y j) (add_right_cancel (show b + _ = c + _ from hb))
def Cmp (a b : ℝ) (s : Bool) : Prop := if s then a < b else b < a
theorem cmp_ne {a b : ℝ} {s : Bool} (h : Cmp a b s) : a ≠ b := by
  cases s <;> simp [Cmp] at h <;> grind
def Chamber {ι : Type*} {p d : ℕ} (F : ι → Form p d) (A : Finset ι) (s : ι → ι → Bool)
    (θ : Param p) : Set (Point d) := {x | ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
      Cmp ((F i).eval θ x) ((F j).eval θ x) (s i j)}
theorem input_cont {p d : ℕ} (f : Form p d) (θ : Param p) : Continuous (f.eval θ) :=
  f.continuous_eval.comp (f := fun x : Point d => (θ,x)) (continuous_const.prodMk continuous_id)
theorem parameter_cont {p d : ℕ} (f : Form p d) (x : Point d) :
    Continuous (fun θ => f.eval θ x) :=
  f.continuous_eval.comp (f := fun θ : Param p => (θ,x)) (continuous_id.prodMk continuous_const)
theorem chamber_open {ι : Type*} {p d : ℕ} (F : ι → Form p d) (A : Finset ι)
    (s : ι → ι → Bool) (θ : Param p) : IsOpen (Chamber F A s θ) := by
  classical
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have c (i : ι) : Continuous ((F i).eval θ) :=
    input_cont (F i) θ
  apply A.finite_toSet.eventually_all.mpr
  intro i hi
  apply A.finite_toSet.eventually_all.mpr
  intro j hj
  by_cases h : i = j
  · exact Eventually.of_forall fun _ hij => (hij h).elim
  have base := hx i hi j hj h
  have he : ∀ᶠ y in 𝓝 x, Cmp ((F i).eval θ y) ((F j).eval θ y) (s i j) := by
    cases b : s i j
    · exact (isOpen_lt (c j) (c i)).mem_nhds (by simpa [Cmp,b] using base)
    · exact (isOpen_lt (c i) (c j)).mem_nhds (by simpa [Cmp,b] using base)
  exact he.mono fun _ e _ => e
theorem eval_mix {p d : ℕ} (f : Form p d) (θ : Param p) (x y : Point d) {a b : ℝ} (hab : a+b=1) :
    f.eval θ (a • x + b • y) = a*f.eval θ x + b*f.eval θ y := by
  simp only [Form.eval,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib]
  simp only [Finset.mul_sum]
  rw [show (∑ i, (MvPolynomial.eval θ) (f.weight i) * (a * x i)) =
    ∑ i, a * ((MvPolynomial.eval θ) (f.weight i) * x i) by apply Finset.sum_congr rfl; intros; ring]
  rw [show (∑ i, (MvPolynomial.eval θ) (f.weight i) * (b * y i)) =
    ∑ i, b * ((MvPolynomial.eval θ) (f.weight i) * y i) by apply Finset.sum_congr rfl; intros; ring]
  nlinarith only [congrArg (fun t : ℝ => t * (MvPolynomial.eval θ) f.bias) hab]
theorem chamber_convex {ι : Type*} {p d : ℕ} (F : ι → Form p d) (A : Finset ι)
    (s : ι → ι → Bool) (θ : Param p) : Convex ℝ (Chamber F A s θ) := by
  intro x hx y hy a b ha hb hab i hi j hj hij
  rw [eval_mix _ _ _ _ hab,eval_mix _ _ _ _ hab]
  have combine {u v w z : ℝ} (hu : u < v) (hw : w < z) : a*u+b*w < a*v+b*z := by
    rcases ha.eq_or_lt with rfl | ha'
    · simp_all
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hu ha') (mul_le_mul_of_nonneg_left hw.le hb)
  have e := hx i hi j hj hij
  have g := hy i hi j hj hij
  cases hs : s i j <;> simp [Cmp,hs] at e g ⊢ <;> exact combine e g

/-- A continuous selection of finitely many functions uses the same branch
throughout a connected region where their values are distinct. -/
theorem one_branch {X ι : Type*} [TopologicalSpace X] (A : Finset ι) (f : X → ℝ)
    (g : ι → X → ℝ) (hf : Continuous f) (hg : ∀ i, Continuous (g i))
    (sel : ∀ x, ∃ i ∈ A, f x = g i x) {S : Set X} (conn : IsPreconnected S)
    (sep : ∀ x ∈ S, ∀ i ∈ A, ∀ j ∈ A, i ≠ j → g i x ≠ g j x)
    {z : X} (hz : z ∈ S) {k : ι} (hk : k ∈ A) (base : f z = g k z) :
    ∀ x ∈ S, f x = g k x := by
  classical
  let U : Set X := ⋂ j ∈ A.erase k, {x | f x ≠ g j x}
  let V : Set X := {x | f x ≠ g k x}
  have hop : IsOpen U := isOpen_biInter_finset fun j _ => isOpen_ne_fun hf (hg j)
  have hvop : IsOpen V := isOpen_ne_fun hf (hg k)
  have test (x) : x ∈ U ↔ ∀ j ∈ A, j ≠ k → f x ≠ g j x := by simp [U]; grind
  have hzU : z ∈ U := (test z).mpr fun j hj hjk => base ▸ sep z hz k hk j hj (Ne.symm hjk)
  intro x hx
  by_contra h
  obtain ⟨w,hw,hu,hv⟩ := conn U V hop hvop (by
    intro y hy
    by_cases he : f y = g k y
    · exact Or.inl ((test y).mpr fun j hj hjk => he ▸ sep y hy k hk j hj (Ne.symm hjk))
    · exact Or.inr he) ⟨z,hz,hzU⟩ ⟨x,hx,h⟩
  obtain ⟨j,hj,he⟩ := sel w
  by_cases hjk : j=k
  · exact hv (hjk ▸ he)
  · exact (test w).mp hu j hj hjk he
end LocalFiber
end
open Set Filter MeasureTheory ReluStability
open scoped Topology
noncomputable section
namespace LocalFiber
theorem distinct_coeff {p d : ℕ} {f g : Form p d} (h : f ≠ g) :
    ∃ q : Coeff p, q ≠ 0 ∧ (q = f.bias-g.bias ∨ ∃ j,q=f.weight j-g.weight j) := by
  classical
  by_cases hb : f.bias = g.bias
  · by_cases hw : f.weight = g.weight
    · exact False.elim (h (by cases f; cases g; congr))
    · obtain ⟨j,hj⟩ : ∃ j, f.weight j ≠ g.weight j := by
        by_contra! he
        exact hw (funext he)
      exact ⟨_,sub_ne_zero.mpr hj,Or.inr ⟨j,rfl⟩⟩
  · exact ⟨_,sub_ne_zero.mpr hb,Or.inl rfl⟩
def chosenCoeff {p d : ℕ} (f g : Form p d) : Coeff p := by
  classical
  exact if h : f ≠ g then (distinct_coeff h).choose else 0
theorem separated {p d : ℕ} {f g : Form p d} {θ : Param p} (hf : f ≠ g)
    (hq : MvPolynomial.eval θ (chosenCoeff f g) ≠ 0) : ∃ x, f.eval θ x ≠ g.eval θ x := by
  classical
  by_contra! h
  have hb : MvPolynomial.eval θ f.bias = MvPolynomial.eval θ g.bias := by simpa [Form.eval] using h 0
  have hw (j : Fin d) : MvPolynomial.eval θ (f.weight j) = MvPolynomial.eval θ (g.weight j) := by
    have he := h ((0 : Point d) + Pi.single j 1)
    change affine _ _ _ = affine _ _ _ at he
    rw [affine_shift,affine_shift] at he
    simpa [affine,hb] using he
  unfold chosenCoeff at hq
  rw [dif_pos hf] at hq
  obtain e | ⟨j,e⟩ := (distinct_coeff hf).choose_spec.2
  · exact hq (by simp [e,hb])
  · exact hq (by simp [e,hw])
theorem dense_pair {p d : ℕ} {f g : Form p d} {θ : Param p}
    (hne : ∃ y, f.eval θ y ≠ g.eval θ y) : Dense {x | f.eval θ x ≠ g.eval θ x} := by
  apply dense_iff_inter_open.mpr
  intro U hu ⟨x,hx⟩
  by_contra hempty
  obtain ⟨Z,_,hZ,rec⟩ := interpolation hu hx
  have hall : ∀ y, f.eval θ y = g.eval θ y := rec (MvPolynomial.eval θ f.bias) (MvPolynomial.eval θ g.bias)
      (fun j => MvPolynomial.eval θ (f.weight j)) (fun j => MvPolynomial.eval θ (g.weight j)) (fun z hz => by
    by_contra ne
    exact hempty ⟨z,hZ hz,ne⟩)
  exact hne.elim fun y hy => hy (hall y)
def Strict {ι : Type*} {p d : ℕ} (F : ι → Form p d) (θ : Param p) : Set (Point d) :=
  {x | ∀ i j, i ≠ j → (F i).eval θ x ≠ (F j).eval θ x}
theorem dense_strict {ι : Type*} [Fintype ι] {p d : ℕ} (F : ι → Form p d) (θ : Param p)
    (hd : ∀ i j, i ≠ j → ∃ x, (F i).eval θ x ≠ (F j).eval θ x) : Dense (Strict F θ) := by
  classical
  let u (ij : ι×ι) : Set (Point d) := {x | ij.1 ≠ ij.2 → (F ij.1).eval θ x ≠ (F ij.2).eval θ x}
  have eq : Strict F θ = ⋂ ij, u ij := by ext x; simp [Strict,u]
  have hu (i j : ι) (h : i ≠ j) : u (i,j) = {x | (F i).eval θ x ≠ (F j).eval θ x} := by
    ext x
    exact ⟨fun hh => hh h,fun hh _ => hh⟩
  rw [eq]
  apply dense_iInter_of_isOpen
  · rintro ⟨i,j⟩
    by_cases h : i=j
    · simp [u,h]
    · rw [hu i j h]
      exact isOpen_ne_fun (input_cont (F i) θ) (input_cont (F j) θ)
  · rintro ⟨i,j⟩
    by_cases h : i=j
    · simp [u,h]
    · rw [hu i j h]
      exact dense_pair (hd i j h)
def orderAt {ι : Type*} {p d : ℕ} (F : ι → Form p d) (θ : Param p) (x : Point d) (i j : ι) :
    Bool := decide ((F i).eval θ x < (F j).eval θ x)
theorem mem_order {ι : Type*} [Fintype ι] {p d : ℕ} (F : ι → Form p d) {θ : Param p}
    {x : Point d} (hx : x ∈ Strict F θ) : x ∈ Chamber F Finset.univ (orderAt F θ x) θ := by
  intro i _ j _ hij
  have h := hx i j hij
  by_cases e : (F i).eval θ x < (F j).eval θ x
  · simp [Cmp,orderAt,e]
  · simp [Cmp,orderAt,e,lt_of_le_of_ne (le_of_not_gt e) h.symm]
theorem transport_chamber {ι : Type*} [Fintype ι] {p d : ℕ} (F : ι → Form p d)
    {θ η : Param p} {x y : Point d} (h : ∀ i j, SignType.sign (((F i).sub (F j)).eval θ x) =
     SignType.sign (((F i).sub (F j)).eval η y)) (s : ι → ι → Bool) :
    x ∈ Chamber F Finset.univ s θ ↔ y ∈ Chamber F Finset.univ s η := by
  have same (i j) : ((F i).eval θ x < (F j).eval θ x) ↔ ((F i).eval η y < (F j).eval η y) := by
    have he := h i j
    rw [Form.eval_sub,Form.eval_sub] at he
    exact (sign_sub_iff ..).mp he |>.1
  constructor <;> intro hx i hi j hj hij <;> have e := hx i hi j hj hij <;>
    cases he : s i j <;> simp only [Cmp,he,Bool.false_eq_true,↓reduceIte] at e ⊢
  · exact (same j i).mp e
  · exact (same i j).mp e
  · exact (same j i).mpr e
  · exact (same i j).mpr e

/-- Sign patterns of the entire candidate list persist locally, and distinct
symbolic affine forms remain different as functions of the input. -/
theorem stable_orders {ι : Type*} [Fintype ι] {p d : ℕ} (F : ι → Form p d) (hi : Function.Injective F) :
    ∃ L : List (Coeff p), ∀ θ ∈ Good L, ∀ᶠ η in 𝓝 θ, Dense (Strict F η) ∧
      ∀ s : ι → ι → Bool, (Chamber F Finset.univ s η).Nonempty → (Chamber F Finset.univ s θ).Nonempty := by
  classical
  let pairs := (Finset.univ : Finset (ι×ι)).toList
  let tests := pairs.map (fun ij => (F ij.1).sub (F ij.2))
  let cs := pairs.map fun ij => chosenCoeff (F ij.1) (F ij.2)
  let L := discriminants d tests ++ cs
  refine ⟨L,?_⟩
  intro θ hθ
  have disc : θ ∈ Good (discriminants d tests) := fun q hq => hθ q (List.mem_append_left _ hq)
  obtain ⟨V,hV,hθV,H,hal,_⟩ := (arrangement_stable tests).2.2.2 θ disc
  filter_upwards [hV.mem_nhds hθV,(good_locus L).1.mem_nhds hθ] with η hη hgood
  constructor
  · apply dense_strict F
    intro i j hij
    have ne := hi.ne hij
    apply separated ne
    apply hgood
    · apply List.mem_append_right
      exact List.mem_map.mpr ⟨(i,j),by simp [pairs],rfl⟩
    · simp [chosenCoeff,dif_pos ne,(distinct_coeff ne).choose_spec.1]
  · rintro s ⟨y,hy⟩
    let u : V := ⟨η,hη⟩
    obtain ⟨x,hx⟩ := (H.map u).surjective y
    refine ⟨x,(transport_chamber F (fun i j => ?_) s).mpr hy⟩
    simpa only [←hx] using hal u ((F i).sub (F j)) (List.mem_map.mpr ⟨(i,j),by simp [pairs],rfl⟩) x
end LocalFiber
end
open Set Filter MeasureTheory ReluStability
open scoped Topology
noncomputable section
namespace LocalFiber
theorem param_chamber {ι : Type*} [Fintype ι] {p d : ℕ} (F : ι → Form p d)
    (s : ι → ι → Bool) {θ : Param p} {x : Point d} (h : x ∈ Chamber F Finset.univ s θ) :
    ∀ᶠ η in 𝓝 θ, x ∈ Chamber F Finset.univ s η := by
  classical
  have hc (i : ι) : Continuous fun η => (F i).eval η x :=
    parameter_cont (F i) x
  apply eventually_all.mpr; intro i
  apply Eventually.mono ?_ (fun _ h _ => h)
  apply eventually_all.mpr; intro j
  by_cases e : i=j
  · exact Eventually.of_forall fun _ _ hij => False.elim (hij e)
  · have g := h i (Finset.mem_univ i) j (Finset.mem_univ j) e
    have ee : ∀ᶠ η in 𝓝 θ, Cmp ((F i).eval η x) ((F j).eval η x) (s i j) := by
      cases hs : s i j
      · exact (isOpen_lt (hc j) (hc i)).mem_nhds (by simpa [Cmp,hs] using g)
      · exact (isOpen_lt (hc i) (hc j)).mem_nhds (by simpa [Cmp,hs] using g)
    exact ee.mono fun _ h _ _ => h
theorem fixed_index {ι : Type*} [Fintype ι] {p d : ℕ} (F : ι → Form p d)
    {f : Param p → Point d → ℝ} (hf : Continuous (Function.uncurry f))
    (sel : ∀ η x, ∃ i, f η x = (F i).eval η x) {θ : Param p} {x : Point d} {k : ι}
    (h : f θ x = (F k).eval θ x) (sep : ∀ j, j ≠ k → (F k).eval θ x ≠ (F j).eval θ x) :
    ∀ᶠ η in 𝓝 θ, f η x = (F k).eval η x := by
  have ex : ∀ᶠ η in 𝓝 θ, ∀ j, j ≠ k → f η x ≠ (F j).eval η x := by
    apply eventually_all.mpr
    intro j
    by_cases e : j=k
    · exact Eventually.of_forall fun _ h => (h e).elim
    · have op : IsOpen {η | f η x ≠ (F j).eval η x} :=
        isOpen_ne_fun (hf.comp (f := fun η : Param p => (η,x)) (continuous_id.prodMk continuous_const))
          (parameter_cont (F j) x)
      have ev : ∀ᶠ η in 𝓝 θ, f η x ≠ (F j).eval η x :=
        op.mem_nhds (show f θ x ≠ (F j).eval θ x by rw [h]; exact sep j e)
      exact ev.mono fun _ hh _ => hh
  filter_upwards [ex] with η he
  obtain ⟨i,hi⟩ := sel η x
  by_cases e : i=k
  · simpa [e] using hi
  · exact (he i e hi).elim

/-- A continuous selection of finitely many polynomial-parameter affine pieces
is locally identified, at generic parameters, from finitely many fixed inputs. -/
theorem finite_selection {ι : Type*} [Fintype ι] {p d : ℕ} (F : ι → Form p d)
    (hi : Function.Injective F) (f : Param p → Point d → ℝ) (hf : Continuous (Function.uncurry f))
    (sel : ∀ η x, ∃ i, f η x = (F i).eval η x) :
    ∃ L : List (Coeff p), ∀ θ ∈ Good L,
      ∃ V : Set (Param p), IsOpen V ∧ θ ∈ V ∧ ∃ Z : Finset (Point d),
        ∀ u ∈ V, ∀ v ∈ V, (∀ z ∈ Z, f u z = f v z) ↔ f u = f v := by
  classical
  obtain ⟨L,hL⟩ := stable_orders F hi
  refine ⟨L,?_⟩
  intro θ hθ
  let D := {s : ι → ι → Bool // (Chamber F Finset.univ s θ).Nonempty}
  haveI : Fintype D := Fintype.ofFinite D
  choose z hz using (fun t : D => t.property)
  choose Z hzZ hZ rec using (fun t : D => interpolation (chamber_open F _ t.val θ) (hz t))
  choose k hk using (fun t : D => sel θ (z t))
  let A := Finset.univ.image k
  let B := Finset.univ.biUnion Z
  have hkA (t : D) : k t ∈ A := Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩
  have near : ∀ᶠ η in 𝓝 θ, ∀ t : D,
      (∀ x ∈ Z t, x ∈ Chamber F Finset.univ t.val η) ∧
      f η (z t) = (F (k t)).eval η (z t) := by
    apply eventually_all.mpr
    intro t
    apply Eventually.and
    · exact (Z t).finite_toSet.eventually_all.mpr fun x hx => param_chamber F t.val (hZ t hx)
    · exact fixed_index F hf sel (hk t) fun j hjk =>
        cmp_ne (hz t (k t) (Finset.mem_univ _) j (Finset.mem_univ _) hjk.symm)
  obtain ⟨V,hV,hop,hm⟩ := mem_nhds_iff.mp ((hL θ hθ).and near)
  let member (η) (hη : η ∈ V) {s} (hs : (Chamber F Finset.univ s η).Nonempty) : D :=
    ⟨s,(hV hη).1.2 s hs⟩
  have cF (i : ι) (η : Param p) : Continuous ((F i).eval η) :=
    input_cont (F i) η
  have cf (η : Param p) : Continuous (f η) := hf.comp (f := fun x : Point d => (η,x)) (continuous_const.prodMk continuous_id)
  have atCell (η) (hη : η ∈ V) (t : D) :
      ∀ x ∈ Chamber F Finset.univ t.val η, f η x = (F (k t)).eval η x := by
    apply one_branch Finset.univ _ _ (cf η) (fun i => cF i η)
      (fun x => (sel η x).elim fun i hi => ⟨i,Finset.mem_univ _,hi⟩)
      (chamber_convex F _ _ _).isPreconnected
      (fun x hx i hi j hj hij => cmp_ne (hx i hi j hj hij))
      ((hV hη).2 t |>.1 _ (hzZ t)) (Finset.mem_univ _) ((hV hη).2 t |>.2)
  have allSel (η) (hη : η ∈ V) : ∀ x, ∃ i ∈ A, f η x = (F i).eval η x := by
    let W := ⋃ i ∈ A, {x | f η x = (F i).eval η x}
    have hw : IsClosed W := isClosed_biUnion_finset fun i _ => isClosed_eq (cf η) (cF i η)
    have hs : Strict F η ⊆ W := by
      intro x hx
      have hcell := mem_order F hx
      let t := member η hη ⟨x,hcell⟩
      exact Set.mem_iUnion.mpr ⟨k t,Set.mem_iUnion.mpr ⟨hkA t,atCell η hη t x hcell⟩⟩
    intro x
    have he := closure_minimal hs hw ((hV hη).1.1 x)
    simpa [W] using he
  refine ⟨V,hop,hm,B,?_⟩
  intro u hu v hv
  refine ⟨fun htest => ?_,fun e z _ => congrFun e z⟩
  have agree (t : D) : ∀ y, (F (k t)).eval u y = (F (k t)).eval v y := by
    apply rec t (MvPolynomial.eval u (F (k t)).bias) (MvPolynomial.eval v (F (k t)).bias)
      (fun j => MvPolynomial.eval u ((F (k t)).weight j)) (fun j => MvPolynomial.eval v ((F (k t)).weight j))
    intro x hx
    exact (atCell u hu t x ((hV hu).2 t |>.1 x hx)).symm.trans <|
      (htest x (Finset.mem_biUnion.mpr ⟨t,Finset.mem_univ _,hx⟩)).trans <|
        atCell v hv t x ((hV hv).2 t |>.1 x hx)
  have agreeA (i) (hi : i ∈ A) (y) : (F i).eval u y = (F i).eval v y := by
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hi
    exact agree t y
  have sub (s) (x) (hx : x ∈ Chamber F Finset.univ s u) : x ∈ Chamber F A s v := by
    intro i hi j hj hij
    rw [←agreeA i hi,←agreeA j hj]
    exact hx i (Finset.mem_univ _) j (Finset.mem_univ _) hij
  have hstrict : Strict F u ⊆ {x | f u x = f v x} := by
    intro x hx
    have hcell := mem_order F hx
    let t := member u hu ⟨x,hcell⟩
    have hvx : f v x = (F (k t)).eval v x := by
      apply one_branch A _ _ (cf v) (fun i => cF i v) (allSel v hv)
        (chamber_convex F A t.val v).isPreconnected (fun y hy i hi j hj hij => cmp_ne (hy i hi j hj hij))
        (sub t.val (z t) (((hV hu).2 t).1 _ (hzZ t))) (hkA t) (((hV hv).2 t).2)
        x (sub t.val x hcell)
    exact (atCell u hu t x hcell).trans ((agree t x).trans hvx.symm)
  exact funext fun x => closure_minimal hstrict (isClosed_eq (cf u) (cf v)) ((hV hu).1.1 x)

end LocalFiber
end

open ReluStability MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace LocalFiber

/-- Scalar feedforward expressions. An affine gate is formed by adding
scaled predecessors and a bias; the optional activation is the positive part.
Polynomial coefficients include constants and independent trainable weights. -/
inductive Net (p d : ℕ) where
  | leaf (a : Form p d)
  | add (f g : Net p d)
  | scale (a : Coeff p) (f : Net p d)
  | relu (f : Net p d)

def Net.eval {p d : ℕ} : Net p d → Param p → Point d → ℝ
  | .leaf a, θ, x => a.eval θ x
  | .add f g, θ, x => f.eval θ x + g.eval θ x
  | .scale a f, θ, x => MvPolynomial.eval θ a * f.eval θ x
  | .relu f, θ, x => max (f.eval θ x) 0

theorem Net.continuous_eval {p d : ℕ} (f : Net p d) : Continuous (Function.uncurry f.eval) := by
  induction f with
  | leaf a => exact a.continuous_eval
  | add f g ih jh => exact ih.add jh
  | scale a f ih => exact (a.continuous_eval.comp continuous_fst).mul ih
  | relu f ih => exact ih.max continuous_const

def addForm {p d : ℕ} (f g : Form p d) : Form p d := ⟨f.bias+g.bias,fun j => f.weight j+g.weight j⟩

def zeroForm (p d : ℕ) : Form p d := ⟨0,fun _ => 0⟩

theorem eval_addForm {p d : ℕ} (f g : Form p d) (θ : Param p) (x : Point d) :
    (addForm f g).eval θ x = f.eval θ x + g.eval θ x := by
  simp only [Form.eval,addForm,map_add,add_mul,Finset.sum_add_distrib]
  ring

/-- The finitely many affine output formulas obtained by resolving all gates. -/
def Net.pieces {p d : ℕ} : Net p d → Finset (Form p d) := by
  classical
  exact fun f => match f with
    | .leaf a => {a}
    | .add u v => (u.pieces ×ˢ v.pieces).image fun a => addForm a.1 a.2
    | .scale a u => u.pieces.image (Form.scale a)
    | .relu u => insert (zeroForm p d) u.pieces

theorem Net.selects {p d : ℕ} (f : Net p d) (θ : Param p) (x : Point d) :
    ∃ i ∈ f.pieces, f.eval θ x = i.eval θ x := by
  classical
  induction f with
  | leaf a => exact ⟨a,by simp [pieces],rfl⟩
  | add u v iu iv =>
    obtain ⟨a,ha,ea⟩ := iu
    obtain ⟨b,hb,eb⟩ := iv
    exact ⟨addForm a b,Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩,
      by simp only [eval,eval_addForm,ea,eb]⟩
  | scale a u ih =>
    obtain ⟨i,hi,ei⟩ := ih
    exact ⟨i.scale a,Finset.mem_image.mpr ⟨i,hi,rfl⟩,by simp only [eval,Form.eval_scale,ei]⟩
  | relu u ih =>
    obtain ⟨i,hi,ei⟩ := ih
    rcases le_total 0 (u.eval θ x) with h | h
    · exact ⟨i,Finset.mem_insert_of_mem hi,by simpa only [eval,max_eq_left h] using ei⟩
    · exact ⟨zeroForm p d,Finset.mem_insert_self ..,by simp [eval,max_eq_right h,zeroForm,Form.eval]⟩

theorem scalar_local {p d : ℕ} (f : Net p d) :
    ∃ L : List (Coeff p), ∀ θ ∈ Good L, ∃ V : Set (Param p),
      IsOpen V ∧ θ ∈ V ∧ ∃ Z : Finset (Point d), ∀ u ∈ V, ∀ v ∈ V,
        (∀ z ∈ Z, f.eval u z = f.eval v z) ↔ f.eval u = f.eval v := by
  classical
  apply finite_selection (fun i : (↑f.pieces : Set (Form p d)) => i.val)
    Subtype.val_injective f.eval f.continuous_eval
  intro η x
  obtain ⟨i,hi,he⟩ := f.selects η x
  exact ⟨⟨i,hi⟩,he⟩

def realize {p d q : ℕ} (net : Fin q → Net p d) (θ : Param p) (x : Point d) : Fin q → ℝ :=
  fun j => (net j).eval θ x

/-- Near every parameter of an open, dense, full-measure polynomial
complement, one finite batch decides equality on the entire input space.
The two compared parameters can be any two points of the neighborhood. -/
theorem generic_local_batch {p d q : ℕ} (net : Fin q → Net p d) :
    ∃ L : List (Coeff p), IsOpen (Good L) ∧ Dense (Good L) ∧
      (∀ᵐ θ : Param p ∂volume, θ ∈ Good L) ∧
      ∀ θ ∈ Good L, ∃ V : Set (Param p), IsOpen V ∧ θ ∈ V ∧
        ∃ Z : Finset (Point d), ∀ u ∈ V, ∀ v ∈ V,
        (∀ z ∈ Z, realize net u z = realize net v z) ↔ realize net u = realize net v := by
  classical
  choose L hL using (fun j => scalar_local (net j))
  let all := (Finset.univ : Finset (Fin q)).toList.flatMap L
  refine ⟨all,(good_locus all).1,(good_locus all).2.1,(good_locus all).2.2,?_⟩
  intro θ hθ
  have hθj (j : Fin q) : θ ∈ Good (L j) :=
    fun a ha => hθ a (List.mem_flatMap.mpr ⟨j,by simp,ha⟩)
  choose V hop hm Z hZ using fun j => hL j θ (hθj j)
  refine ⟨⋂ j, V j,isOpen_iInter_of_finite hop,Set.mem_iInter.mpr hm,Finset.univ.biUnion Z,?_⟩
  intro u hu v hv
  refine ⟨fun he => ?_, fun e z _ => congrFun e z⟩
  funext x j
  apply congrFun ((hZ j u (Set.mem_iInter.mp hu j) v (Set.mem_iInter.mp hv j)).mp ?_) x
  intro z hz
  exact congrFun (he z (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hz⟩)) j

end LocalFiber
end
