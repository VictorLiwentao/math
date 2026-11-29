module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace TwinReLU
noncomputable section
open Filter Topology Finset

abbrev V (d : ℕ) := Fin d → ℝ
/-- An augmented affine row, with constant coefficient at none. -/
abbrev Row (d : ℕ) := Option (Fin d) → ℝ
def affine {d} (a : Row d) (x : V d) := a none + ∑j, a (some j)*x j

def step {d} (x : V d) (j : Fin d) (t : ℝ) : V d := fun k => x k + if k=j then t else 0

theorem affine_step {d} (a : Row d) (x : V d) (j : Fin d) (t : ℝ) :
    affine a (step x j t) = affine a x + a (some j)*t := by
  classical
  simp [affine,step,mul_add,Finset.sum_add_distrib,mul_ite,add_assoc]

theorem cont_affine {d} (a : Row d) : Continuous (affine a) := by unfold affine; fun_prop
theorem cont_step {d} (x : V d) (j : Fin d) : Continuous (step x j) := by
  apply continuous_pi; intro k
  by_cases hk : k=j <;> simp [step,hk] <;> fun_prop

theorem small_positive {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝 0, P t) :
    ∃t, 0<t ∧ P t := by
  have e : ∀ᶠ t in 𝓝[>] (0:ℝ), P t ∧ 0<t := (h.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨t,ht,hp⟩ := e.exists
  exact ⟨t,hp,ht⟩

def region {ι : Type*} {d} (a : ι → Row d) (s : ι → Bool) :=
  {x : V d | ∀i, if s i then 0 < affine (a i) x else affine (a i) x < 0}

theorem open_region {ι : Type*} [Finite ι] {d} (a : ι → Row d) (s : ι → Bool) :
    IsOpen (region a s) := by
  change IsOpen {x | ∀i, _}
  rw [show {x : V d | ∀i, if s i then 0 < affine (a i) x else affine (a i) x < 0} =
    ⋂ i, {x | if s i then 0 < affine (a i) x else affine (a i) x < 0} by ext; simp]
  apply isOpen_iInter_of_finite; intro i
  cases h : s i <;> simp only [h,ite_true,ite_false,Bool.false_eq_true] <;>
    first | exact isOpen_lt (cont_affine _) continuous_const | exact isOpen_lt continuous_const (cont_affine _)

theorem finite_anchors {d} (O : Set (V d)) (op : IsOpen O) (nonempty : O.Nonempty) :
    ∃F : Finset (V d), (∀ x ∈ F, x∈O) ∧
      ∀a b : Row d, (∀x∈F, affine a x = affine b x) → a=b := by
  classical
  obtain ⟨x,hx⟩ := nonempty
  have moves (j : Fin d) : ∃t, 0<t ∧ step x j t ∈ O := by
    apply small_positive
    apply (cont_step x j).continuousAt.eventually
    apply op.mem_nhds
    change step x j 0 ∈ O
    rwa [show step x j 0=x by ext k; simp [step]]
  choose t ht mem using moves
  let F : Finset (V d) := insert x (univ.image fun j => step x j (t j))
  refine ⟨F,?_,?_⟩
  · intro y hy; simp only [F,mem_insert,mem_image,mem_univ,true_and] at hy
    rcases hy with rfl | ⟨j,rfl⟩
    · exact hx
    · exact mem j
  · intro a b e
    have ex := e x (mem_insert_self ..)
    have w (j : Fin d) : a (some j) = b (some j) := by
      have ey := e (step x j (t j)) (mem_insert_of_mem (mem_image_of_mem _ (mem_univ j)))
      rw [affine_step,affine_step,ex] at ey
      exact (mul_left_inj' (ht j).ne').mp (add_left_cancel ey)
    ext j
    cases j with
    | some j => exact w j
    | none => simpa [affine,w] using ex

def mix {d} (x y : V d) (t : ℝ) : V d := fun j => (1-t)*x j+t*y j

theorem affine_mix {d} (a : Row d) (x y : V d) (t : ℝ) :
    affine a (mix x y t) = (1-t)*affine a x + t*affine a y := by
  unfold affine mix
  have split (j : Fin d) : a (some j)*((1-t)*x j+t*y j)=
      (1-t)*(a (some j)*x j)+t*(a (some j)*y j) := by ring
  simp only [split,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

/-- A hyperplane with nonzero normal is nonempty. -/
theorem hyperplane_point {d} {a : Row d} {j : Fin d} (hj : a (some j)≠0) :
    ∃x, affine a x=0 := by
  refine ⟨step 0 j (-(affine a 0)/a (some j)),?_⟩
  rw [affine_step]; field_simp; ring

/-- A finite family of other hyperplanes can be avoided in a chosen hyperplane
whenever each can be avoided separately there. -/
theorem avoid {ι : Type*} [Fintype ι] {d} (a : ι → Row d) (j : ι)
    (base : ∃x, affine (a j) x=0)
    (distinct : ∀i, i≠j → ∃x, affine (a j) x=0 ∧ affine (a i) x≠0) :
    ∃x, affine (a j) x=0 ∧ ∀i, i≠j → affine (a i) x≠0 := by
  classical
  have aux (s : Finset ι) : (∀i∈s,i≠j) →
      ∃x, affine (a j) x=0 ∧ ∀i∈s, affine (a i) x≠0 := by
    induction s using Finset.induction_on with
    | empty => simpa using base
    | @insert i s hi ih =>
      intro h
      obtain ⟨x,hx,hprev⟩ := ih (fun k hk => h k (mem_insert_of_mem hk))
      obtain ⟨y,hy,hnew⟩ := distinct i (h i (mem_insert_self ..))
      by_cases hx' : affine (a i) x=0
      · have ev : ∀ᶠ t in 𝓝 (0:ℝ), ∀k∈s, affine (a k) (mix x y t) ≠ 0 := by
          apply (s.eventually_all).mpr; intro k hk
          have c : Continuous (fun t => affine (a k) (mix x y t)) := (cont_affine _).comp (by unfold mix; fun_prop)
          apply c.continuousAt.eventually_ne
          change affine (a k) (mix x y 0) ≠ 0
          rw [show mix x y 0=x by ext l; simp [mix]]
          exact hprev k hk
        obtain ⟨t,ht,hts⟩ := small_positive ev
        refine ⟨mix x y t,by simp [affine_mix,hx,hy],?_⟩
        intro k hk
        rcases mem_insert.mp hk with rfl | mem
        · simpa [affine_mix,hx',ht.ne'] using mul_ne_zero ht.ne' hnew
        · exact hts k mem
      · exact ⟨x,hx,fun k hk => (mem_insert.mp hk).elim (fun e => e ▸ hx') (hprev k)⟩
  simpa using aux (univ.erase j) (by simp)

/-- Both orientations of one hyperplane have open chambers with the same signs
on all the remaining hyperplanes. -/
theorem adjacent {ι : Type*} [Fintype ι] [DecidableEq ι] {d} (a : ι → Row d) (j : ι)
    (hn : ∃k : Fin d, a j (some k)≠0)
    (distinct : ∀i, i≠j → ∃x, affine (a j) x=0 ∧ affine (a i) x≠0) :
    ∃s : ι → Bool, (region a (Function.update s j true)).Nonempty ∧
      (region a (Function.update s j false)).Nonempty := by
  classical
  obtain ⟨k,hk⟩ := hn
  obtain ⟨x,hx,clean⟩ := avoid a j (hyperplane_point hk) distinct
  let s (i : ι) := decide (0<affine (a i) x)
  have ev : ∀ᶠ t in 𝓝 (0:ℝ), ∀i, i≠j → (if s i then 0 < affine (a i) (step x k t)
      else affine (a i) (step x k t)<0) := by
    apply eventually_all.mpr; intro i
    by_cases h : i=j
    · simp [h]
    · have c := (cont_affine (a i)).comp (cont_step x k)
      have z : step x k 0=x := by ext; simp [step]
      by_cases e : 0<affine (a i) x
      · have stay : ∀ᶠ t in 𝓝 0, 0 < affine (a i) (step x k t) :=
          c.continuousAt.eventually (lt_mem_nhds (by simpa [z] using e))
        simpa [s,e,h] using stay
      · have hh : affine (a i) x < 0 := lt_of_le_of_ne (le_of_not_gt e) (clean i h)
        have stay : ∀ᶠ t in 𝓝 0, affine (a i) (step x k t)<0 :=
          c.continuousAt.eventually (gt_mem_nhds (by simpa [z] using hh))
        simpa [s,e,h] using stay
  have swap : ∀ᶠ t : ℝ in 𝓝 0, ∀i, i≠j → (if s i then 0 < affine (a i) (step x k (-t))
      else affine (a i) (step x k (-t))<0) := by
    have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg.continuousAt (x:=(0:ℝ))).tendsto
    exact hn.eventually ev
  obtain ⟨t,ht,hp,hm⟩ := small_positive (ev.and swap)
  have gp (w : ℝ) (ow : ∀i, i≠j → (if s i then 0<affine (a i) (step x k w) else affine (a i) (step x k w)<0)) :
      ∀ b : Bool, (if b then 0<a j (some k)*w else a j (some k)*w<0) →
      step x k w ∈ region a (Function.update s j b) := by
    intro b e i; by_cases hi : i=j
    · subst i; simpa [Function.update_self,affine_step,hx] using e
    · simpa [Function.update_of_ne hi] using ow i hi
  refine ⟨s,?_⟩
  rcases hk.lt_or_gt with hneg|hpos
  · exact ⟨⟨_,gp (-t) hm true (mul_pos_of_neg_of_neg hneg (neg_lt_zero.mpr ht))⟩,
      ⟨_,gp t hp false (mul_neg_of_neg_of_pos hneg ht)⟩⟩
  · exact ⟨⟨_,gp t hp true (mul_pos hpos ht)⟩,
      ⟨_,gp (-t) hm false (mul_neg_of_pos_of_neg hpos (neg_lt_zero.mpr ht))⟩⟩


end
end TwinReLU
