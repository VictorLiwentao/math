module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

@[expose] public section

section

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

end

section

namespace TwinReLU
noncomputable section
open Filter Topology Finset

def outer {b d} (v : V b) (a : Row d) (o : Fin b) (k : Option (Fin d)) := v o*a k

/-- A nonzero 2 by 2 minor certifies independence of two column vectors. -/
def Independent {b} (u v : V b) := ∃i j, u i*v j-u j*v i≠0

theorem linear_comb {b} {u v : V b} (h : Independent u v) {x y : ℝ}
    (eq : ∀i, u i*x+v i*y=0) : x=0 ∧ y=0 := by
  obtain ⟨i,j,hij⟩ := h
  have h₁ : (u i*v j-u j*v i)*x=0 := by linear_combination (v j)*eq i-(v i)*eq j
  have h₂ : (u i*v j-u j*v i)*y=0 := by linear_combination (u i)*eq j-(u j)*eq i
  exact ⟨(mul_eq_zero.mp h₁).resolve_left hij,(mul_eq_zero.mp h₂).resolve_left hij⟩

theorem dependent_multiple {b} {u v : V b} (h : ¬Independent u v)
    (hu : ∃i, u i≠0) : ∃c : ℝ, ∀i, v i=c*u i := by
  obtain ⟨j,hj⟩ := hu
  refine ⟨v j/u j,?_⟩
  intro i
  have eq : u j * v i - u i*v j = 0 := by by_contra hn; exact h ⟨j,i,hn⟩
  field_simp; linarith

def sameUnit {b d} (u v : V b) (a c : Row d) :=
  ∃s : ℝ, 0<s ∧ (∀k, c k=s*a k) ∧ ∀i, u i=s*v i

theorem outer_identifies {b d} {u v : V b} {a c : Row d}
    (match' : ∀i k, outer v c i k=outer u a i k)
    {j : Fin d} (norm : 0 < c (some j)*a (some j)) (hu : ∃i, u i≠0) :
    sameUnit u v a c := by
  have ha : a (some j)≠0 := by intro e; simp [e] at norm
  have hc : c (some j)≠0 := by intro e; simp [e] at norm
  let s := c (some j)/a (some j)
  have sp : 0<s := (div_pos_iff.mpr (mul_pos_iff.mp norm))
  have co (i : Fin b) : u i=s*v i := by
    have e := match' i (some j)
    unfold outer at e
    dsimp [s]; field_simp; linarith
  obtain ⟨i,hi⟩ := hu
  have vi : v i≠0 := by intro eq; exact hi (by simp [co i,eq])
  refine ⟨s,sp,?_,co⟩
  intro k
  have e := match' i k
  unfold outer at e
  rw [co i] at e
  apply (mul_right_inj' vi).mp; linear_combination e

/-- The common rank-one jump across one opposite pair forces both perturbed
augmented input rows into the line of the original input row. -/
theorem align_pair {b d} {u v u₀ v₀ : V b} {a c f : Row d}
    (ind : Independent u v)
    (jump : ∀i k, outer u a i k-outer v c i k = (u₀ i+v₀ i)*f k)
    {j : Fin d} (hf : f (some j)≠0) :
    ∃s t : ℝ, (∀k, a k=s*f k) ∧ (∀k,c k=t*f k) := by
  refine ⟨a (some j)/f (some j),c (some j)/f (some j),?_⟩
  have e (k : Option (Fin d)) :
      a k*f (some j)-a (some j)*f k=0 ∧ -(c k*f (some j)-c (some j)*f k)=0 := by
    apply linear_comb ind; intro i
    have hk := jump i k; have hj := jump i (some j)
    unfold outer at hk hj
    linear_combination f (some j)*hk-f k*hj
  constructor <;> intro k <;> field_simp
  · linarith [(e k).1]
  · linarith [(e k).2]

/-- Pair normals are independent precisely when a scalar combination of their
coordinates vanishes only with every coefficient zero. -/
def IndependentNormals {n d} (a : Fin n → Row d) :=
  ∀c : V n, (∀k : Fin d, (∑j, c j*a j (some k))=0) → ∀j,c j=0

structure Params (n m d b : ℕ) where
  posA : Fin n → Row d
  negA : Fin n → Row d
  singA : Fin m → Row d
  posV : Fin n → V b
  negV : Fin n → V b
  singV : Fin m → V b
  bias : V b

abbrev group (n m : ℕ) := Fin n ⊕ Fin m

def posRow {n m d b} (p : Params n m d b) : group n m → Row d := Sum.elim p.posA p.singA

def sideVal {n m d b} (p : Params n m d b) (g : group n m) (on : Bool) (o : Fin b) (k : Option (Fin d)) :=
  match g with
  | .inl j => if on then outer (p.posV j) (p.posA j) o k else outer (p.negV j) (p.negA j) o k
  | .inr l => if on then outer (p.singV l) (p.singA l) o k else 0

def matrix {n m d b} (p : Params n m d b) (s : group n m → Bool) (o : Fin b) (k : Option (Fin d)) :=
  (if k.isNone then p.bias o else 0) + ∑ g, sideVal p g (s g) o k

def equivalent {n m d b} (p q : Params n m d b) :=
  p.bias=q.bias ∧ (∀j,sameUnit (p.posV j) (q.posV j) (p.posA j) (q.posA j)) ∧
  (∀j,sameUnit (p.negV j) (q.negV j) (p.negA j) (q.negA j)) ∧
  (∀j,sameUnit (p.singV j) (q.singV j) (p.singA j) (q.singA j))

theorem jump_matrix {n m d b} (p : Params n m d b) (s : group n m → Bool) (j : group n m)
    (o : Fin b) (k : Option (Fin d)) :
    matrix p (Function.update s j true) o k-matrix p (Function.update s j false) o k =
    sideVal p j true o k-sideVal p j false o k := by
  classical
  simp only [matrix,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ h; simp [Function.update_of_ne h]
  · simp

end
end TwinReLU

end

section

namespace TwinReLU
noncomputable section
open Filter Topology Finset

structure Regular {n m d b : ℕ} (p : Params n m d b) : Prop where
  opposite : ∀j, p.negA j= -p.posA j
  normal : ∀g, ∃k, (posRow p g) (some k)≠0
  distinct : ∀i j, i≠j → ∃x, affine (posRow p j) x=0 ∧ affine (posRow p i) x≠0
  positiveOut : ∀j, ∃i, p.posV j i≠0
  negativeOut : ∀j, ∃i, p.negV j i≠0
  singleOut : ∀j, ∃i, p.singV j i≠0

def stableOrientation {d} (a c : Row d) := ∃k : Fin d, 0<c (some k)*a (some k)

theorem one_region {n m d b} {p : Params n m d b} (hp : Regular p) :
    ∃s, (region (posRow p) s).Nonempty := by
  classical
  cases isEmpty_or_nonempty (group n m) with
  | inl h => letI := h; exact ⟨fun _ => false,0,fun i => isEmptyElim i⟩
  | inr h =>
    let j := Classical.choice h
    obtain ⟨s,hs,_⟩ := adjacent (posRow p) j (hp.normal j) (fun i hij => hp.distinct i j hij)
    exact ⟨_,hs⟩

/-- Agreement of the affine maps on all original open chambers recovers the
nearby factors when the two independence tests hold. -/
theorem recover {n m d b} (p q : Params n m d b) (hp : Regular p)
    (hn : IndependentNormals p.posA) (hq : ∀j, Independent (q.posV j) (q.negV j))
    (op : ∀j, stableOrientation (p.posA j) (q.posA j))
    (om : ∀j, stableOrientation (p.negA j) (q.negA j))
    (os : ∀j, stableOrientation (p.singA j) (q.singA j))
    (eq : ∀s, (region (posRow p) s).Nonempty → matrix q s=matrix p s) : equivalent p q := by
  classical
  have jumps (j : group n m) (o : Fin b) (k : Option (Fin d)) :
      sideVal q j true o k-sideVal q j false o k=sideVal p j true o k-sideVal p j false o k := by
    obtain ⟨s,hi,lo⟩ := adjacent (posRow p) j (hp.normal j) (fun i hij => hp.distinct i j hij)
    rw [← jump_matrix q s,← jump_matrix p s,eq _ hi,eq _ lo]
  have sing (j : Fin m) (o : Fin b) (k : Option (Fin d)) :
      outer (q.singV j) (q.singA j) o k=outer (p.singV j) (p.singA j) o k := by
    simpa [sideVal] using jumps (.inr j) o k
  have e (j : Fin n) (o : Fin b) (k : Option (Fin d)) :
      outer (q.posV j) (q.posA j) o k-outer (q.negV j) (q.negA j) o k =
        (p.posV j o+p.negV j o)*p.posA j k := by
    have h := jumps (.inl j) o k
    simpa [sideVal,hp.opposite,outer,add_mul] using h
  have scales (j : Fin n) : ∃s t : ℝ, (∀k, q.posA j k=s*p.posA j k) ∧ (∀k,q.negA j k=t*p.posA j k) := by
    obtain ⟨l,hl⟩ := hp.normal (.inl j)
    exact align_pair (hq j) (e j) hl
  choose a c plus minus using scales
  let delta (j : Fin n) (o : Fin b) := a j*q.posV j o-p.posV j o
  have dp (j : Fin n) (o : Fin b) (k : Option (Fin d)) :
      outer (q.posV j) (q.posA j) o k-outer (p.posV j) (p.posA j) o k=delta j o * p.posA j k := by
    simp [outer,plus,delta]; ring
  have dm (j : Fin n) (o : Fin b) (k : Option (Fin d)) :
      outer (q.negV j) (q.negA j) o k-outer (p.negV j) (p.negA j) o k=delta j o * p.posA j k := by
    have hj := jumps (.inl j) o k
    simp only [sideVal,ite_true,Bool.false_eq_true,ite_false] at hj
    linarith [dp j o k]
  obtain ⟨s,hs⟩ := one_region hp
  have sumzero (o : Fin b) (k : Option (Fin d)) :
      (if k.isNone then q.bias o-p.bias o else 0)+(∑j,delta j o *p.posA j k)=0 := by
    have h := congrFun (congrFun (eq s hs) o) k
    have pe (g : group n m) : sideVal q g (s g) o k-sideVal p g (s g) o k =
        Sum.elim (fun j => delta j o*p.posA j k) (fun _ => 0) g := by
      rcases g with j|j
      · cases hs' : s (.inl j) <;> simp [sideVal,hs',dm,dp]
      · cases hs' : s (.inr j) <;> simp [sideVal,hs',sing]
    have sz : (∑g,sideVal q g (s g) o k) - (∑g,sideVal p g (s g) o k) = ∑j,delta j o*p.posA j k := by
      rw [← sum_sub_distrib]
      simp_rw [pe]; simp [Fintype.sum_sum_type]
    unfold matrix at h
    split at h <;> simp_all <;> linarith
  have vanish (o : Fin b) := hn (fun j => delta j o) (fun k => by simpa using sumzero o (some k))
  refine ⟨?_,?_,?_,?_⟩
  · ext o; have h := sumzero o none; simp [vanish o] at h; linarith
  · intro j; obtain ⟨k,hk⟩ := op j
    apply outer_identifies _ hk (hp.positiveOut j)
    intro o k; have h := dp j o k; simpa [vanish o,sub_eq_zero] using h
  · intro j; obtain ⟨k,hk⟩ := om j
    apply outer_identifies _ hk (hp.negativeOut j)
    intro o k; have h := dm j o k; simpa [vanish o,sub_eq_zero] using h
  · intro j; obtain ⟨k,hk⟩ := os j
    exact outer_identifies (sing j) hk (hp.singleOut j)

end
end TwinReLU

end

section

namespace TwinReLU
noncomputable section
open Filter Topology Finset

def Params.data {n m d b} (p : Params n m d b) :=
  (p.posA,p.negA,p.singA,p.posV,p.negV,p.singV,p.bias)
instance {n m d b} : TopologicalSpace (Params n m d b) :=
  TopologicalSpace.induced Params.data inferInstance
theorem continuous_data {n m d b} : Continuous (@Params.data n m d b) := continuous_induced_dom
@[fun_prop] theorem continuous_posA {n m d b} : Continuous (@Params.posA n m d b) :=
  continuous_fst.comp continuous_data
@[fun_prop] theorem continuous_negA {n m d b} : Continuous (@Params.negA n m d b) :=
  continuous_fst.comp (continuous_snd.comp continuous_data)
@[fun_prop] theorem continuous_singA {n m d b} : Continuous (@Params.singA n m d b) :=
  continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_data))
@[fun_prop] theorem continuous_posV {n m d b} : Continuous (@Params.posV n m d b) :=
  continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_data)))
@[fun_prop] theorem continuous_negV {n m d b} : Continuous (@Params.negV n m d b) :=
  continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_data))))
@[fun_prop] theorem continuous_singV {n m d b} : Continuous (@Params.singV n m d b) :=
  continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_data)))))
@[fun_prop] theorem continuous_bias {n m d b} : Continuous (@Params.bias n m d b) :=
  continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_data)))))

def realization {n m d b} (p : Params n m d b) (x : V d) (o : Fin b) :=
  p.bias o + (∑j,(p.posV j o*max (affine (p.posA j) x) 0+p.negV j o*max (affine (p.negA j) x) 0)) +
  ∑j,p.singV j o*max (affine (p.singA j) x) 0

def regularPoint {n m d b} (p : Params n m d b) (x : V d) := ∀g, affine (posRow p g) x≠0

def LocallyIdentifiable {n m d b} (p : Params n m d b) :=
  ∃F : Finset (V d), (∀x∈F,regularPoint p x) ∧
    ∀ᶠ q in 𝓝 p, (∀x∈F, realization q x=realization p x) → equivalent p q

def consistent {n m d b} (p : Params n m d b) (s : group n m → Bool) (x : V d) :=
  (∀j, if s (.inl j) then 0<affine (p.posA j) x ∧ affine (p.negA j) x<0
        else affine (p.posA j) x<0 ∧ 0<affine (p.negA j) x) ∧
  (∀j, if s (.inr j) then 0<affine (p.singA j) x else affine (p.singA j) x<0)

theorem affine_neg {d} (a : Row d) (x : V d) : affine (-a) x = -(affine a x) := by
  simp [affine,Finset.sum_neg_distrib,add_comm]

theorem consistent_self {n m d b} {p : Params n m d b} (hp : Regular p)
    {s : group n m → Bool} {x : V d} (hx : x∈region (posRow p) s) : consistent p s x := by
  constructor
  · intro j; have h := hx (.inl j)
    cases eq : s (.inl j) <;> simpa [eq,posRow,hp.opposite,affine_neg] using h
  · intro j; exact hx (.inr j)

theorem eventually_consistent {n m d b} {p : Params n m d b} {s : group n m → Bool} {x : V d}
    (h : consistent p s x) : ∀ᶠ q in 𝓝 p, consistent q s x := by
  have ca (A : Params n m d b → Row d) (c : Continuous A) : Continuous (fun q => affine (A q) x) := by
    unfold affine; fun_prop
  apply Filter.Eventually.and
  · apply eventually_all.mpr; intro j
    have a := ca (fun q => q.posA j) (by fun_prop)
    have b := ca (fun q => q.negA j) (by fun_prop)
    have hj := h.1 j
    cases hs : s (.inl j) <;> simp only [hs,Bool.false_eq_true,ite_false,ite_true] at hj ⊢
    · exact (a.continuousAt.eventually (gt_mem_nhds hj.1)).and (b.continuousAt.eventually (lt_mem_nhds hj.2))
    · exact (a.continuousAt.eventually (lt_mem_nhds hj.1)).and (b.continuousAt.eventually (gt_mem_nhds hj.2))
  · apply eventually_all.mpr; intro j
    have a := ca (fun q => q.singA j) (by fun_prop)
    have hj := h.2 j
    cases hs : s (.inr j) <;> simp only [hs,Bool.false_eq_true,ite_false,ite_true] at hj ⊢
    · exact a.continuousAt.eventually (gt_mem_nhds hj)
    · exact a.continuousAt.eventually (lt_mem_nhds hj)

theorem affine_sum {ι : Type*} [Fintype ι] {d} (a : ι → Row d) (x : V d) :
    affine (fun k => ∑i, a i k) x=∑i,affine (a i) x := by
  simp only [affine,Finset.sum_add_distrib,Finset.sum_mul]
  rw [Finset.sum_comm (s:=univ (α:=Fin d))]

theorem affine_outer {d b} (v : V b) (a : Row d) (o : Fin b) (x : V d) :
    affine (outer v a o) x=v o*affine a x := by
  simp [affine,outer,mul_add,Finset.mul_sum,mul_assoc]

theorem measured_matrix {n m d b} {p : Params n m d b} {s : group n m → Bool} {x : V d}
    (h : consistent p s x) (o : Fin b) : affine (matrix p s o) x=realization p x o := by
  change affine (fun k => (if k.isNone then p.bias o else 0) + ∑g, sideVal p g (s g) o k) x=_
  calc
    _ = p.bias o+affine (fun k => ∑g,sideVal p g (s g) o k) x := by simp [affine,add_assoc]
    _ = p.bias o+∑g,affine (sideVal p g (s g) o) x := by rw [affine_sum]
    _ = _ := by
      simp only [Fintype.sum_sum_type,realization,← add_assoc]
      congr 1
      · congr 1; apply sum_congr rfl; intro j _
        have hj := h.1 j
        cases hs : s (.inl j) <;> simp only [hs,Bool.false_eq_true,ite_false,ite_true] at hj ⊢
        · change affine (outer (p.negV j) (p.negA j) o) x=_
          rw [affine_outer,max_eq_right hj.1.le,max_eq_left hj.2.le]; ring
        · change affine (outer (p.posV j) (p.posA j) o) x=_
          rw [affine_outer,max_eq_left hj.1.le,max_eq_right hj.2.le]; ring
      · apply sum_congr rfl; intro j _
        have hj := h.2 j
        cases hs : s (.inr j) <;> simp only [hs,Bool.false_eq_true,ite_false,ite_true] at hj ⊢
        · change affine (fun _ => 0) x=_; rw [max_eq_right hj.le]; simp [affine]
        · change affine (outer (p.singV j) (p.singA j) o) x = _
          rw [affine_outer,max_eq_left hj.le]


theorem nearby_orientation {A : Type*} [TopologicalSpace A] {d} (f : A → Row d) (hc : Continuous f)
    (p : A) (h : ∃k, f p (some k)≠0) : ∀ᶠ q in 𝓝 p, stableOrientation (f p) (f q) := by
  obtain ⟨k,hk⟩ := h
  have c : Continuous (fun q => f q (some k)*f p (some k)) := by fun_prop
  exact (c.continuousAt.eventually (lt_mem_nhds (mul_self_pos.mpr hk))).mono fun q hq => ⟨k,hq⟩

theorem nearby_independent {A : Type*} [TopologicalSpace A] {b} (u v : A → V b)
    (hu : Continuous u) (hv : Continuous v) (p : A) (h : Independent (u p) (v p)) :
    ∀ᶠ q in 𝓝 p,Independent (u q) (v q) := by
  obtain ⟨i,j,hij⟩ := h
  have c : Continuous (fun q => u q i*v q j-u q j*v q i) := by fun_prop
  exact (c.continuousAt.eventually_ne hij).mono fun q hq => ⟨i,j,hq⟩

theorem sufficient {n m d b} (p : Params n m d b) (hp : Regular p)
    (hn : IndependentNormals p.posA) (ho : ∀j,Independent (p.posV j) (p.negV j)) :
    LocallyIdentifiable p := by
  classical
  let Mask := group n m → Bool
  let O (s : Mask) := region (posRow p) s
  have existsF (s : Mask) : ∃F : Finset (V d), (∀x∈F,x∈O s) ∧
      ((O s).Nonempty → ∀a b : Row d, (∀x∈F,affine a x=affine b x) → a=b) := by
    by_cases h : (O s).Nonempty
    · obtain ⟨F,hF,anchors⟩ := finite_anchors (O s) (open_region ..) h
      exact ⟨F,hF,fun _ => anchors⟩
    · exact ⟨∅,by simp,fun he => (h he).elim⟩
  choose F contain anchor using existsF
  let batch := univ.biUnion F
  refine ⟨batch,?_,?_⟩
  · intro x hx; obtain ⟨s,_,hs⟩ := mem_biUnion.mp hx
    intro g; have h := contain s x hs g
    cases e : s g <;> simp only [e,Bool.false_eq_true,ite_false,ite_true] at h <;> first | exact h.ne | exact h.ne'
  · have stable : ∀ᶠ q in 𝓝 p, ∀s, ∀x∈F s, consistent q s x := by
      apply eventually_all.mpr; intro s
      apply (F s).eventually_all.mpr
      intro x hx; exact eventually_consistent (consistent_self hp (contain s x hx))
    have plus : ∀ᶠ q in 𝓝 p, ∀j, stableOrientation (p.posA j) (q.posA j) := eventually_all.mpr
      fun j => nearby_orientation (fun q => q.posA j) (by fun_prop) p (hp.normal (.inl j))
    have minus : ∀ᶠ q in 𝓝 p, ∀j, stableOrientation (p.negA j) (q.negA j) := eventually_all.mpr fun j => by
      apply nearby_orientation (fun q : Params n m d b => q.negA j) (by fun_prop) p
      simpa [hp.opposite,posRow] using hp.normal (.inl j)
    have singles : ∀ᶠ q in 𝓝 p, ∀j,stableOrientation (p.singA j) (q.singA j) := eventually_all.mpr
      fun j => nearby_orientation (fun q => q.singA j) (by fun_prop) p (hp.normal (.inr j))
    have indep : ∀ᶠ q in 𝓝 p, ∀j, Independent (q.posV j) (q.negV j) := eventually_all.mpr
      fun j => nearby_independent (fun q => q.posV j) (fun q => q.negV j) (by fun_prop) (by fun_prop) p (ho j)
    filter_upwards [stable,plus,minus,singles,indep] with q hq op om os iq
    intro agree
    apply recover p q hp hn iq op om os
    intro s hs; funext o
    apply anchor s hs
    intro x hx
    rw [measured_matrix (hq s x hx),measured_matrix (consistent_self hp (contain s x hx))]
    exact congrFun (agree x (mem_biUnion.mpr ⟨s,mem_univ _,hx⟩)) o

end
end TwinReLU

end

section

namespace TwinReLU
noncomputable section
open Filter Topology Finset

theorem obstruction {n m d b} (p : Params n m d b) (hp : Regular p)
    (f : ℝ → Params n m d b) (c : Continuous f) (init : f 0=p)
    (mat : ∀ t s, matrix (f t) s=matrix p s)
    (diff : ∀t, 0<t → ¬equivalent p (f t)) : ¬LocallyIdentifiable p := by
  rintro ⟨F,reg,id⟩
  have limit : Tendsto f (𝓝 0) (𝓝 p) := by simpa [init] using (c.continuousAt (x:=0)).tendsto
  let mask (x : V d) (g : group n m) := decide (0<affine (posRow p g) x)
  have cell (x : V d) (hx : x∈F) : x ∈ region (posRow p) (mask x) := by
    intro g
    by_cases e : 0<affine (posRow p g) x
    · simp [mask,e]
    · simpa [mask,e] using lt_of_le_of_ne (le_of_not_gt e) (reg x hx g)
  have stability : ∀ᶠ t in 𝓝 (0:ℝ), ∀x∈F, consistent (f t) (mask x) x :=
    F.eventually_all.mpr (fun x hx => limit.eventually (eventually_consistent (consistent_self hp (cell x hx))))
  obtain ⟨t,ht,htF,hid⟩ := small_positive (stability.and (limit.eventually id))
  apply diff t ht
  apply hid
  intro x hx; ext o
  rw [← measured_matrix (htF x hx),mat,measured_matrix (consistent_self hp (cell x hx))]

def transfer {n m d b} (p : Params n m d b) (c : V n) (r : Fin b) (t : ℝ) : Params n m d b :=
  {p with
    posV := fun j o => p.posV j o + (if o=r then t else 0)*c j
    negV := fun j o => p.negV j o - (if o=r then t else 0)*c j
    bias := fun o => p.bias o - (if o=r then t else 0)*(∑j,c j*p.posA j none)}

theorem transfer_mat {n m d b} (p : Params n m d b) (hp : Regular p) (c : V n) (r : Fin b)
    (hn : ∀k : Fin d, (∑j,c j*p.posA j (some k))=0) (t : ℝ) (s : group n m → Bool) :
    matrix (transfer p c r t) s=matrix p s := by
  funext o k
  let a := if o=r then t else 0
  have each (g : group n m) : sideVal (transfer p c r t) g (s g) o k-sideVal p g (s g) o k =
      Sum.elim (fun j => a*(c j*p.posA j k)) (fun _ => 0) g := by
    cases g with
    | inl j => by_cases h : o=r <;> cases s (.inl j) <;> simp [sideVal,transfer,outer,hp.opposite,a,h] <;> ring
    | inr j => cases s (.inr j) <;> simp [sideVal,transfer,outer]
  have sums : (∑g,sideVal (transfer p c r t) g (s g) o k) - (∑g,sideVal p g (s g) o k) =
      a*(∑j,c j*p.posA j k) := by
    rw [← sum_sub_distrib]
    simp_rw [each]; simp [Fintype.sum_sum_type,mul_sum]
  cases k with
  | none => simp only [matrix,Option.isNone_none,ite_true,transfer]; dsimp [a,transfer] at sums; linarith
  | some k => rw [hn] at sums; simpa [matrix] using sub_eq_zero.mp (by simpa using sums)

@[local fun_prop] theorem continuous_branch (P : Prop) [Decidable P] (f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun t => if P then f t else g t) := by
  by_cases h : P <;> simp [h,hf,hg]

theorem normals_necessary {n m d b} (p : Params n m d b) (hp : Regular p)
    (ident : LocallyIdentifiable p) : IndependentNormals p.posA := by
  intro c hn j
  by_contra hj
  obtain ⟨r,_hr⟩ := hp.positiveOut j
  apply obstruction p hp (transfer p c r) _ _ (transfer_mat p hp c r hn) _ ident
  · apply continuous_induced_rng.mpr; unfold Params.data transfer
    fun_prop (disch := fun_prop)
  · cases p; simp [transfer]
  · intro t ht eq
    obtain ⟨a,ha,hA,hV⟩ := eq.2.1 j
    obtain ⟨k,hk⟩ := hp.normal (.inl j)
    change p.posA j (some k)≠0 at hk
    have e := hA (some k)
    change p.posA j (some k)=a*p.posA j (some k) at e
    have one : a=1 := (mul_left_inj' hk).mp (by simpa using e.symm)
    have out := hV r
    simp [transfer,one] at out
    exact out.elim ht.ne' hj

def shift {n m d b} (p : Params n m d b) (j : Fin n) (c t : ℝ) : Params n m d b :=
  {p with
    posA := fun i k => p.posA i k + if i=j ∧ k.isNone then t else 0
    negA := fun i k => p.negA i k + if i=j ∧ k.isNone then t/c else 0
    bias := fun o => p.bias o-t*p.posV j o}

theorem shift_mat {n m d b} (p : Params n m d b) (j : Fin n) {c : ℝ}
    (hc : c≠0) (prop : ∀o,p.negV j o=c*p.posV j o) (t : ℝ) (s : group n m → Bool) :
    matrix (shift p j c t) s=matrix p s := by
  classical
  funext o k
  let a := if k.isNone then t*p.posV j o else 0
  have each (g : group n m) : sideVal (shift p j c t) g (s g) o k-sideVal p g (s g) o k =
      if g=.inl j then a else 0 := by
    rcases g with i|i
    · by_cases hi : i=j
      · subst i; cases k <;> cases s (.inl j) <;> simp [a,sideVal,shift,outer,prop] <;> field_simp <;> ring
      · cases s (.inl i) <;> simp [a,hi,sideVal,shift,outer]
    · cases s (.inr i) <;> simp [sideVal,shift]
  have sums : (∑g,sideVal (shift p j c t) g (s g) o k)-(∑g,sideVal p g (s g) o k)=a := by
    rw [← sum_sub_distrib]; simp_rw [each]; simp
  cases k <;> simp only [matrix,shift,Option.isNone_some,Option.isNone_none,Bool.false_eq_true,ite_true,ite_false] <;>
    dsimp [a,shift] at sums <;> linarith

theorem outputs_necessary {n m d b} (p : Params n m d b) (hp : Regular p)
    (ident : LocallyIdentifiable p) (j : Fin n) : Independent (p.posV j) (p.negV j) := by
  by_contra dep
  obtain ⟨c,prop⟩ := dependent_multiple dep (hp.positiveOut j)
  have hc : c≠0 := by
    obtain ⟨i,hi⟩ := hp.negativeOut j
    intro e; exact hi (by simp [prop,e])
  apply obstruction p hp (shift p j c) _ _ (shift_mat p j hc prop) _ ident
  · apply continuous_induced_rng.mpr; unfold Params.data shift
    fun_prop (disch := fun_prop)
  · cases p
    simp [shift]
  · intro t ht eq
    obtain ⟨a,ha,hA,_⟩ := eq.2.1 j
    obtain ⟨k,hk⟩ := hp.normal (.inl j)
    change p.posA j (some k)≠0 at hk
    have e := hA (some k)
    simp [shift] at e
    have one : a=1 := (mul_left_inj' hk).mp (by simpa using e.symm)
    have bias := hA none
    simp [shift,one] at bias
    linarith

/-- For a shallow network with free hidden and output biases, normalized opposite
pairs, separate activation hyperplanes, and nonzero unit factors, finitely many
off-hyperplane observations identify the parameters locally up to positive unit
scaling exactly under the two independence conditions. -/
theorem finite_local_identification {n m d b} (p : Params n m d b) (hp : Regular p) :
    LocallyIdentifiable p ↔ IndependentNormals p.posA ∧ ∀j,Independent (p.posV j) (p.negV j) :=
  ⟨fun h => ⟨normals_necessary p hp h, outputs_necessary p hp h⟩,
    fun h => sufficient p hp h.1 h.2⟩

end
end TwinReLU

end

section

namespace TwinReLU
noncomputable section
open Filter Topology Finset

def hyperplane {d} (a : Row d) := { x : V d | affine a x=0 }

/-- Distinct affine hyperplanes with nonzero normals cannot contain one another. -/
theorem hyperplane_escape {d} {f g : Row d} (hf : ∃j, f (some j)≠0)
    (hg : ∃j, g (some j)≠0) (h : hyperplane f ≠ hyperplane g) :
    ∃x, affine f x=0 ∧ affine g x≠0 := by
  by_contra! no
  obtain ⟨j,hj⟩ := hf
  have eval (x : V d) : affine g x=(g (some j)/f (some j))*affine f x := by
    have q : affine f (step x j (-affine f x/f (some j)))=0 := by rw [affine_step]; field_simp; ring
    have e := no _ q
    rw [affine_step] at e; field_simp at e ⊢; linarith
  have scale : g (some j)/f (some j)≠0 := by
    intro z
    obtain ⟨k,hk⟩ := hg
    have e := eval (step 0 k 1); have e0 := eval 0
    rw [affine_step,z,zero_mul,mul_one] at e; rw [z,zero_mul] at e0
    exact hk (by linarith)
  apply h
  ext x; change affine f x=0 ↔ affine g x=0
  rw [eval,mul_eq_zero,or_iff_right scale]

theorem normals_iff {n d} (a : Fin n → Row d) :
    IndependentNormals a ↔ LinearIndependent ℝ (fun j k => a j (some k)) := by
  rw [Fintype.linearIndependent_iff]; unfold IndependentNormals
  have eq (c : V n) : (∑j,c j • (fun k => a j (some k)))=0 ↔
      ∀k, (∑j,c j*a j (some k))=0 := by simp [funext_iff,Finset.sum_apply]
  simp_rw [eq]

theorem outputs_iff {b} (u v : V b) (hu : ∃i,u i≠0) :
    Independent u v ↔ LinearIndependent ℝ ![u,v] := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h c hc
    have eq := linear_comb h (x:=c 0) (y:=c 1) (by
      intro i
      have hi := congrFun hc i
      simpa [Fin.sum_univ_succ,mul_comm] using hi)
    intro i; fin_cases i
    · exact eq.1
    · exact eq.2
  · intro h; by_contra dep
    obtain ⟨a,e⟩ := dependent_multiple dep hu
    have z : (∑ j : Fin 2, (![(-a),1] : V 2) j • (![u,v] : Fin 2 → V b) j)=0 := by
      ext i; simp [Fin.sum_univ_succ,e]
    have := h ![-a,1] z 1
    simpa using this

/-- Finitely many off-hyperplane inputs identify all nearby unit factors up to
positive scaling if and only if the opposite-pair normals are independent and
each pair's two outgoing vectors are independent. Singletons have no additional
independence condition. -/
theorem opposite_pair_criterion {n m d b} (p : Params n m d b)
    (opposite : ∀j,p.negA j= -p.posA j)
    (normal : ∀g,∃k, posRow p g (some k)≠0)
    (planes : Function.Injective (fun g => hyperplane (posRow p g)))
    (positiveOut : ∀j,∃i,p.posV j i≠0)
    (negativeOut : ∀j,∃i,p.negV j i≠0)
    (singleOut : ∀j,∃i,p.singV j i≠0) :
    LocallyIdentifiable p ↔
      LinearIndependent ℝ (fun j k => p.posA j (some k)) ∧
      ∀j, LinearIndependent ℝ ![p.posV j,p.negV j] := by
  have hp : Regular p := ⟨opposite,normal,fun i j hij =>
    hyperplane_escape (normal j) (normal i) (planes.ne hij.symm),positiveOut,negativeOut,singleOut⟩
  rw [finite_local_identification p hp,normals_iff]
  simp_rw [outputs_iff _ _ (positiveOut _)]

end
end TwinReLU

end

section

namespace TwinReLU
noncomputable section
open Filter Topology Finset

/-- Choose a different positive hidden scale on each negative unit. -/
def rescale {n m d b} (a : V n) (p : Params n m d b) : Params n m d b :=
  { p with negA := fun j k => a j*p.negA j k, negV := fun j o => p.negV j o/a j }

theorem continuous_rescale {n m d b} (a : V n) : Continuous (@rescale n m d b a) := by
  apply continuous_induced_rng.mpr
  unfold Params.data rescale; fun_prop

theorem rescale_eval {n m d b} (a : V n) (ha : ∀j, 0<a j) (p : Params n m d b) (x : V d) :
    realization (rescale a p) x=realization p x := by
  funext o
  unfold realization
  congr 2
  apply sum_congr rfl; intro j _
  have scaled : affine ((rescale a p).negA j) x=a j*affine (p.negA j) x := by
    simp [affine,rescale,mul_add,mul_sum,mul_assoc]
  rw [scaled]
  change p.posV j o * max (affine (p.posA j) x) 0 + (p.negV j o / a j) * max (a j * affine (p.negA j) x) 0 = _
  rw [← show a j*max (affine (p.negA j) x) 0=max (a j*affine (p.negA j) x) 0 by
    rw [mul_max_of_nonneg _ _ (ha j).le,mul_zero]]
  field_simp [(ha j).ne']
  <;> ring

theorem rescale_reflect {n m d b} (a : V n) (ha : ∀j,0<a j) (p q : Params n m d b) :
    equivalent (rescale a p) (rescale a q) → equivalent p q := by
  rintro ⟨bias,pos,neg,sing⟩
  refine ⟨bias,pos,?_,sing⟩; intro j
  obtain ⟨s,hs,hA,hV⟩ := neg j
  refine ⟨s,hs,?_,?_⟩
  · intro k
    apply (mul_right_inj' (ha j).ne').mp
    have e := hA k
    change a j*q.negA j k=s*(a j*p.negA j k) at e
    linear_combination e
  · intro o
    have e := hV o
    change p.negV j o/a j=s*(q.negV j o/a j) at e
    field_simp [(ha j).ne'] at e; exact e

theorem rescale_pull {n m d b} (a : V n) (ha : ∀j,0<a j) (p : Params n m d b)
    (h : LocallyIdentifiable (rescale a p)) : LocallyIdentifiable p := by
  obtain ⟨F,valid,near⟩ := h
  refine ⟨F,valid,?_⟩
  have ce := (continuous_rescale (m:=m) (d:=d) (b:=b) a).continuousAt (x:=p)
  filter_upwards [ce.tendsto.eventually near] with q hq
  intro eq
  apply rescale_reflect a ha p q
  apply hq; intro x hx; simpa only [rescale_eval a ha] using eq x hx

theorem rescale_iff {n m d b} (a : V n) (ha : ∀j,0<a j) (p : Params n m d b) :
    LocallyIdentifiable p ↔ LocallyIdentifiable (rescale a p) := by
  refine ⟨?_,rescale_pull a ha p⟩
  intro h; apply rescale_pull (fun j => (a j)⁻¹) (fun j => inv_pos.mpr (ha j))
  have e : rescale (fun j => (a j)⁻¹) (rescale a p)=p := by
    cases p; simp [rescale,inv_mul_cancel_left₀ (ha _).ne',div_div_eq_mul_div,mul_assoc,(ha _).ne']
  rwa [e]

/-- The general opposite forms may have any negative proportionality factor.
No assumption on a nearby network's hyperplanes is imposed. -/
theorem opposite_relu_pairs {n m d b} (p : Params n m d b)
    (opposite : ∀j,∃c : ℝ, 0<c ∧ ∀k, p.negA j k= -c*p.posA j k)
    (normal : ∀g,∃k, posRow p g (some k)≠0)
    (planes : Function.Injective (fun g => hyperplane (posRow p g)))
    (positiveOut : ∀j,∃i,p.posV j i≠0)
    (negativeOut : ∀j,∃i,p.negV j i≠0)
    (singleOut : ∀j,∃i,p.singV j i≠0) :
    LocallyIdentifiable p ↔
      LinearIndependent ℝ (fun j k => p.posA j (some k)) ∧
      ∀j, LinearIndependent ℝ ![p.posV j,p.negV j] := by
  choose c hc hscale using opposite
  let a : V n := fun j => (c j)⁻¹
  have pos : ∀j,0<a j := fun j => inv_pos.mpr (hc j)
  let q := rescale a p
  have neg (j) : q.negA j = -q.posA j := by
    ext k
    simp [q,rescale,a,hscale,mul_assoc,inv_mul_cancel_left₀ (hc j).ne']
  have nn (j) : ∃i,q.negV j i≠0 := by
    obtain ⟨i,hi⟩ := negativeOut j; exact ⟨i, div_ne_zero hi (pos j).ne'⟩
  rw [rescale_iff a pos p,opposite_pair_criterion q neg normal planes positiveOut nn singleOut]
  apply and_congr Iff.rfl
  apply forall_congr'; intro j
  rw [← outputs_iff (q.posV j) (q.negV j) (positiveOut j),← outputs_iff (p.posV j) (p.negV j) (positiveOut j)]
  change (∃i l, p.posV j i*(p.negV j l/a j)-p.posV j l*(p.negV j i/a j)≠0) ↔ _
  unfold Independent
  simp_rw [← mul_div_assoc,← sub_div]
  simp [(pos j).ne']

end
end TwinReLU

end
