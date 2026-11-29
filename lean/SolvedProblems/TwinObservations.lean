module

public import SolvedProblems.TwinRecovery

@[expose] public section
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
