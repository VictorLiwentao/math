module
public import SolvedProblems.KazhdanLusztigInterpolation
public import SolvedProblems.KazhdanLusztigColorSpace

/-! Commuting operators descend to the separate endpoint components at the graph specialization. -/
@[expose] public section
noncomputable section
namespace KLMasks.Moves
open Rule
open scoped Classical
variable {S W : Type*} [Group W] {n m : ℕ} {M : CoxeterMatrix S}
    (cs : CoxeterSystem M W) (w : Fin n → S)

variable {w} {T : Module.End ℂ (Free w)}

include cs in
theorem weight_support (ht : ∀ s : Letter w, Commute T (letter M s)) (f : Mask n)
    (c : Mask n → ℂ) (hc : ∀ v, readAt M w f (T v) = ∑ g, c g * readAt M w g v)
    (g : Mask n) (hg : c g ≠ 0) (s : Letter w) :
    weightAt M w f s = weightAt M w g s := by
  let d := fun a => c a * (weightAt M w f s - weightAt M w a s)
  have he : ∑ a, d a • readRow M w a = 0 := by
    funext b
    let v := atom (w := w) (b,0)
    have e := hc (letter M s v)
    have hh : T (letter M s v) = letter M s (T v) := LinearMap.congr_fun (ht s).eq v
    rw [hh,read_letter,hc,Finset.mul_sum] at e
    simp only [read_letter] at e
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    refine Eq.trans ?_ (sub_eq_zero.mpr e)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold d weightAt readRow v
    ring
  have h := Fintype.linearIndependent_iff.mp (readRow_independent cs w) d he g
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hg)

theorem endpoint_expansion (h : Preserves M T) (f : Mask n) :
    ∃ c : Mask n → ℂ, (∀ g, c g ≠ 0 → endpoint cs w f = endpoint cs w g) ∧
      ∀ v, readAt M w f (T v) = ∑ g, c g * readAt M w g v := by
  obtain ⟨c,hc⟩ := read_expansion cs h.2.1 f
  exact ⟨c,fun g hg => endpoint_separation cs w f g (weight_support cs h.2.2 f c hc g hg),hc⟩

def restrictAt (w : Fin n → S) (u : W) : Free w →ₗ[ℂ] (Fiber cs w u → ℂ) :=
  LinearMap.pi (fun f => readAt M w f.val)

theorem restrictAt_eq (h : Preserves M T) (u : W) {v v' : Free w}
    (he : restrictAt cs w u v = restrictAt cs w u v') :
    restrictAt cs w u (T v) = restrictAt cs w u (T v') := by
  funext f
  obtain ⟨c,hs,hc⟩ := endpoint_expansion cs h f.val
  change readAt M w f.val (T v) = readAt M w f.val (T v')
  rw [hc,hc]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases e : c g = 0
  · simp [e]
  exact congrArg (c g * ·) (congrFun he ⟨g,(hs g e).symm.trans f.property⟩)

def allRows (M : CoxeterMatrix S) (w : Fin n → S) : Module.End ℂ (Mask n → ℂ) where
  toFun a f := ∑ g, a g * readRow M w g f
  map_add' a b := by ext; simp [add_mul,Finset.sum_add_distrib]
  map_smul' c a := by ext; simp [Finset.mul_sum,mul_assoc]

include cs in
theorem allRows_bijective (w : Fin n → S) : Function.Bijective (allRows M w) := by
  have hs : Function.Surjective (allRows M w) := by
    intro v
    obtain ⟨c,hc⟩ := readRow_span cs w v
    exact ⟨c,funext fun a => (hc a).symm⟩
  exact ⟨LinearMap.injective_iff_surjective.mpr hs,hs⟩

include cs in
/-- Interpolate an arbitrary function on all masks by a single linear
combination of squarefree monomials. -/
theorem interpolate (w : Fin n → S) (v : Mask n → ℂ) :
    ∃ z : Free w, ∀ f, readAt M w f z = v f := by
  let e := LinearEquiv.ofBijective (allRows M w) (allRows_bijective cs w)
  let L := (Finsupp.linearCombination ℂ v).comp (Finsupp.linearEquivFunOnFinite ℂ ℂ (Mask n)).symm.toLinearMap
  let l := L.comp e.symm.toLinearMap
  let b := Pi.basisFun ℂ (Mask n)
  refine ⟨∑ a, l (b a) • atom (w := w) (a,0),fun f => ?_⟩
  have he : l (readRow M w f) = v f := by
    have hh : e (b f) = readRow M w f := by
      change allRows M w (b f) = _
      ext a
      simp [allRows,b,Pi.single_apply]
    rw [←hh]
    simp [l,L,b]
  rw [← he]
  rw [← b.sum_repr (readRow M w f)]
  simp only [map_sum,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro a _
  simp [b,readRow,mul_comm]

theorem restrict_surjective (w : Fin n → S) (u : W) :
    Function.Surjective (restrictAt cs w u) := by
  intro v
  obtain ⟨z,hz⟩ := interpolate cs w (fun f => if h : endpoint cs w f = u then v ⟨f,h⟩ else 0)
  refine ⟨z,funext fun f => ?_⟩
  change readAt M w f.val z = v f
  rw [hz,dite_eq_left f.property]

end KLMasks.Moves
