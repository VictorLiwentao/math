import DMM.AnalyticSegre
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Detecting Zariski density in a surface by tangent directions.
In blow-up coordinates x,y = x*s, a nonzero polynomial has a nonzero
lowest x coefficient in ℂ[s]. Every tangent slope would be a root. -/
noncomputable section
namespace DMM.TangentCone
open Filter Function Topology Polynomial

abbrev Poly2 := Polynomial (Polynomial ℂ)
def value (x s : ℂ) := eval₂RingHom (evalRingHom s) x

lemma value_X (x s : ℂ) : value x s X = x := eval₂_X _ _
lemma value_C (x s : ℂ) (r : Polynomial ℂ) :
    value x s (C r) = r.eval s := eval₂_C _ _

lemma value_limit {u v : ℂ → ℂ} {s : ℂ}
    (hu : Tendsto u (𝓝[≠] 0) (𝓝 0)) (hv : Tendsto v (𝓝[≠] 0) (𝓝 s)) (p : Poly2) :
    Tendsto (fun z => value (u z) (v z) p) (𝓝[≠] 0) (𝓝 (value 0 s p)) := by
  induction p using Polynomial.induction_on with
  | C a =>
    simp only [value_C]
    exact ((a.continuous.continuousAt).tendsto).comp hv
  | add p q ih iq =>
    simp only [map_add]
    exact ih.add iq
  | monomial n a ih =>
    simp only [map_mul,map_pow,value_X,value_C]
    exact (((a.continuous.continuousAt).tendsto).comp hv).mul (hu.pow _)

def Along (p : Poly2) (s : ℂ) : Prop :=
  ∃ u v : ℂ → ℂ, Tendsto u (𝓝[≠] 0) (𝓝 0) ∧ Tendsto v (𝓝[≠] 0) (𝓝 s) ∧
    ∀ᶠ z in 𝓝[≠] (0:ℂ), u z ≠ 0 ∧ value (u z) (v z) p = 0

theorem slopes {p : Poly2} (h : {s | Along p s}.Infinite) : p = 0 := by
  by_contra n
  have cc : p.coeff 0 = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine h.mono ?_
    rintro s ⟨u,v,hu,hv,he⟩
    have e : value 0 s p = 0 := tendsto_nhds_unique_of_eventuallyEq
      (value_limit hu hv p) tendsto_const_nhds (he.mono (fun _ hx => hx.2))
    change p.eval₂ (evalRingHom s) 0 = 0 at e
    rw [eval₂_at_zero] at e
    exact e
  obtain ⟨q,hq⟩ := X_dvd_iff.mpr cc
  have nq : q ≠ 0 := fun e => n (hq.trans (by rw [e,mul_zero]))
  have next : {s | Along q s}.Infinite := by
    refine h.mono ?_
    rintro s ⟨u,v,hu,hv,he⟩
    refine ⟨u,v,hu,hv,?_⟩
    filter_upwards [he] with z hz
    obtain ⟨hn,hz⟩ := hz
    rw [hq,map_mul,value_X] at hz
    exact ⟨hn,(mul_eq_zero.mp hz).resolve_left hn⟩
  exact nq (slopes next)
termination_by p.natDegree
decreasing_by rw [hq,natDegree_X_mul nq]; omega

def blown (a : ℂ) : Fin 4 → Poly2 :=
  let c : Poly2 := C (C a)
  let i : Poly2 := C (C Complex.I)
  let z : Poly2 := X * C X
  ![c*(2*X*z),c*(X+z),c*(-i*(X-z)),c*2]

lemma blown_value (a x s : ℂ) (j : Fin 4) :
    value x s (blown a j) = (a • vector (seg Complex.I x 1 (x*s) 1)) j := by
  have et : value x s 2 = 2 := map_ofNat _ _
  fin_cases j <;> simp [blown,vector,seg,value_C,value_X,et] <;> ring_nf <;> simp

lemma substitute (a : ℂ) (h : Four ℂ) (x s : ℂ) :
    value x s (MvPolynomial.eval₂Hom (C.comp C) (blown a) h) =
      MvPolynomial.aeval (a • vector (seg Complex.I x 1 (x*s) 1)) h := by
  induction h using MvPolynomial.induction_on with
  | C r => simp [value_C]
  | add r s hr hs => rw [map_add,map_add,map_add,hr,hs]
  | mul_X r j hr =>
    rw [map_mul,map_mul,map_mul,hr,MvPolynomial.eval₂Hom_X',MvPolynomial.aeval_X,blown_value]

theorem dense_by_slopes (a : ℂ) (h : Four ℂ)
    (hs : {s | Along (MvPolynomial.eval₂Hom (C.comp C) (blown a) h) s}.Infinite) :
    ∀ x y : ℂ, MvPolynomial.aeval (a • vector (seg Complex.I x 1 y 1)) h = 0 := by
  have hp := slopes hs
  intro x y
  have hc : Continuous (fun z => MvPolynomial.aeval (a • vector (seg Complex.I z 1 y 1)) h) := by
    apply continuous_four_eval
    intro j
    fin_cases j <;> simp [vector,seg] <;> fun_prop
  apply (closure_minimal (s := ({0} : Set ℂ)ᶜ) (t := {z |
      MvPolynomial.aeval (a • vector (seg Complex.I z 1 y 1)) h = 0})
      _ (isClosed_eq hc continuous_const)) ((dense_compl_singleton (0:ℂ)) x)
  intro z hz
  have he := substitute a h z (y/z)
  rw [hp,map_zero,mul_div_cancel₀ _ (show z ≠ 0 from hz)] at he
  exact he.symm

end DMM.TangentCone
