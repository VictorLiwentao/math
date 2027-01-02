import DMM.ReducedFiltration

/-! Project the Euler vector field centred at a point into the tangent
directions of the complete intersection, clearing one Jacobian minor. -/
noncomputable section
namespace DMM.Specialize
open MvPolynomial
variable {K : Type*} [Field K]

def offset (x : Fin 4 → K) (i : Fin 4) : Four K := X i - C (x i)
abbrev atIdeal (x : Fin 4 → K) := RingHom.ker (eval x)

lemma offset_mem (x : Fin 4 → K) (i : Fin 4) : offset x i ∈ atIdeal x := by
  simp [atIdeal,RingHom.mem_ker,offset]

lemma rest_mem (x : Fin 4 → K) (p : Four K) :
    p-C (eval x p) ∈ atIdeal x := by simp [atIdeal,RingHom.mem_ker]

def radial (x : Fin 4 → K) : FourDer K :=
  offset x 0 • pderiv 0 + offset x 1 • pderiv 1 +
  offset x 2 • pderiv 2 + offset x 3 • pderiv 3

lemma radial_X (x : Fin 4 → K) (i : Fin 4) : radial x (X i) = offset x i := by
  fin_cases i <;> simp [radial,pderiv_X]

lemma first_taylor (x : Fin 4 → K) (p : Four K) :
    radial x p - (p-C (eval x p)) ∈ atIdeal x ^ 2 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [radial]
  | add a b ha hb =>
    rw [map_add,map_add,map_add]
    convert (atIdeal x ^ 2).add_mem ha hb using 1
    ring
  | mul_X p i hp =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,radial_X,map_mul,eval_X,map_mul]
    have h := Ideal.mul_mem_mul (rest_mem x p) (offset_mem x i)
    rw [← pow_two] at h
    convert (atIdeal x ^ 2).add_mem ((atIdeal x ^ 2).mul_mem_left (X i) hp) h using 1
    unfold offset
    ring

lemma radial_linear (x : Fin 4 → K) (p : Four K) (h : p ∈ atIdeal x) :
    radial x p - p ∈ atIdeal x ^ 2 := by
  simpa only [show eval x p = 0 from h,map_zero,sub_zero] using first_taylor x p

def projected (x : Fin 4 → K) (f g : Four K) (i j : Fin 4) : FourDer K :=
  offset x 0 • tangentDer f g i j 0 + offset x 1 • tangentDer f g i j 1 +
  offset x 2 • tangentDer f g i j 2 + offset x 3 • tangentDer f g i j 3

lemma projected_stable (x : Fin 4 → K) (f g : Four K) (i j : Fin 4) :
    DStable (projected x f g i j) (Ideal.span {f,g}) := by
  intro a h
  have ha (k : Fin 4) := (Ideal.span {f,g}).mul_mem_left (offset x k)
    (tangent_stable f g i j k a h)
  simp only [projected,Derivation.add_apply,Derivation.smul_apply,smul_eq_mul]
  exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ (ha 0) (ha 1)) (ha 2)) (ha 3)

set_option maxHeartbeats 1000000 in
lemma projected_linear {x : Fin 4 → K} {f g : Four K} (hf : f ∈ atIdeal x)
    (hg : g ∈ atIdeal x) (i j : Fin 4) (a : Four K) (ha : a ∈ atIdeal x) :
    projected x f g i j a - jac f g i j*a ∈ Ideal.span {f,g} ⊔ atIdeal x ^ 2 := by
  let U := Ideal.span {f,g} ⊔ atIdeal x ^ 2
  have mem (p : Four K) (h : p ∈ atIdeal x) (hp : p ∈ Ideal.span {f,g}) : radial x p ∈ U :=
    Submodule.mem_sup.mpr ⟨_,hp,_,radial_linear x p h,by ring⟩
  have h1 : radial x a - a ∈ U := Submodule.mem_sup_right (radial_linear x a ha)
  have h2 : radial x f ∈ U := mem f hf (Ideal.subset_span (by simp))
  have h3 : radial x g ∈ U := mem g hg (Ideal.subset_span (by simp))
  convert U.add_mem (U.add_mem (U.mul_mem_left (jac f g i j) h1)
    (U.mul_mem_left (jac g a i j) h2)) (U.mul_mem_left (jac a f i j) h3) using 1
  simp only [projected,radial,tangentDer,Derivation.add_apply,Derivation.smul_apply,smul_eq_mul,jac]
  ring
end DMM.Specialize
