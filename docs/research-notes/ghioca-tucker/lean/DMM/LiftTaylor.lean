import DMM.LiftLinear

/-! Taylor's formula over a square-zero extension, for the actual integral
polynomials and for the moving octic. -/
noncomputable section
namespace DMM.Lift
open MvPolynomial DMM.Specialize
variable {R : Type*} [CommRing R]
def row (x : Vec R) (f : Z) : Vec R := fun k => aeval x (pderiv k f)
def value (x : Vec R) (s : R) : R := aeval x B0 + s*aeval x shiftB
def varying (x : Vec R) (s : R) : Vec R := row x B0 + s • row x shiftB

lemma row_prod (x : Vec R) (p : Z) (i : Fin 4) :
    row x (p * X i) = (x i) • row x p + (aeval x p) • Pi.single i 1 := by
  ext k
  by_cases h : k = i
  · subst i
    simp [row,mul_comm,add_comm]
  · simp [row,pderiv_X,h,Ne.symm h,mul_comm]

lemma left_add (u v w : Vec R) : dot (u+v) w = dot u w + dot v w := by
  simp [dot,add_mul,Finset.sum_add_distrib]
lemma left_smul (r : R) (u v : Vec R) : dot (r • u) v = r * dot u v := by
  simp [dot,mul_assoc,Finset.mul_sum]

lemma sqzero {I : Ideal R} (hI : I^2 = ⊥) {a b : R} (ha : a ∈ I) (hb : b ∈ I) : a*b = 0 := by
  have h := Ideal.mul_mem_mul ha hb
  rwa [← pow_two,hI,Submodule.mem_bot] at h

lemma taylor {I : Ideal R} (hI : I^2 = ⊥) (x : Vec R) {w : Vec R}
    (hw : ∀ i, w i ∈ I) (p : Z) :
    aeval (x+w) p = aeval x p + dot (row x p) w := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [row,dot]
  | add p q hp hq =>
    have eq : row x (p+q) = row x p + row x q := by ext; simp [row]
    rw [map_add,map_add,eq,left_add,hp,hq]
    ring
  | mul_X p i hp =>
    have e : dot (Pi.single i 1) w = w i := by simp [dot,Pi.single_apply]
    rw [map_mul,map_mul,aeval_X,aeval_X,Pi.add_apply,hp,row_prod,left_add,left_smul,left_smul,e]
    linear_combination sqzero hI (dot_mem (row x p) hw) (hw i)

lemma taylor_vary {I : Ideal R} (hI : I^2 = ⊥) (x : Vec R) {w : Vec R}
    (hw : ∀ i, w i ∈ I) (s : R) :
    value (x+w) s = value x s + dot (varying x s) w := by
  rw [value,value,varying,taylor hI x hw,taylor hI x hw,left_add,left_smul]
  ring

end DMM.Lift
