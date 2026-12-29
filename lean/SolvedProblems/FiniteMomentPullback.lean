module
public import SolvedProblems.FiniteMomentAll
public import SolvedProblems.FiniteMomentAffine

@[expose] public section
noncomputable section
namespace FiniteMomentLaw.Higher
open MeasureTheory Set Metric Filter FiniteMomentHalfspace FiniteMomentRadon
open scoped ContDiff Topology

variable {n k d : ℕ} {f g m l : X n → ℝ}

def Good (f g m : X n → ℝ) :=
  Integrable (fun x => m x * f x) ∧ Integrable (fun x => m x * g x) ∧
    (∫ x, m x * f x) = ∫ x, m x * g x

lemma Good.add (hm : Good f g m) (hl : Good f g l) :
    Good f g (fun x => m x + l x) := by
  unfold Good
  simp_rw [add_mul]
  refine ⟨hm.1.add hl.1, hm.2.1.add hl.2.1,?_⟩
  rw [integral_add hm.1 hl.1,integral_add hm.2.1 hl.2.1,hm.2.2,hl.2.2]

lemma Good.scale (hm : Good f g m) (a : ℝ) :
    Good f g (fun x => a * m x) := by
  unfold Good
  simp_rw [mul_assoc]
  refine ⟨hm.1.const_mul _,hm.2.1.const_mul _,?_⟩
  rw [integral_const_mul,integral_const_mul,hm.2.2]

lemma Good.sum (m : Fin n → X n → ℝ) (hm : ∀ i, Good f g (m i)) :
    Good f g (fun x => ∑ i, m i x) := by
  unfold Good
  simp_rw [Finset.sum_mul]
  refine ⟨integrable_finsetSum _ (fun i _ => (hm i).1),
    integrable_finsetSum _ (fun i _ => (hm i).2.1),?_⟩
  rw [integral_finsetSum _ (fun i _ => (hm i).1),integral_finsetSum _ (fun i _ => (hm i).2.1)]
  exact Finset.sum_congr rfl (fun i _ => (hm i).2.2)

def unit (i : Fin n) : X n := (0,Pi.single i 1)

lemma expansion (u : U n) (x : X n) :
    u x = u ex*x.1.1 + u ey*x.1.2 + ∑ i, u (unit i)*x.2 i := by
  rcases x with ⟨p,y⟩
  rw [linear_split]
  have eq : ((0,y) : X n) = ∑ i, y i • unit i := by
    apply Prod.ext
    · simp [Prod.fst_sum,unit]
    · funext j
      simp [Prod.snd_sum,unit,Finset.sum_apply,Pi.single_apply]
  rw [eq,map_sum]
  simp_rw [map_smul,smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma Good.linear (h : Good f g m) (hx : Good f g (fun x => x.1.1 * m x))
    (hy : Good f g (fun x => x.1.2 * m x))
    (hz : ∀ i : Fin n, Good f g (fun x => x.2 i * m x))
    (u : U n) (a : ℝ) : Good f g (fun x => (u x + a) * m x) := by
  have hl := Good.sum (fun i x => u (unit i) * (x.2 i * m x)) (fun i => (hz i).scale _)
  have hs := (((hx.scale (u ex)).add (hy.scale (u ey))).add hl).add (h.scale a)
  convert hs using 1
  funext x
  rw [expansion u x,add_mul,add_mul,add_mul,Finset.sum_mul]
  simp only [mul_assoc]

/-- Test against all monomials up to a remaining degree bound, with a common
multiplier m. Multiplication by an affine functional costs one degree. -/
def Tests (f g : X n → ℝ) (d : ℕ) (m : X n → ℝ) :=
  ∀ (i j : ℕ) (a : Fin n → ℕ), i+j+(∑ l, a l) ≤ d →
    Good f g (fun x => mono i j a x * m x)

lemma mono_succ (i j : ℕ) (a : Fin n → ℕ) (l : Fin n) (x : X n) :
    mono i j (a + Pi.single l 1) x = x.2 l * mono i j a x := by
  unfold mono
  simp_rw [Pi.add_apply,pow_add,Finset.prod_mul_distrib]
  have eq : (∏ q : Fin n, x.2 q ^ (Pi.single l (1:ℕ) q)) = x.2 l := by
    rw [Finset.prod_eq_single l]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · simp
  rw [eq]; ring

lemma Tests.step (h : Tests f g (d+1) m) (u : U n) (c : ℝ) :
    Tests f g d (fun x => (u x+c)*m x) := by
  intro i j a ha
  have hx : Good f g (fun x => x.1.1*(mono i j a x*m x)) := by
    convert h (i+1) j a (by omega) using 1
    funext x; unfold mono monomial; ring
  have hy : Good f g (fun x => x.1.2*(mono i j a x*m x)) := by
    convert h i (j+1) a (by omega) using 1
    funext x; unfold mono monomial; ring
  have hz (l : Fin n) : Good f g (fun x => x.2 l*(mono i j a x*m x)) := by
    have hz' := h i j (a+Pi.single l 1) (by
      simp [Finset.sum_add_distrib,Pi.single_apply]
      omega)
    simp_rw [mono_succ,mul_assoc] at hz'
    exact hz'
  convert (h i j a (by omega)).linear hx hy hz u c using 1
  funext x; ring

lemma Tests.pow (p : ℕ) (h : Tests f g (d+p) m) (u : U n) (c : ℝ) :
    Tests f g d (fun x => (u x+c)^p*m x) := by
  induction p generalizing d with
  | zero => simpa using h
  | succ p ih =>
    have h' : Tests f g ((d+1)+p) m := by rw [show d+1+p = d+p.succ by omega]; exact h
    simpa only [pow_succ',mul_assoc] using (ih h').step u c

lemma Tests.prod (a : Fin n → ℕ) (S : Finset (Fin n))
    (h : Tests f g (d+∑ i ∈ S, a i) m) (u : Fin n → U n) (c : Fin n → ℝ) :
    Tests f g d (fun x => (∏ i ∈ S, (u i x+c i)^(a i))*m x) := by
  induction S using Finset.induction_on generalizing d with
  | empty => simpa using h
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,←add_assoc] at h
    simp_rw [Finset.prod_insert hi,mul_assoc]
    exact Tests.pow _ (ih h) _ _

def coordX : U n := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ _ _)
def coordY : U n := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ _ _)
def coordZ (i : Fin n) : U n :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ Plane (Y n))

/-- Successive applications of the affine multiplier lemma give all the
monomials pulled back by the change of coordinates. -/
lemma pulled_mono (h : Tests f g k (fun _ => 1)) (A : Motion n)
    (i j : ℕ) (a : Fin n → ℕ) (hij : i+j+(∑ l, a l) ≤ k) :
    Good f g (fun x => mono i j a (A.T x)) := by
  obtain ⟨u,r,hu⟩ := A.fwd coordX
  obtain ⟨v,s,hv⟩ := A.fwd coordY
  choose w t hw using fun l => A.fwd (coordZ l)
  have h' : Tests f g ((0+i)+j+∑ l, a l) (fun _ => 1) :=
    fun l m b hb => h l m b (by omega)
  have ha := Tests.prod a Finset.univ h' w t
  have hb := Tests.pow j ha v s
  have hc := Tests.pow i hb u r
  have hd := hc 0 0 (fun _ => 0) (by simp)
  convert hd using 1
  funext x
  change (coordX (A.T x))^i * (coordY (A.T x))^j * (∏ q, (coordZ q (A.T x))^(a q)) = _
  simp only [hu,hv,hw,mono,monomial,pow_zero,one_mul,mul_one,Finset.prod_const_one,mul_assoc]

end FiniteMomentLaw.Higher
