module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.Normed.Lp.PiLp

@[expose] public section
noncomputable section

section
namespace MatrixGeodesic
open Matrix Finset Set
open scoped MatrixOrder
variable {n : Type*} [Fintype n] [DecidableEq n]
abbrev Mat (n : Type*) := Matrix n n ℝ

/-- The affine-invariant midpoint using the positive matrix square root. -/
def midpoint (A B : Mat n) :=
  let S := CFC.sqrt A
  S * CFC.sqrt (S⁻¹ * B * S⁻¹) * S

theorem riccati_midpoint {A M B : Mat n} (ha : A.PosDef) (hm : M.PosDef) (hb : B.PosDef)
    (eq : M*A⁻¹*M=B) : midpoint A B=M := by
  let S := CFC.sqrt A
  have sq : S*S=A := CFC.sqrt_mul_sqrt_self _ ha.posSemidef.nonneg
  have unit : IsUnit S := (CStarAlgebra.isStrictlyPositive_iff_isUnit_sqrt_and_eq_sqrt_mul_sqrt.mp ha.isStrictlyPositive).1
  have u := S.mul_nonsing_inv (S.isUnit_iff_isUnit_det.mp unit)
  have v := S.nonsing_inv_mul (S.isUnit_iff_isUnit_det.mp unit)
  have ih : S⁻¹.IsHermitian := (CFC.sqrt_nonneg A).posSemidef.isHermitian.inv
  have pos (X : Mat n) (hx : X.PosDef) : 0≤S⁻¹*X*S⁻¹ := by
    simpa only [ih.eq] using (hx.posSemidef.conjTranspose_mul_mul_same S⁻¹).nonneg
  have inv : S⁻¹*S⁻¹=A⁻¹ := by rw [←Matrix.mul_inv_rev,sq]
  have rt : CFC.sqrt (S⁻¹*B*S⁻¹)= S⁻¹*M*S⁻¹ := by
    apply (CFC.sqrt_eq_iff _ _ (pos _ hb) (pos _ hm)).mpr
    calc
      _ = S⁻¹*(M*(S⁻¹*S⁻¹)*M)*S⁻¹ := by simp [Matrix.mul_assoc]
      _ = _ := by rw [inv,eq]
  change S * CFC.sqrt _ * S=M
  rw [rt]
  calc
    _ = (S*S⁻¹)*M*(S⁻¹*S) := by simp [Matrix.mul_assoc]
    _ = _ := by rw [u,v,one_mul,mul_one]

def powerSum (p : ℝ) (x : n→ℝ) := ∑ i, |x i|^p

def euclidSphere (n : Type*) [Fintype n] : Set (n→ℝ) := {v | ∑ i,v i^2=1}

/-- The induced functional in the question, including the actual positive
square root and Euclidean unit sphere. -/
def induced (p : ℝ) (A : Mat n) :=
  sSup ((fun v => (powerSum p (CFC.sqrt A *ᵥ v))^(1/p)) '' euclidSphere n)

theorem sqrt_dot {A : Mat n} (hA : A.PosDef) (w : n→ℝ) :
    (CFC.sqrt A *ᵥ w) ⬝ᵥ (CFC.sqrt A *ᵥ w)=w ⬝ᵥ (A *ᵥ w) := by
  have sym : (CFC.sqrt A)ᵀ=CFC.sqrt A := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (CFC.sqrt_nonneg A).posSemidef.isHermitian.eq
  conv_rhs => rw [←CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg,←Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose,sym]

theorem projection_bound {A : Mat n} (hA : A.PosDef) (w v : n→ℝ) (hv : v∈euclidSphere n) :
    (w ⬝ᵥ (CFC.sqrt A *ᵥ v))^2 ≤ w ⬝ᵥ (A *ᵥ w) := by
  have sym : (CFC.sqrt A)ᵀ=CFC.sqrt A := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (CFC.sqrt_nonneg A).posSemidef.isHermitian.eq
  rw [Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose,sym]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (CFC.sqrt A *ᵥ w) v
  rw [show ∑ i,v i^2=1 from hv,mul_one] at cs
  simpa [dotProduct,pow_two] using cs.trans_eq (by simpa [dotProduct,pow_two] using sqrt_dot hA w)

end MatrixGeodesic
end

section
namespace MatrixGeodesic
open Matrix Finset Set
open scoped MatrixOrder
variable {n : Type*} [Fintype n] [DecidableEq n]

def quadratic (A : Mat n) (w : n→ℝ) := w ⬝ᵥ (A *ᵥ w)

theorem quadratic_congruence (Q H : Mat n) (w : n→ℝ) :
    quadratic (Q*H*Qᵀ) w = quadratic H (Qᵀ*ᵥ w) := by
  simp only [quadratic,←Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec w Q,←Matrix.mulVec_transpose]

theorem diag_quad (d y : n→ℝ) : quadratic (diagonal d) y = ∑ i,y i^2*d i := by
  simp only [quadratic,Matrix.mulVec_diagonal,dotProduct]
  apply Finset.sum_congr rfl
  intros
  ring

theorem normalized_jensen (z d : n→ℝ) (hn : ∀ i,0≤z i) (hd : ∀ i,0≤d i)
    (hs : 0<∑ i,z i) {t : ℝ} (ht : 0≤t) (ht' : t≤1) :
    (∑ i,z i*(d i)^t) ≤ (∑ i,z i)^(1-t) * (∑ i,z i*d i)^t := by
  let s := ∑ i,z i
  have h := (Real.concaveOn_rpow ht ht').le_map_sum (t:=Finset.univ)
    (w:=fun i => z i/s) (p:=d) (fun i _ => div_nonneg (hn i) hs.le)
    (by rw [←Finset.sum_div];exact div_self hs.ne') (fun i _ => hd i)
  simp only [smul_eq_mul,div_mul_eq_mul_div,←Finset.sum_div] at h
  rw [Real.div_rpow (Finset.sum_nonneg fun i _ => mul_nonneg (hn i) (hd i)) hs.le,
      div_le_div_iff₀ hs (Real.rpow_pos_of_pos hs _)] at h
  change _ ≤ s^(1-t)* _
  rw [Real.rpow_sub hs,Real.rpow_one,div_mul_eq_mul_div,le_div_iff₀ (Real.rpow_pos_of_pos hs _)]
  linarith only [h]

theorem spectral_jensen {D : Mat n} (hD : D.PosDef) (w : n→ℝ) {t : ℝ} (ht : 0≤t) (ht' : t≤1) :
    quadratic (D^t) w ≤ (quadratic 1 w)^(1-t)*(quadratic D w)^t := by
  let U : Mat n := hD.isHermitian.eigenvectorUnitary
  let y := Uᵀ*ᵥ w
  let d := hD.isHermitian.eigenvalues
  have tr : Uᵀ=(star hD.isHermitian.eigenvectorUnitary : Mat n) := by
    rw [←Matrix.conjTranspose_eq_transpose_of_trivial]
    rfl
  have res : quadratic D w=∑ i,y i^2*d i := by
    conv_lhs => rw [hD.isHermitian.spectral_theorem,Unitary.conjStarAlgAut_apply,←tr]
    exact (quadratic_congruence U _ w).trans (diag_quad d y)
  have pow : quadratic (D^t) w=∑ i,y i^2*(d i)^t := by
    rw [CFC.rpow_eq_cfc_real hD.posSemidef.nonneg,hD.isHermitian.cfc_eq,Matrix.IsHermitian.cfc,
      Unitary.conjStarAlgAut_apply,←tr]
    exact (quadratic_congruence U _ w).trans (diag_quad (fun i => (d i)^t) y)
  have id : quadratic 1 w=∑ i,y i^2 := by
    have eq : U*1*Uᵀ=1 := by rw [mul_one,tr]; exact Unitary.coe_mul_star_self _
    rw [←eq,quadratic_congruence]
    simp [quadratic,y,dotProduct,pow_two]
  rw [pow,id,res]
  by_cases e : (∑ i,y i^2)=0
  · have zero (i : n) : y i=0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (y i))).mp e i (Finset.mem_univ _)
      simpa using this
    simp [zero]
    positivity
  · exact normalized_jensen (fun i => y i^2) d (fun _ => sq_nonneg _) (fun i => (hD.eigenvalues_pos i).le)
      (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm e)) ht ht'

def geodesic (A B : Mat n) (t : ℝ) :=
  let S := CFC.sqrt A
  S*(S⁻¹*B*S⁻¹)^t*S

theorem geodesic_quadratic {A B : Mat n} (hA : A.PosDef) (hB : B.PosDef) {t : ℝ} (ht : 0≤t) (ht' : t≤1) (w : n→ℝ) :
    quadratic (geodesic A B t) w≤(quadratic A w)^(1-t)*(quadratic B w)^t := by
  let S := CFC.sqrt A
  let D := S⁻¹*B*S⁻¹
  have sym : Sᵀ=S := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (CFC.sqrt_nonneg A).posSemidef.isHermitian.eq
  have unit : IsUnit S := (CStarAlgebra.isStrictlyPositive_iff_isUnit_sqrt_and_eq_sqrt_mul_sqrt.mp hA.isStrictlyPositive).1
  have u := S.mul_nonsing_inv (S.isUnit_iff_isUnit_det.mp unit)
  have v := S.nonsing_inv_mul (S.isUnit_iff_isUnit_det.mp unit)
  have ih : S⁻¹.IsHermitian := (CFC.sqrt_nonneg A).posSemidef.isHermitian.inv
  have ip : IsUnit S⁻¹ := S.isUnit_nonsing_inv_iff.mpr unit
  have hd : D.PosDef := by
    simpa only [D,ih.eq] using hB.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit ip)
  have cong (H : Mat n) : quadratic (S*H*S) w = quadratic H (S*ᵥ w) := by simpa [sym] using quadratic_congruence S H w
  have ca : S*1*S=A := by rw [mul_one];exact CFC.sqrt_mul_sqrt_self _ hA.posSemidef.nonneg
  have cb : S*D*S=B := by
    change S*(S⁻¹*B*S⁻¹)*S=B
    calc
      _=(S*S⁻¹)*B*(S⁻¹*S) := by simp [mul_assoc]
      _=_ := by rw [u,v,one_mul,mul_one]
  change quadratic (S*D^t*S) w ≤ _
  rw [cong,←ca,←cb,cong,cong]
  exact spectral_jensen hd _ ht ht'

end MatrixGeodesic
end

section
namespace MatrixGeodesic
open Matrix Finset Set
open scoped MatrixOrder
variable {n E : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem sphere_nonempty : (euclidSphere n).Nonempty := by
  classical
  let i : n := Classical.choice inferInstance
  exact ⟨Pi.single i 1,by simp [euclidSphere,Pi.single_apply,ite_pow]⟩

theorem coordinates (v : n→ℝ) : v=∑ i,v i • Pi.single i (1:ℝ) := by
  ext j
  simp [Finset.sum_apply,Pi.single_apply]

def normInduced (T : (n→ℝ)→ₗ[ℝ] E) (A : Mat n) :=
  sSup ((fun v => ‖T (CFC.sqrt A *ᵥ v)‖) '' euclidSphere n)

theorem normInduced_bdd (T : (n→ℝ)→ₗ[ℝ] E) (A : Mat n) :
    BddAbove ((fun v => ‖T (CFC.sqrt A *ᵥ v)‖) '' euclidSphere n) := by
  let S := CFC.sqrt A
  refine ⟨∑ i,‖T (S*ᵥ Pi.single i 1)‖,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  have vi (i : n) : |v i|≤1 := by
    have a := Finset.single_le_sum (f:=fun j => (v j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [show ∑ j,v j^2=1 from hv] at a
    exact abs_le_of_sq_le_sq (by simpa using a) zero_le_one
  have eq : T (S*ᵥ v)=∑ i,v i • T (S*ᵥ Pi.single i 1) := by
    conv_lhs => rw [coordinates v,Matrix.mulVec_sum,map_sum]
    simp [Matrix.mulVec_smul]
  change ‖T (S*ᵥ v)‖ ≤ _
  rw [eq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (vi _) (norm_nonneg _)).trans_eq (one_mul _)

theorem normInduced_le (T : (n→ℝ)→ₗ[ℝ] E) (A : Mat n) {v : n→ℝ} (hv : v∈euclidSphere n) :
    ‖T (CFC.sqrt A *ᵥ v)‖ ≤ normInduced T A := le_csSup (normInduced_bdd T A) ⟨v,hv,rfl⟩

theorem normInduced_nonneg (T : (n→ℝ)→ₗ[ℝ] E) (A : Mat n) : 0≤normInduced T A := by
  obtain ⟨v,hv⟩ := sphere_nonempty (n:=n)
  exact (norm_nonneg _).trans (normInduced_le T A hv)

def dualCoords (T : (n→ℝ)→ₗ[ℝ] E) (g : StrongDual ℝ E) (i : n) := g (T (Pi.single i 1))

theorem dual_apply (T : (n→ℝ)→ₗ[ℝ] E) (g : StrongDual ℝ E) (y : n→ℝ) :
    g (T y) = dualCoords T g ⬝ᵥ y := by
  conv_lhs => rw [coordinates y]
  simp [dualCoords,dotProduct,mul_comm]

theorem dual_quad_bound (T : (n→ℝ)→ₗ[ℝ] E) (g : StrongDual ℝ E) (hg : ‖g‖≤1)
    {A : Mat n} (hA : A.PosDef) : quadratic A (dualCoords T g) ≤ normInduced T A ^ 2 := by
  let w := dualCoords T g
  let S := CFC.sqrt A
  let u := S*ᵥ w
  let z := Real.sqrt (quadratic A w)
  have q : ∑ i,u i^2=quadratic A w := by simpa [u,S,dotProduct,pow_two,quadratic] using sqrt_dot hA w
  have nn : 0≤quadratic A w := q ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  have zz : z^2=quadratic A w := Real.sq_sqrt nn
  by_cases hz : z=0
  · change quadratic A w ≤ _
    rw [←zz,hz]
    exact (by simpa using sq_nonneg (normInduced T A))
  have zp : 0<z := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz)
  let v (i : n) := u i/z
  have hv : v∈euclidSphere n := by
    change ∑ i,(u i/z)^2=1
    simp only [div_pow,←Finset.sum_div,q,←zz,div_self (pow_ne_zero _ hz)]
  have sym : Sᵀ=S := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (CFC.sqrt_nonneg A).posSemidef.isHermitian.eq
  have lin : g (T (S*ᵥ v))=z := by
    rw [dual_apply,Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose,sym]
    change ∑ i,u i*(u i/z)=z
    simp only [←mul_div_assoc,←pow_two,←Finset.sum_div]
    rw [q,←zz,pow_two,mul_div_cancel_right₀ _ hz]
  have h := g.le_opNorm (T (S*ᵥ v))
  rw [lin,Real.norm_eq_abs,abs_of_pos zp] at h
  have zn := (h.trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _))).trans_eq (one_mul _)
  have hna := zn.trans (normInduced_le T A hv)
  change quadratic A w ≤ _
  rw [←zz]
  exact pow_le_pow_left₀ zp.le hna 2

theorem geodesic_positive {A B : Mat n} (hA : A.PosDef) (hB : B.PosDef) (t : ℝ) :
    (geodesic A B t).PosDef := by
  let S := CFC.sqrt A
  have sp := (CStarAlgebra.isStrictlyPositive_iff_isStrictlyPositive_sqrt_and_eq_sqrt_mul_sqrt.mp hA.isStrictlyPositive).1
  have si : IsUnit S⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr sp.isUnit
  have sh : S.IsHermitian := sp.posDef.isHermitian
  have ih := sh.inv
  have pd : (S⁻¹*B*S⁻¹).PosDef := by
    simpa only [ih.eq] using hB.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit si)
  have po := IsStrictlyPositive.rpow (S⁻¹*B*S⁻¹) t pd.isStrictlyPositive
  change (S*(S⁻¹*B*S⁻¹)^t*S).PosDef
  simpa only [sh.eq] using po.posDef.conjTranspose_mul_mul_same (B:=S) (Matrix.mulVec_injective_of_isUnit sp.isUnit)

theorem norm_logconvex (T : (n→ℝ)→ₗ[ℝ] E) {A B : Mat n} (hA : A.PosDef) (hB : B.PosDef)
    {t : ℝ} (ht : 0≤t) (ht' : t≤1) :
    normInduced T (geodesic A B t) ≤ (normInduced T A)^(1-t)*(normInduced T B)^t := by
  classical
  let G := geodesic A B t
  have hg := geodesic_positive hA hB t
  apply csSup_le (sphere_nonempty.image _)
  rintro _ ⟨v,hv,rfl⟩
  let x := T (CFC.sqrt G *ᵥ v)
  obtain ⟨g,gn,gv⟩ := exists_dual_vector'' ℝ x
  let w := dualCoords T g
  have pr := projection_bound hg w v hv
  change (w ⬝ᵥ (CFC.sqrt G *ᵥ v))^2≤quadratic G w at pr
  rw [show w ⬝ᵥ (CFC.sqrt G *ᵥ v)=‖x‖ from (dual_apply _ _ _).symm.trans gv] at pr
  have qa (D : Mat n) (hd : D.PosDef) : 0≤quadratic D w := by
    simpa [quadratic,star_trivial] using hd.posSemidef.dotProduct_mulVec_nonneg w
  have a := dual_quad_bound T g gn hA
  have b := dual_quad_bound T g gn hB
  have c := (pr.trans (geodesic_quadratic hA hB ht ht' w)).trans
    (mul_le_mul (Real.rpow_le_rpow (qa _ hA) a (sub_nonneg.mpr ht'))
      (Real.rpow_le_rpow (qa _ hB) b ht) (Real.rpow_nonneg (qa _ hB) _) (Real.rpow_nonneg (sq_nonneg _) _))
  have half (u e : ℝ) (hu : 0≤u) : (u^2)^e=(u^e)^2 := by
    rw [←Real.rpow_natCast_mul hu,←Real.rpow_mul_natCast hu,mul_comm]
  rw [half _ _ (normInduced_nonneg T A),half _ _ (normInduced_nonneg T B),←mul_pow] at c
  exact le_of_sq_le_sq c (mul_nonneg (Real.rpow_nonneg (normInduced_nonneg _ _) _) (Real.rpow_nonneg (normInduced_nonneg _ _) _))

end MatrixGeodesic
end

section
namespace MatrixGeodesic
open Matrix Finset Set
open scoped MatrixOrder ENNReal
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- Finite exponents in the norm range, evaluated with the same induced
functional used in the small-exponent counterexample. -/
theorem norm_range {p : ℝ} (hp : 1≤p) {A B : Mat n} (hA : A.PosDef) (hB : B.PosDef)
    {t : ℝ} (ht : 0≤t) (ht' : t≤1) :
    induced p (geodesic A B t) ≤ (induced p A)^(1-t)*(induced p B)^t := by
  let q := ENNReal.ofReal p
  have hpos : 0<p := zero_lt_one.trans_le hp
  have eq : q.toReal=p := ENNReal.toReal_ofReal hpos.le
  letI : Fact (1≤q) := ⟨by change (1:ℝ≥0∞)≤ENNReal.ofReal p;simpa using ENNReal.ofReal_le_ofReal hp⟩
  let T : (n→ℝ)→ₗ[ℝ] PiLp q (fun _ : n => ℝ) := (WithLp.linearEquiv q ℝ (n→ℝ)).symm.toLinearMap
  have matchNorm (D : Mat n) : normInduced T D=induced p D := by
    unfold normInduced induced
    congr 1
    apply Set.image_congr
    intro v _
    rw [PiLp.norm_eq_sum (eq.symm ▸ hpos)]
    simp [eq,T,powerSum,Real.norm_eq_abs]
  simpa only [matchNorm] using norm_logconvex T hA hB ht ht'

/-- At infinity the target carries the supremum norm on real coordinate vectors. -/
def inducedInfinity (A : Mat n) := normInduced (LinearMap.id (R:=ℝ) (M:=n→ℝ)) A

theorem infinity_range {A B : Mat n} (hA : A.PosDef) (hB : B.PosDef) {t : ℝ} (ht : 0≤t) (ht' : t≤1) :
    inducedInfinity (geodesic A B t) ≤ (inducedInfinity A)^(1-t)*(inducedInfinity B)^t :=
  norm_logconvex _ hA hB ht ht'

end MatrixGeodesic
end

section
namespace MatrixGeodesic
open Finset Matrix
open scoped MatrixOrder

/-! These rational matrices use the common orthogonal axes (1,1,1),
(1,-1,0) and (1,1,-2). The endpoints are exchanged by swapping the first
two coordinates. Their midpoint has row sums three. -/

def upperMatrix : Mat (Fin 3) := !![146017/44800, -4991/6400, 2441/2240; -4991/6400, 16231/6400, 233/320; 2441/2240, 233/320, 677/560]

theorem upperMatrix_positive : upperMatrix.PosDef := by
  let F : Mat (Fin 3) := !![1, 0, 0; -34937/146017, 1, 0; 48820/146017, 2971/7059, 1]
  let d : Fin 3→ℝ := ![146017/44800, 1715337/730085, 1008/2353]
  have hd : (diagonal d).PosDef := Matrix.PosDef.diagonal fun i => by fin_cases i <;> norm_num [d]
  have hf : IsUnit F := F.isUnit_iff_isUnit_det.mpr (by norm_num [F,Matrix.det_fin_three])
  have eq : upperMatrix=F*diagonal d*Fᴴ := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [F,d,upperMatrix,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.conjTranspose_apply,Matrix.diagonal,Matrix.vecHead,Matrix.vecTail]
  rw [eq]
  exact hd.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit hf)

def centerMatrix : Mat (Fin 3) := !![1149/400, -309/400, 9/10; -309/400, 1149/400, 9/10; 9/10, 9/10, 6/5]

theorem centerMatrix_positive : centerMatrix.PosDef := by
  let F : Mat (Fin 3) := !![1, 0, 0; -103/383, 1, 0; 120/383, 3/7, 1]
  let d : Fin 3→ℝ := ![1149/400, 5103/1915, 3/7]
  have hd : (diagonal d).PosDef := Matrix.PosDef.diagonal fun i => by fin_cases i <;> norm_num [d]
  have hf : IsUnit F := F.isUnit_iff_isUnit_det.mpr (by norm_num [F,Matrix.det_fin_three])
  have eq : centerMatrix=F*diagonal d*Fᴴ := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [F,d,centerMatrix,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.conjTranspose_apply,Matrix.diagonal,Matrix.vecHead,Matrix.vecTail]
  rw [eq]
  exact hd.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit hf)

def lowerMatrix : Mat (Fin 3) := !![16231/6400, -4991/6400, 233/320; -4991/6400, 146017/44800, 2441/2240; 233/320, 2441/2240, 677/560]

theorem lowerMatrix_positive : lowerMatrix.PosDef := by
  let F : Mat (Fin 3) := !![1, 0, 0; -4991/16231, 1, 0; 4660/16231, 3071/7059, 1]
  let d : Fin 3→ℝ := ![16231/6400, 1715337/568085, 1008/2353]
  have hd : (diagonal d).PosDef := Matrix.PosDef.diagonal fun i => by fin_cases i <;> norm_num [d]
  have hf : IsUnit F := F.isUnit_iff_isUnit_det.mpr (by norm_num [F,Matrix.det_fin_three])
  have eq : lowerMatrix=F*diagonal d*Fᴴ := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [F,d,lowerMatrix,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.conjTranspose_apply,Matrix.diagonal,Matrix.vecHead,Matrix.vecTail]
  rw [eq]
  exact hd.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit hf)

theorem certified_midpoint : midpoint upperMatrix lowerMatrix=centerMatrix := by
  let I : Mat (Fin 3) := !![63113/81648, 43213/81648, -3071/3024; 43213/81648, 68513/81648, -2971/3024; -3071/3024, -2971/3024, 2353/1008]
  have hi : upperMatrix*I=1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [I,upperMatrix,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]
  have ei : upperMatrix⁻¹=I := by
    calc
      _ = upperMatrix⁻¹*(upperMatrix*I) := by rw [hi,mul_one]
      _ = _ := by rw [←mul_assoc,Matrix.nonsing_inv_mul _ (upperMatrix.isUnit_iff_isUnit_det.mp upperMatrix_positive.isUnit),one_mul]
  apply riccati_midpoint upperMatrix_positive centerMatrix_positive lowerMatrix_positive
  rw [ei]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [I,upperMatrix,lowerMatrix,centerMatrix,Matrix.mul_apply,Fin.sum_univ_succ]

theorem center_rows : centerMatrix *ᵥ (fun _ => 1) = (fun _ => 3) := by
  funext i
  fin_cases i <;> norm_num [centerMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]

def endpoint (side : Bool) := if side then upperMatrix else lowerMatrix
def baseWeight (side : Bool) : Fin 3→ℝ :=
  if side then ![250/247,247/250,1] else ![247/250,250/247,1]
def signedWeight (side : Bool) (signs : Fin 3→Bool) (i : Fin 3) : ℝ :=
  (if signs i then -1 else 1) / (baseWeight side i)^7

theorem endpoint_positive (side : Bool) : (endpoint side).PosDef := by
  cases side <;> simp [endpoint,upperMatrix_positive,lowerMatrix_positive]

theorem rational_bound (side : Bool) (signs : Fin 3→Bool) :
    let w := signedWeight side signs
    w ⬝ᵥ (endpoint side *ᵥ w) ≤ (3-23/20000:ℝ)^2 := by
  cases side <;> cases h₀ : signs 0 <;> cases h₁ : signs 1 <;> cases h₂ : signs 2 <;>
    norm_num [signedWeight,endpoint,baseWeight,upperMatrix,lowerMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,h₀,h₁,h₂]

end MatrixGeodesic
end

section
namespace MatrixGeodesic
open Matrix Finset Set
open scoped MatrixOrder

theorem eighth_root_tangent {x d : ℝ} (hx : 0≤x) (hd : 0<d) :
    8*x^(1/8:ℝ) ≤ x/d^7+7*d := by
  let z := x^(1/8:ℝ)
  have hz : 0≤z := Real.rpow_nonneg hx _
  have zz : z^8=x := by
    dsimp [z]
    rw [←Real.rpow_mul_natCast hx]
    norm_num
  have rem : 0≤(z-d)^2*(z^6+2*z^5*d+3*z^4*d^2+4*z^3*d^3+5*z^2*d^4+6*z*d^5+7*d^6) := by positivity
  change 8*z ≤ _
  rw [←zz]
  field_simp
  nlinarith only [rem]

theorem endpoint_eighth (side : Bool) {v : Fin 3→ℝ} (hv : v∈euclidSphere (Fin 3)) :
    powerSum (1/8) (CFC.sqrt (endpoint side) *ᵥ v) ≤ 3-1/1000000 := by
  let x := CFC.sqrt (endpoint side) *ᵥ v
  let d := baseWeight side
  have hd (i : Fin 3) : 0<d i := by cases side <;> fin_cases i <;> norm_num [d,baseWeight]
  let signs (i : Fin 3) := decide (x i<0)
  let w := signedWeight side signs
  have row (i : Fin 3) : w i*x i=|x i|/(d i)^7 := by
    by_cases neg : x i<0 <;> simp [w,signedWeight,signs,d,neg,abs_of_neg,abs_of_nonneg,le_of_not_gt,mul_div_assoc,div_mul_eq_mul_div] <;> grind
  have l1 : ∑ i,|x i|/(d i)^7≤3-23/20000 := by
    have pr := (projection_bound (endpoint_positive side) w v hv).trans (rational_bound side signs)
    change (∑ i,w i*x i)^2 ≤ _ at pr
    simp_rw [row] at pr
    nlinarith only [pr,sq_nonneg ((∑ i,|x i|/(d i)^7) - (3-23/20000))]
  have tan := Finset.sum_le_sum (s:=univ) fun (i : Fin 3) _ => eighth_root_tangent (abs_nonneg (x i)) (hd i)
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum] at tan
  have ds : ∑ i,d i=250/247+247/250+1 := by cases side <;> norm_num [d,baseWeight,Fin.sum_univ_succ]
  rw [ds] at tan
  change ∑ i,|x i|^(1/8:ℝ) ≤ _
  linarith

theorem endpoint_power {p : ℝ} (hp : 0<p) (hsmall : p≤1/8) (side : Bool)
    {v : Fin 3→ℝ} (hv : v∈euclidSphere (Fin 3)) :
    powerSum p (CFC.sqrt (endpoint side) *ᵥ v) ≤ 3*((3-1/1000000)/3:ℝ)^(8*p) := by
  let x := CFC.sqrt (endpoint side) *ᵥ v
  let z (i : Fin 3) := |x i|^(1/8:ℝ)
  have j := (Real.concaveOn_rpow (show 0≤8*p by positivity) (by linarith : 8*p≤1)).le_map_sum
    (t:=Finset.univ) (w:=fun _ : Fin 3 => (1/3:ℝ)) (p:=z) (by intros;norm_num)
    (by norm_num) (fun i _ => Real.rpow_nonneg (abs_nonneg _) _)
  simp only [smul_eq_mul,←Finset.mul_sum] at j
  have rr (i : Fin 3) : (z i)^(8*p)=|x i|^p := by
    dsimp [z]
    rw [←Real.rpow_mul (abs_nonneg _)]
    congr 1
    ring
  simp_rw [rr] at j
  have u := endpoint_eighth side hv
  change ∑ i,z i ≤ _ at u
  have mono := Real.rpow_le_rpow (show 0≤(1/3:ℝ)*∑ i,z i by positivity)
    (show (1/3:ℝ)*∑ i,z i≤(3-1/1000000)/3 by linarith) (show 0≤8*p by positivity)
  change ∑ i,|x i|^p ≤ _
  linarith only [j,mono]

theorem induced_bdd {n : Type*} [Fintype n] [DecidableEq n] {A : Mat n} (hA : A.PosDef) {p : ℝ} (hp : 0<p) :
    BddAbove ((fun v => (powerSum p (CFC.sqrt A *ᵥ v))^(1/p)) '' euclidSphere n) := by
  let w (i : n) : n→ℝ := Pi.single i 1
  let M (i : n) := Real.sqrt (w i ⬝ᵥ (A *ᵥ w i))
  refine ⟨(∑ i,(M i)^p)^(1/p),?_⟩
  rintro _ ⟨v,hv,rfl⟩
  apply Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _ (by positivity)
  apply Finset.sum_le_sum
  intro i _
  apply Real.rpow_le_rpow (abs_nonneg _) _ hp.le
  have b := projection_bound hA (w i) v hv
  apply Real.le_sqrt_of_sq_le
  simpa [w,sq_abs,single_dotProduct] using b

theorem center_lower {p : ℝ} (hp : 0<p) : (3:ℝ)^(1/p)≤ induced p centerMatrix := by
  let u : Fin 3→ℝ := fun _ => 1
  let v := (1/3:ℝ) • (CFC.sqrt centerMatrix *ᵥ u)
  have vv : v∈euclidSphere (Fin 3) := by
    have eq := sqrt_dot centerMatrix_positive u
    rw [show centerMatrix *ᵥ u = _ from center_rows] at eq
    change ∑ i,(_*_) = _ at eq
    have norm : ∑ i,(CFC.sqrt centerMatrix *ᵥ u) i^2=9 := by
      norm_num [u,dotProduct,pow_two] at eq ⊢
      exact eq
    change ∑ i, v i^2=1
    simp only [v,Pi.smul_apply,smul_eq_mul,mul_pow,←Finset.mul_sum,norm]
    norm_num
  have image : CFC.sqrt centerMatrix *ᵥ v=u := by
    dsimp [v]
    rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,CFC.sqrt_mul_sqrt_self _ centerMatrix_positive.posSemidef.nonneg,
      show centerMatrix *ᵥ u = _ from center_rows]
    ext
    norm_num [u]
  apply le_csSup (induced_bdd centerMatrix_positive hp)
  exact ⟨v,vv,by simp [image,powerSum,u]⟩

theorem endpoint_strict {p : ℝ} (hp : 0<p) (hsmall : p≤1/8) (side : Bool) :
    induced p (endpoint side)<(3:ℝ)^(1/p) := by
  let B := 3*((3-1/1000000)/3:ℝ)^(8*p)
  have ub : induced p (endpoint side) ≤ B^(1/p) := by
    apply csSup_le
    · refine ⟨_,(Pi.single 0 1 : Fin 3→ℝ),?_,rfl⟩
      change ∑ i : Fin 3,((Pi.single 0 1 : Fin 3→ℝ) i)^2=1
      norm_num [Fin.sum_univ_succ,Pi.single_apply]
    · rintro _ ⟨v,hv,rfl⟩
      exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) (endpoint_power hp hsmall side hv) (by positivity)
  apply ub.trans_lt
  apply Real.rpow_lt_rpow (by dsimp [B];positivity) _ (by positivity)
  have sm := Real.rpow_lt_one (show 0≤((3-1/1000000)/3:ℝ) by norm_num) (by norm_num) (show 0<8*p by positivity)
  dsimp [B]
  linarith

/-- A fixed rational, three-dimensional, positive-definite geodesic fails
the midpoint quasiconvexity inequality simultaneously for all 0 < p ≤ 1/8. -/
theorem small_exponents {p : ℝ} (hp : 0<p) (hsmall : p≤1/8) :
    upperMatrix.PosDef ∧ lowerMatrix.PosDef ∧
    max (induced p upperMatrix) (induced p lowerMatrix) < induced p (midpoint upperMatrix lowerMatrix) := by
  refine ⟨upperMatrix_positive,lowerMatrix_positive,?_⟩
  rw [certified_midpoint]
  exact max_lt ((endpoint_strict hp hsmall true).trans_le (center_lower hp))
    ((endpoint_strict hp hsmall false).trans_le (center_lower hp))
end MatrixGeodesic
end
