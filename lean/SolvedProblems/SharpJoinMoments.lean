module

public import SolvedProblems.SharpJoinBody

/-! Marginal moments and normalization of the cubical join. -/

@[expose] public section
noncomputable section
namespace IsotropicRadius.Join
open MeasureTheory Real Set Cubical Power RadiusSections
open scoped Pointwise RealInnerProductSpace
variable {d m : ℕ} {p q : ℝ}

theorem moment_pos (d : ℕ) (hm : 0<m) : 0 < moment m d := by
  induction d with
  | zero =>
    have h := gamma_eval 0
    simp only [gammaTerm,pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one] at h
    simp [moment,beta,h]
  | succ d ih =>
    rw [recurrence hm d]
    positivity

theorem cube_pos (d : ℕ) : 0<volume.real (cube d) := by
  have h := cube_weight (d:=d) (fun _ => 1)
  simp only [setIntegral_const,smul_eq_mul,mul_one,one_mul,cube_mass] at h
  apply pos_of_mul_pos_left (b:=((2*radius)⁻¹)^d) _ (by positivity [radius_pos])
  rw [h]
  exact one_pos

theorem marginal (hm : 0<m) (hq : 0<q) (hp : 0<p)
    (g : (Fin d → ℝ) → ℝ) (k : ℕ) (cg : Continuous g) (ng : ∀ x, 0≤g x)
    (hk : ∀ (r : ℝ), 0<r → ∀ x, g (r • x)=r^k*g x) :
    (∫ z in body d m q p, g z.1.ofLp) =
      (p^m*volume.real (cube m)) * (moment m (d+k)*((∫ x in cube d,g x)*q^(d+k))) := by
  obtain ⟨h,e⟩ := weight_moment hm hq g k cg ng hk
  have A := (projection_integral (compact_body d m hq hp)
    (g:=fun x : Space d => g x.ofLp) (cg.comp (by fun_prop))).2
  rw [← A,← e,← (transfer _ h).2,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [fiber_formula hm hp]
  ring

theorem volume_body (d : ℕ) (hm : 0<m) (hq : 0<q) (hp : 0<p) :
    volume.real (body d m q p) =
      (p^m*volume.real (cube m)) * (moment m d*(volume.real (cube d)*q^d)) := by
  simpa only [setIntegral_const,smul_eq_mul,mul_one,Nat.add_zero] using
    marginal (d:=d) hm hq hp (fun _=>1) 0 continuous_const (fun _=>one_pos.le) (by simp)

theorem cube_int (v : Space d) :
    (∫ x in cube d,(direction v x)^2) = volume.real (cube d)*‖v‖^2 := by
  have h := cube_weight (d:=d) (fun _ => 1)
  simp only [setIntegral_const,smul_eq_mul,mul_one,one_mul,cube_mass] at h
  have e := cube_weight (fun x => (direction v x)^2)
  rw [cube_direction] at e
  apply mul_right_cancel₀ (show ((2*radius)⁻¹)^d≠0 by positivity [radius_pos])
  rw [e,mul_right_comm,h,one_mul]

theorem first_square (hm : 0<m) (hq : 0<q) (hp : 0<p) (v : Space d) :
    (∫ z in body d m q p,(direction v z.1.ofLp)^2) =
      volume.real (body d m q p) * (q*a d m)^2 * ‖v‖^2 := by
  have h (r : ℝ) (_ : 0<r) (x : Fin d → ℝ) : (direction v (r • x))^2=r^2*(direction v x)^2 := by
    simp only [direction,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,mul_pow]
  rw [marginal hm hq hp (fun x => (direction v x)^2) 2 (by unfold direction; fun_prop)
    (fun _ => sq_nonneg _) h,moment_sq d hm,cube_int,volume_body d hm hq hp,pow_add]
  ring

theorem swap_set (d m : ℕ) (q p : ℝ) : Prod.swap ⁻¹' body m d p q = body d m q p := by
  ext z
  simp [body,add_comm]

theorem second_square (hd : 0<d) (hq : 0<q) (hp : 0<p) (v : Space m) :
    (∫ z in body d m q p,(direction v z.2.ofLp)^2) =
      volume.real (body d m q p) * (p*a m d)^2 * ‖v‖^2 := by
  have sw : MeasurePreserving (Prod.swap : Space d × Space m → Space m × Space d) volume volume :=
    Measure.measurePreserving_swap
  have H := sw.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding
    (fun z => (direction v z.1.ofLp)^2) (body m d p q)
  have V := sw.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding
    (fun _ => (1:ℝ)) (body m d p q)
  simp only [swap_set,setIntegral_const,smul_eq_mul,mul_one] at V
  rw [swap_set,first_square hd hp hq,← V] at H
  exact H

theorem choose_scale (hd : 0<d) (hm : 0<m) :
    ∃ L : ℝ, 0<L ∧ volume.real (body d m (L/a d m) (L/a m d))=1 := by
  have X := (a_mem d hm).1
  have Y := (a_mem m hd).1
  let C := ((1/a m d)^m*volume.real (cube m)) * (moment m d*(volume.real (cube d)*(1/a d m)^d))
  have hc : 0<C := by
    unfold C
    positivity [cube_pos d,cube_pos m,moment_pos d hm]
  let L := (C⁻¹)^(1/((m+d:ℕ):ℝ))
  have hl : 0<L := Real.rpow_pos_of_pos (by positivity) _
  have E : L^(m+d) = C⁻¹ := by
    unfold L
    rw [← Real.rpow_mul_natCast (by positivity),one_div,mul_comm,
      mul_inv_cancel₀ (by positivity),Real.rpow_one]
  refine ⟨L,hl,?_⟩
  rw [volume_body d hm (div_pos hl X) (div_pos hl Y)]
  calc
    _ = L^(m+d)*C := by
      unfold C
      rw [pow_add]
      simp only [div_pow]
      ring
    _ = 1 := by rw [E,inv_mul_cancel₀ hc.ne']

end IsotropicRadius.Join
