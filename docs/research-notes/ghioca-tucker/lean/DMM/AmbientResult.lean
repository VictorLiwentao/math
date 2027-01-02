import DMM.TangentCone
import DMM.DiagonalSlopes
import DMM.ObstructionAmbientImage

/-! Orbit closure in the quadric and exclusion of a proper periodic
support. The union starts at time n, not at time zero. -/
noncomputable section
namespace DMM
open Filter Function Topology Complex MvPolynomial TangentCone

theorem positive_orbit_dense {t : ℂ} (ht : BaseFree t) {n : ℕ} (hn : 0 < n) :
    PositiveOrbitDense t n := by
  intro h ho v _ hv
  apply quadric_vanishing h _ v hv
  intro a x y
  have hcts : Continuous (fun r : ℂ => aeval (r • vector (seg I x 1 y 1)) h) := by
    apply continuous_four_eval
    intro i
    simp only [Pi.smul_apply,smul_eq_mul]
    fun_prop
  apply (closure_minimal (s := ({0} : Set ℂ)ᶜ)
    (t := {r | aeval (r • vector (seg I x 1 y 1)) h = 0})
    _ (isClosed_eq hcts continuous_const)) ((dense_compl_singleton (0:ℂ)) a)
  intro r hr
  change r ≠ 0 at hr
  apply dense_by_slopes r h _ x y
  let j (k : ℕ) := n*(k+1)-1
  have step (k : ℕ) : j k + 1 = n*(k+1) := Nat.sub_add_cancel (Nat.mul_pos hn (Nat.succ_pos k))
  apply Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ => (((2-I)^2)/((2+I)^2))^(j k))
  · intro k l e
    have hj : j k = j l := squared_slope_inj e
    have hm : n*(k+1) = n*(l+1) := by rw [← step,← step l,hj]
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hn hm)
  · intro k
    refine ⟨(latRatio I)^[j k],direction (j k),?_,
      (direction_limit _).mono_left nhdsWithin_le_nhds,?_⟩
    · have hh := (lat_cont I_sq (j k)).tendsto
      rw [lat_zero] at hh
      exact hh.mono_left nhdsWithin_le_nhds
    · filter_upwards [outside_eventually ht,(local_chart ht (j k)).filter_mono
        nhdsWithin_le_nhds,away_zero (j k)] with z hl hc hx
      obtain ⟨w,hw,hZ,hq,e⟩ := hl
      refine ⟨hx.1,?_⟩
      rw [substitute,hx.2]
      rw [← e, ← iterate_succ_apply,Nat.succ_eq_add_one,step k,projective_lift ht hw] at hc
      unfold segChart at hc
      obtain ⟨c,ec⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hc.symm
      have hc0 : c ≠ 0 := by
        intro eq
        rw [eq,zero_smul] at ec
        exact seg_chart_ne I _ _ ec.symm
      dsimp only at ec
      rw [← ec,smul_smul]
      exact ho (k+1) (Nat.succ_pos k) w hw hZ hq _ (mul_ne_zero hr hc0)

/-- Theorem 1.1(2), valid on the entire base-free locus. -/
theorem full_periodic_support {t : ℂ} (ht : BaseFree t) {n : ℕ} (hn : 0 < n)
    (Y : Set (P3 ℂ)) (hc : ClosedByForms Y)
    (hy : (projectiveMap t ht)^[n] '' Y = Y) (hz : locus (onCurve t) ⊆ Y) :
    Y = Set.univ := by
  apply periodic_contains_curve ht n Y hc hy hz
  exact fun h he => positive_orbit_dense ht hn h (fun k _ => he k)

theorem rational_periodic_support {n : ℕ} (hn : 0 < n) (Y : Set (P3 ℂ))
    (hc : ClosedByForms Y) (hy : (projectiveMap 0 (basefree_zero ℂ))^[n] '' Y = Y)
    (hz : locus (onCurve 0) ⊆ Y) : Y = Set.univ :=
  full_periodic_support (basefree_zero ℂ) hn Y hc hy hz

theorem quadric_collision {t : ℂ} (ht : BaseFree t) {g : P3 ℂ → P3 ℂ}
    (G : ProjectiveLift g) {n : ℕ} (hn : 0 < n)
    (comm : Function.Commute ((projectiveMap t ht)^[n]) g)
    {a b : ℕ} (hit : g^[a] '' locus (onCurve t) = g^[b] '' locus (onCurve t)) :
    coneIdeal (g^[a] '' quadricSet ℂ) = coneIdeal (g^[b] '' quadricSet ℂ) :=
  collision_ideal ht G hn (positive_orbit_dense ht hn) comm hit

end DMM
