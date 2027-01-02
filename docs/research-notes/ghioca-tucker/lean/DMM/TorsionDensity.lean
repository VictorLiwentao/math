import DMM.TorsionComponent
import DMM.TorsionPrimes

/-! Polynomial tests for projective Zariski density in the residual curve,
including the geometric generic fiber. No smoothness assumption is needed. -/
noncomputable section
namespace DMM
open MvPolynomial Function Set

variable {K : Type*} [Field K] [IsAlgClosed K]

lemma avoid_vertex {P : Ideal (Four K)} (hp : P.IsPrime) (hlt : P < vertex K)
    {g : Four K} (hg : g ∉ P) :
    ∃ v : Fin 4 → K, v ≠ 0 ∧ v ∈ zeroLocus K P ∧ aeval v g ≠ 0 := by
  obtain ⟨q,hq,hq'⟩ := Set.not_subset.mp hlt.not_ge
  have ne : g*q ∉ P := fun h => (hp.mem_or_mem h).elim hg hq'
  have he : vanishingIdeal K (zeroLocus K P) = P :=
    (vanishingIdeal_zeroLocus_eq_radical P).trans hp.radical
  rw [← he] at ne
  rw [mem_vanishingIdeal_iff] at ne
  push Not at ne
  obtain ⟨v,hv,e⟩ := ne
  rw [map_mul] at e
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp e
  refine ⟨v,?_,hv,ha⟩
  rintro rfl
  exact hb hq

variable [CharZero K] {t i : K}

def pulledTangent (t u : K) : Four K := tangentLine (C u) (F (C t) (indets K))

omit [IsAlgClosed K] [CharZero K] in
lemma tangent_vertex (t u : K) : pulledTangent t u ∈ vertex K := by
  change aeval (0 : Fin 4 → K) (tangentLine (C u) (F (C t) (indets K))) = 0
  rw [eval_tangent]
  simp [tangentLine,F,fx,fy,fw,point]

omit [IsAlgClosed K] in
lemma tangent_on_prime (ht : BaseFree t) (i : K) {P : Ideal (Four K)}
    (hb : B (C t) (indets K) ∈ P) (hz : fz (indets K) ∈ P) {u : K}
    (hu : pulledTangent t u ∈ P) {v : Fin 4 → K} (hv : v ∈ zeroLocus K P)
    (hn : v ≠ 0) :
    onCurve t (point v) ∧
    projectiveMap t ht (Projectivization.mk K v hn) = diagonalPoint i u := by
  have hc : onCurve t (point v) :=
    ⟨(eval_octic t v).symm.trans (hv _ hb),(eval_third v).symm.trans (hv _ hz)⟩
  exact ⟨hc,tangent_image i ht hn hc ((eval_tangent t u v).symm.trans (hv _ hu))⟩

theorem curve_hits_infinite (ht : BaseFree t) (i : K) {S : Set K} (hs : S.Infinite)
    {g : Four K} {v : Fin 4 → K} (hv : v ≠ 0) (hc : onCurve t (point v))
    (hg : aeval v g ≠ 0) :
    ∃ u ∈ S, ∃ w : Fin 4 → K, ∃ hw : w ≠ 0,
      onCurve t (point w) ∧ projectiveMap t ht (Projectivization.mk K w hw) =
        diagonalPoint i u ∧ aeval w g ≠ 0 := by
  have ex : ∃ k, v k ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨k,hk⟩ := ex
  obtain ⟨P,hP,hb,hz,hL⟩ := residual_component hk hc
  have hl : (RingHom.ker (lineMap v k)).IsPrime := RingHom.ker_isPrime _
  have hm : (vertex K).IsPrime := RingHom.ker_isPrime _
  have hng : g ∉ P := fun h => hg ((line_le_point hk) (hL.le h))
  have sep (Q : Ideal (Four K)) (hQ : Q.IsPrime) (hp : P ≤ Q) (h : Q < vertex K)
      (x y : K) (hx : pulledTangent t x ∈ Q) (hy : pulledTangent t y ∈ Q) : x = y := by
    obtain ⟨w,hw,he,_⟩ := avoid_vertex hQ h (g := 1) (fun hmem => hQ.ne_top (Q.eq_top_iff_one.mpr hmem))
    apply diagonalPoint_injective i
    exact (tangent_on_prime ht i (hp hb) (hp hz) hx he hw).2.symm.trans
      (tangent_on_prime ht i (hp hb) (hp hz) hy he hw).2
  obtain ⟨u,hu,Q,hQ,hp,hT,hg',hlt⟩ :=
    sweeping_sections hs hL (line_lt_vertex v k) (pulledTangent t) (tangent_vertex t) sep hng
  obtain ⟨w,hw,he,hwg⟩ := avoid_vertex hQ hlt hg'
  obtain ⟨hcurve,himage⟩ := tangent_on_prime ht i (hp hb) (hp hz) hT he hw
  exact ⟨u,hu,w,hw,hcurve,himage,hwg⟩

/-- Every principal open subset of the punctured affine cone of Z_t
that contains a point also contains a lift of a preperiodic point. This
includes every projective basic open by taking a homogeneous polynomial. -/
theorem curve_preperiodic_dense (ht : BaseFree t)
    (g : Four K) {v : Fin 4 → K} (hv : v ≠ 0) (hc : onCurve t (point v))
    (hg : aeval v g ≠ 0) :
    ∃ w : Fin 4 → K, ∃ hw : w ≠ 0, onCurve t (point w) ∧
      Preper (projectiveMap t ht) (Projectivization.mk K w hw) ∧ aeval w g ≠ 0 := by
  obtain ⟨i,hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1:K) (n := 2) (by decide)
  obtain ⟨u,hu,w,hw,hc',he,hwg⟩ := curve_hits_infinite ht i (lat_union_infinite hi) hv hc hg
  obtain ⟨n,hn⟩ := mem_iUnion.mp hu
  refine ⟨w,hw,hc',preper_lift ?_,hwg⟩
  rw [he]
  exact lat_projective_preper ht hi hn

end DMM
