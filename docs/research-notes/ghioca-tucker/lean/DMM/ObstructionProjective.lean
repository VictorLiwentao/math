import DMM.ObstructionSupport
import DMM.NormalPull
import DMM.ScaleEquation
import DMM.TorsionComponent

/-! Vanishing on projective points is independent of representatives.
A product of normal factors detects a visit to the octic. -/
namespace DMM
open MvPolynomial Function
noncomputable section
variable {K : Type*} [Field K]

def projectiveVanishing (r : Four K) (p : P3 K) : Prop := aeval p.rep r = 0

def octicVanishing (t : K) (p : P3 K) : Prop := B t (point p.rep) = 0

lemma projective_lift_zero {r : Four K} (hr : SemiInvariant r)
    {x : Fin 4 → K} (hx : x ≠ 0) {p : P3 K} (e : Projectivization.mk K x hx = p) :
    aeval x r = 0 ↔ projectiveVanishing r p := by
  obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ hx p.rep_nonzero).mp
    (e.trans p.mk_rep.symm)
  have hn : c ≠ 0 := by intro eq; apply hx; rw [← hc,eq,zero_smul]
  obtain ⟨u,hu,he⟩ := hr c hn
  rw [← hc,← scalePoly_eval,he,map_mul,mul_eq_zero]
  exact or_iff_right (hu.map (aeval p.rep)).ne_zero

lemma projective_octic_zero (t : K) {x : Fin 4 → K} (hx : x ≠ 0)
    {p : P3 K} (e : Projectivization.mk K x hx = p) :
    B t (point x) = 0 ↔ octicVanishing t p := by
  obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ hx p.rep_nonzero).mp
    (e.trans p.mk_rep.symm)
  have hn : c ≠ 0 := by intro eq; apply hx; rw [← hc,eq,zero_smul]
  rw [← hc]
  change B t (scaled c (point p.rep)) = 0 ↔ _
  rw [octic_homogeneous,mul_eq_zero]
  exact or_iff_right (pow_ne_zero _ hn)

variable [CharZero K] {t : K}

lemma projective_normal_zero (ht : BaseFree t) (n : ℕ) (p : P3 K) :
    aeval p.rep (normalProduct t n) = 0 ↔
    ∃ i < n, octicVanishing t ((projectiveMap t ht)^[i] p) := by
  rw [normalProduct_eval,Finset.prod_eq_zero_iff]
  simp only [Finset.mem_range]
  refine exists_congr fun i => and_congr_right fun _ => ?_
  apply projective_octic_zero _ (cone_iterate_ne ht p.rep_nonzero i)
  rw [← projective_lift ht p.rep_nonzero i,p.mk_rep]

omit [CharZero K] in
lemma projective_factor_zero {g : P3 K → P3 K} (G : ProjectiveLift g)
    {r : Four K} (hr : SemiInvariant r) (p : P3 K) :
    aeval (G.map p.rep) r = 0 ↔ projectiveVanishing r (g p) := by
  apply projective_lift_zero hr (G.free _ p.rep_nonzero)
  rw [G.lift _ p.rep_nonzero,p.mk_rep]

end
end DMM
