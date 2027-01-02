import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! An elementary connectedness argument for a punctured complete intersection.
If two unions of components meet only at the vertex, write powers of two
parameters as sums supported on the two sides. The regular sequence forces
both splittings to arise from a single idempotent at the vertex. -/
namespace DMM.Connected
variable {R : Type*} [CommRing R] {I : Ideal R} {x y : R}

def Regular (I : Ideal R) (x : R) : Prop := ∀ z, x*z ∈ I → z ∈ I

lemma powers (hy : Regular I y) (n : ℕ) : Regular I (y^n) := by
  induction n with
  | zero => intro z h; simpa using h
  | succ n ih =>
    intro z h
    rw [pow_succ',mul_assoc] at h
    exact ih z (hy _ h)

lemma higher (hx : Regular I x) (hy : Regular (I ⊔ Ideal.span {x}) y) (n : ℕ) :
    Regular (I ⊔ Ideal.span {x^n}) y := by
  induction n with
  | zero => simp [Regular]
  | succ n ih =>
    intro z hz
    obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp hz
    obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp hb
    rw [pow_succ',mul_assoc] at e
    have d := hy z (Submodule.mem_sup.mpr ⟨a,ha,_,Ideal.mem_span_singleton.mpr
      (dvd_mul_right x (x^n*c)),e⟩)
    obtain ⟨s,hs,t,ht,rfl⟩ := Submodule.mem_sup.mp d
    obtain ⟨u,rfl⟩ := Ideal.mem_span_singleton.mp ht
    have h : y*u - x^n*c ∈ I := by
      apply hx
      convert I.sub_mem ha (I.mul_mem_left y hs) using 1
      linear_combination -e
    have h' := ih u (Submodule.mem_sup.mpr
      ⟨_,h,_,Ideal.mem_span_singleton.mpr (dvd_mul_right (x^n) c),sub_add_cancel _ _⟩)
    obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp h'
    obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp hw
    apply Submodule.mem_sup.mpr
    refine ⟨_,I.add_mem hs (I.mul_mem_left x hv),_,Ideal.mem_span_singleton.mpr
      (dvd_mul_right (x^(n+1)) q),?_⟩
    ring

variable {A B P Q M : Ideal R}

lemma avoid (h : Regular I x) (hp : P ∈ I.minimalPrimes) : x ∉ P := by
  intro hx
  obtain ⟨a,ha,e⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes hp hx
  exact ha (h a e)

theorem inseparable (hx : Regular I x) (hy : Regular (I ⊔ Ideal.span {x}) y)
    (hp : P ∈ I.minimalPrimes) (hq : Q ∈ I.minimalPrimes)
    (mp : P ≤ M) (mq : Q ≤ M) (hm : M ≠ ⊤) (ap : A ≤ P) (bq : B ≤ Q)
    (prod : A * B ≤ I) (sx : x ∈ (A ⊔ B).radical) (sy : y ∈ (A ⊔ B).radical) :
    False := by
  obtain ⟨n,hn⟩ := sx
  obtain ⟨m,hm'⟩ := sy
  obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp hn
  obtain ⟨c,hc,d,hd,f⟩ := Submodule.mem_sup.mp hm'
  have mem : y^m * a ∈ I ⊔ Ideal.span {x^n} := by
    apply Submodule.mem_sup.mpr
    refine ⟨_,I.sub_mem (prod (Ideal.mul_mem_mul ha hd)) (prod (Ideal.mul_mem_mul hc hb)),
      _,Ideal.mem_span_singleton.mpr (dvd_mul_right (x^n) c),?_⟩
    rw [← e,← f]
    ring
  obtain ⟨r,hr,s,hs,eq⟩ := Submodule.mem_sup.mp (powers (higher hx hy n) m a mem)
  obtain ⟨u,rfl⟩ := Ideal.mem_span_singleton.mp hs
  have hu : u ∈ P := by
    have h : x^n*u ∈ P := by
      rw [← eq] at ha
      simpa using P.sub_mem (ap ha) (hp.1.2 hr)
    exact (hp.1.1.mem_or_mem h).resolve_left (fun h => avoid hx hp (hp.1.1.mem_of_pow_mem _ h))
  have hv : 1-u ∈ Q := by
    have h : x^n*(1-u) ∈ Q := by
      convert Q.add_mem (bq hb) (hq.1.2 hr) using 1
      rw [← eq] at e
      linear_combination -e
    exact (hq.1.1.mem_or_mem h).resolve_left (fun h => avoid hx hq (hq.1.1.mem_of_pow_mem _ h))
  exact hm ((Ideal.eq_top_iff_one M).mpr (by simpa using M.add_mem (mq hv) (mp hu)))

end DMM.Connected
