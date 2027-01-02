import DMM.HilbertPrincipal
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Coprime.Lemmas

/-! Graded dimension for two relatively prime equations. The degree-n
part of their ideal is the sum of the two principal pieces, whose
intersection is the principal piece of the product. -/
noncomputable section
namespace DMM.Hilbert
open MvPolynomial Module
variable {K : Type*} [Field K] {f g : Four K} {d e n : ℕ}

lemma cut_sup (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous e) (hd : d ≤ n) (he : e ≤ n) :
    cut (Ideal.span {f}) n ⊔ cut (Ideal.span {g}) n = cut (Ideal.span {f,g}) n := by
  ext p
  rw [Submodule.mem_sup,mem_cut,Ideal.mem_span_pair]
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    obtain ⟨ha,ha'⟩ := (mem_cut _).mp ha
    obtain ⟨hb,hb'⟩ := (mem_cut _).mp hb
    obtain ⟨u,rfl⟩ := Ideal.mem_span_singleton.mp ha'
    obtain ⟨v,rfl⟩ := Ideal.mem_span_singleton.mp hb'
    exact ⟨ha.add hb,u,v,by rw [mul_comm u,mul_comm v]⟩
  · rintro ⟨hp,a,b,h⟩
    rw [cut_principal hf hd,cut_principal hg he]
    refine ⟨f * homogeneousComponent (n-d) a,
      Submodule.mem_map.mpr ⟨_,homogeneousComponent_mem _ a,rfl⟩,
      g * homogeneousComponent (n-e) b,
      Submodule.mem_map.mpr ⟨_,homogeneousComponent_mem _ b,rfl⟩,?_⟩
    rw [← projection hf hd,← projection hg he,← map_add,mul_comm f,mul_comm g,h,
      homogeneousComponent_eq_self hp]

lemma cut_inf (h : IsRelPrime f g) (n : ℕ) :
    cut (Ideal.span {f}) n ⊓ cut (Ideal.span {g}) n = cut (Ideal.span {f*g}) n := by
  ext p
  simp only [Submodule.mem_inf,mem_cut,Ideal.mem_span_singleton]
  exact ⟨fun hh => ⟨hh.1.1,h.mul_dvd hh.1.2 hh.2.2⟩,
    fun hh => ⟨⟨hh.1,dvd_of_mul_right_dvd hh.2⟩,⟨hh.1,dvd_of_mul_left_dvd hh.2⟩⟩⟩

lemma pair (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous e)
    (hf' : f ≠ 0) (hg' : g ≠ 0) (h : IsRelPrime f g) (hn : d+e ≤ n) :
    function (Ideal.span {f,g}) n + finrank K (piece K (n-d)) + finrank K (piece K (n-e)) =
      finrank K (piece K n) + finrank K (piece K (n-(d+e))) := by
  have hd : d ≤ n := by omega
  have he : e ≤ n := by omega
  have := finite_cut (Ideal.span {f}) n
  have := finite_cut (Ideal.span {g}) n
  have eq := Submodule.finrank_sup_add_finrank_inf_eq
    (cut (Ideal.span {f}) n) (cut (Ideal.span {g}) n)
  rw [cut_sup hf hg hd he,cut_inf h,rank_principal (hf.mul hg) (mul_ne_zero hf' hg') hn,
    rank_principal hf hf' hd,rank_principal hg hg' he] at eq
  have le := cut_rank_le (Ideal.span {f,g}) n
  unfold function
  omega

end DMM.Hilbert
