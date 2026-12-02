module
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.Finsupp.Basic

@[expose] public section
noncomputable section
namespace JackLaxIntegral
abbrev Laurent := AddMonoidAlgebra ℤ (ℤ × ℤ)
abbrev Ordinary := AddMonoidAlgebra ℤ (ℕ × ℕ)
abbrev InvertSecond := AddMonoidAlgebra ℤ (ℕ × ℤ)
abbrev InvertFirst := AddMonoidAlgebra ℤ (ℤ × ℕ)
def ordinary (p : Ordinary) : Laurent :=
  ⟨Finsupp.mapDomain (fun e : ℕ × ℕ => ((e.1:ℤ),(e.2:ℤ))) p.coeff⟩
def invertSecond (p : InvertSecond) : Laurent :=
  ⟨Finsupp.mapDomain (fun e : ℕ × ℤ => ((e.1:ℤ),e.2)) p.coeff⟩
def invertFirst (p : InvertFirst) : Laurent :=
  ⟨Finsupp.mapDomain (fun e : ℤ × ℕ => (e.1,(e.2:ℤ))) p.coeff⟩

theorem intersection : Set.range invertSecond ∩ Set.range invertFirst = Set.range ordinary := by
  ext p
  constructor
  · rintro ⟨⟨q,hq⟩,⟨r,hr⟩⟩
    have positive (a : ℤ × ℤ) (ha : a ∈ p.coeff.support) : 0 ≤ a.1 ∧ 0 ≤ a.2 := by
      have hn := Finsupp.mem_support_iff.mp ha
      constructor
      · by_contra! h
        apply hn
        rw [←hq]
        apply Finsupp.mapDomain_of_notMem_range
        rintro ⟨b,hb⟩
        have eq := congrArg Prod.fst hb
        change (b.1:ℤ) = a.1 at eq
        omega
      · by_contra! h
        apply hn
        rw [←hr]
        apply Finsupp.mapDomain_of_notMem_range
        rintro ⟨b,hb⟩
        have eq := congrArg Prod.snd hb
        change (b.2:ℤ) = a.2 at eq
        omega
    refine ⟨⟨Finsupp.mapDomain (fun e : ℤ × ℤ => (e.1.toNat,e.2.toNat)) p.coeff⟩,?_⟩
    apply AddMonoidAlgebra.coeff_injective
    dsimp only [ordinary]
    rw [← Finsupp.mapDomain_comp]
    calc _ = Finsupp.mapDomain id p.coeff := by
           apply Finsupp.mapDomain_congr
           intro a ha
           obtain ⟨h1,h2⟩ := positive a ha
           exact Prod.ext (Int.toNat_of_nonneg h1) (Int.toNat_of_nonneg h2)
         _ = _ := Finsupp.mapDomain_id
  · rintro ⟨q,rfl⟩
    constructor
    · refine ⟨⟨Finsupp.mapDomain (fun e : ℕ × ℕ => (e.1,(e.2:ℤ))) q.coeff⟩,?_⟩
      apply AddMonoidAlgebra.coeff_injective
      dsimp only [ordinary,invertSecond]
      rw [← Finsupp.mapDomain_comp]
      rfl
    · refine ⟨⟨Finsupp.mapDomain (fun e : ℕ × ℕ => ((e.1:ℤ),e.2)) q.coeff⟩,?_⟩
      apply AddMonoidAlgebra.coeff_injective
      dsimp only [ordinary,invertFirst]
      rw [← Finsupp.mapDomain_comp]
      rfl
end JackLaxIntegral

