import DMM.TorsionIntersection

/-! A criterion for a pencil of sections to sweep out a dense subset.
It suffices that different sections intersect only at the vertex. -/
namespace DMM
open Set
variable {R : Type*} [CommRing R] [IsNoetherianRing R]

omit [IsNoetherianRing R] in
lemma quo_prime {C P : Ideal R} [P.IsPrime] (h : C ≤ P) :
    (P.map (Ideal.Quotient.mk C)).IsPrime := by
  apply Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
  rw [Ideal.mk_ker]
  exact h

omit [IsNoetherianRing R] in
lemma quo_lt {C P Q : Ideal R} (h : C ≤ P) (e : P < Q) :
    P.map (Ideal.Quotient.mk C) < Q.map (Ideal.Quotient.mk C) := by
  refine lt_of_le_not_ge (Ideal.map_mono e.le) ?_
  intro he
  apply e.not_ge
  intro x hx
  exact (Ideal.mem_quotient_iff_mem h).mp (he ((Ideal.mem_quotient_iff_mem (h.trans e.le)).mpr hx))

lemma prime_away_vertex {C L M : Ideal R} [C.IsPrime] [L.IsPrime] [M.IsPrime]
    (h : C < L) (h' : L < M) {t : R} (ht : t ∈ M) :
    ∃ P ∈ (C ⊔ Ideal.span {t}).minimalPrimes, P < M := by
  have inc : C ⊔ Ideal.span {t} ≤ M :=
    sup_le (h.trans h').le ((Ideal.span_singleton_le_iff_mem M).mpr ht)
  obtain ⟨P,hp,hm⟩ := Ideal.exists_minimalPrimes_le inc
  refine ⟨P,hp,hm.lt_of_ne ?_⟩
  rintro rfl
  have h₀ := quo_prime (le_refl C)
  have h₁ := quo_prime h.le
  have h₂ := quo_prime (h.trans h').le
  have e1 := Ideal.height_add_one_le_of_lt_of_isPrime (quo_lt (le_refl C) h)
  have e2 := Ideal.height_add_one_le_of_lt_of_isPrime (quo_lt h.le h')
  have bad := (add_le_add_left e1 1).trans (e2.trans
    (Ideal.map_height_le_one_of_mem_minimalPrimes hp))
  have : (2:ℕ∞) ≤ 1 := calc
    _ = (0:ℕ∞) + 1 + 1 := by norm_num
    _ ≤ _ := (add_le_add_left (add_le_add_left bot_le 1) 1).trans bad
  norm_num at this

lemma minimal_over_second {C P : Ideal R} [C.IsPrime] {t g : R}
    (h : P ∈ (C ⊔ Ideal.span {t}).minimalPrimes) (hg : g ∉ C) (hp : g ∈ P) :
    P.map (Ideal.Quotient.mk C) ∈
      (Ideal.span {Ideal.Quotient.mk C g}).minimalPrimes := by
  have hcp : C ≤ P := le_sup_left.trans h.1.2
  have hP : P.IsPrime := h.1.1
  have hq := quo_prime hcp
  have ne : Ideal.Quotient.mk C g ≠ 0 := fun eq => hg (Ideal.Quotient.eq_zero_iff_mem.mp eq)
  apply Ideal.mem_minimalPrimes_of_height_le
  · exact (Ideal.span_singleton_le_iff_mem _).mpr ((Ideal.mem_quotient_iff_mem hcp).mpr hp)
  · apply (Ideal.map_height_le_one_of_mem_minimalPrimes h).trans
    apply Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
    exact mem_nonZeroDivisors_of_ne_zero ne

theorem sweeping_sections {A : Type*} {S : Set A} (hs : S.Infinite)
    {C L M : Ideal R} [C.IsPrime] [L.IsPrime] [M.IsPrime]
    (h : C < L) (h' : L < M) (T : A → R) (ht : ∀ x, T x ∈ M)
    (sep : ∀ P : Ideal R, P.IsPrime → C ≤ P → P < M →
      ∀ x y, T x ∈ P → T y ∈ P → x = y)
    {g : R} (hg : g ∉ C) :
    ∃ x ∈ S, ∃ P : Ideal R, P.IsPrime ∧ C ≤ P ∧ T x ∈ P ∧ g ∉ P ∧ P < M := by
  choose P hp hm using fun x => prime_away_vertex h h' (ht x)
  have hc (x : A) : C ≤ P x := le_sup_left.trans (hp x).1.2
  have hT (x : A) : T x ∈ P x := (hp x).1.2 (Ideal.mem_sup_right (Ideal.subset_span rfl))
  by_contra bad
  have hall (x : A) (hx : x ∈ S) : g ∈ P x := by
    by_contra hng
    exact bad ⟨x,hx,P x,(hp x).1.1,hc x,hT x,hng,hm x⟩
  have hs' : MapsTo (fun x => (P x).map (Ideal.Quotient.mk C)) S
      (Ideal.span {Ideal.Quotient.mk C g}).minimalPrimes :=
    fun x hx => minimal_over_second (hp x) hg (hall x hx)
  obtain ⟨x,_,y,_,ne,eq⟩ := hs.exists_ne_map_eq_of_mapsTo hs'
    (Ideal.finite_minimalPrimes_of_isNoetherianRing _ _)
  apply ne
  apply sep (P x) (hp x).1.1 (hc x) (hm x) _ _ (hT x)
  rw [← Ideal.mem_quotient_iff_mem (hc x), eq]
  exact (Ideal.mem_quotient_iff_mem (hc y)).mpr (hT y)

end DMM
