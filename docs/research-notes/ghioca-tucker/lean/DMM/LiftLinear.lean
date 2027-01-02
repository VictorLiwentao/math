import DMM.JacobianFamily

/-! Linear correction over an arbitrary ring. Locally invertible minors
give a global correction even when no single minor is invertible. -/
noncomputable section
namespace DMM.Lift
open MvPolynomial DMM.Specialize
abbrev Vec (R : Type*) := Fin 4 → R
variable {R : Type*} [CommRing R]

def dot (u v : Vec R) := ∑ i, u i * v i

lemma dot_add (u v w : Vec R) : dot u (v+w) = dot u v + dot u w := by
  simp [dot,mul_add,Finset.sum_add_distrib]

lemma dot_smul (r : R) (u v : Vec R) : dot u (r • v) = r * dot u v := by
  simp only [dot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

lemma dot_single (u : Vec R) (i : Fin 4) (r : R) : dot u (Pi.single i r) = u i*r := by
  simp [dot,Pi.single_apply]

lemma dot_mem {I : Ideal R} (u : Vec R) {v : Vec R} (h : ∀ i, v i ∈ I) : dot u v ∈ I :=
  Ideal.sum_mem _ fun i _ => I.mul_mem_left _ (h i)

def multipliers (u v : Vec R) (I : Ideal R) (a b : R) : Ideal R where
  carrier := {r | ∃ w : Vec R, (∀ i, w i ∈ I) ∧ dot u w = r*a ∧ dot v w = r*b}
  zero_mem' := ⟨0,by simp,by simp [dot],by simp [dot]⟩
  add_mem' := by
    rintro r s ⟨x,hx,e,f⟩ ⟨y,hy,g,k⟩
    exact ⟨x+y,fun i => I.add_mem (hx i) (hy i),by rw [dot_add,e,g,add_mul],
      by rw [dot_add,f,k,add_mul]⟩
  smul_mem' := by
    rintro r s ⟨x,hx,e,f⟩
    exact ⟨r • x,fun i => I.mul_mem_left r (hx i),by rw [dot_smul,e,smul_eq_mul,mul_assoc],
      by rw [dot_smul,f,smul_eq_mul,mul_assoc]⟩

theorem solve (u v : Vec R) {I : Ideal R} {a b : R} (ha : a ∈ I) (hb : b ∈ I)
    (full : ∀ M : Ideal R, M.IsMaximal → ∃ i j, u i*v j - u j*v i ∉ M) :
    ∃ w : Vec R, (∀ i, w i ∈ I) ∧ dot u w = a ∧ dot v w = b := by
  let J := multipliers u v I a b
  have e : J = ⊤ := by
    by_contra h
    obtain ⟨M,hM,hj⟩ := Ideal.exists_le_maximal J h
    obtain ⟨i,j,hn⟩ := full M hM
    apply hn
    apply hj
    have h' (k : Fin 4) (r : R) (hr : r ∈ I) (l : Fin 4) : (Pi.single k r : Vec R) l ∈ I := by
      by_cases eq : l = k
      · simpa [eq] using hr
      · simp [eq]
    refine ⟨Pi.single i (v j*a-u j*b) + Pi.single j (u i*b-v i*a),?_,?_,?_⟩
    · intro l
      exact I.add_mem (h' _ _ (I.sub_mem (I.mul_mem_left _ ha) (I.mul_mem_left _ hb)) _)
        (h' _ _ (I.sub_mem (I.mul_mem_left _ hb) (I.mul_mem_left _ ha)) _)
    · rw [dot_add,dot_single,dot_single]; ring
    · rw [dot_add,dot_single,dot_single]; ring
  obtain ⟨w,h,e₁,e₂⟩ := (show (1:R) ∈ multipliers u v I a b from (Ideal.eq_top_iff_one J).mp e)
  exact ⟨w,h,e₁.trans (one_mul _),e₂.trans (one_mul _)⟩

end DMM.Lift
