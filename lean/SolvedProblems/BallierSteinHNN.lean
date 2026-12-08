module
public import SolvedProblems.BallierSteinStage
public import Mathlib.GroupTheory.HNNExtension
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Fintype.Pi
@[expose] public section
namespace BallierStein.Stage

universe u
variable {K A : Type u} [Group K] [Fintype K] [DecidableEq K] [Fintype A]
variable (C D : Subgroup K) (θ : C ≃* D)

/-- Finite counts of K-blocks and t-adjacent K-blocks. -/
structure Counts (C D : Subgroup K) (θ : C ≃* D)
    (inside : (K → A) → Prop) (edge : A → A → Prop) where
  p : (K → A) → ℕ
  q : (K → A) → (K → A) → ℕ
  mass : ∃ b, 0 < p b
  row : ∀ b, ∑ d,q b d = p b
  col : ∀ d, ∑ b,q b d = p d
  stationary : ∀ (k : K) b,p (fun x => b (k*x)) = p b
  localOK : ∀ b,0 < p b → inside b
  join : ∀ b d,0 < q b d → ∀ c : C,edge (b (θ c : K)) (d c)

def shift (k : K) : Equiv.Perm (K → A) :=
  { toFun := fun b x => b (k*x)
    invFun := fun b x => b (k⁻¹*x)
    left_inv := fun b => by funext x; simp [←mul_assoc]
    right_inv := fun b => by funext x; simp [←mul_assoc] }

variable {C D θ} {inside : (K → A) → Prop} {edge : A → A → Prop}

/-- Match an outgoing coset with an incoming coset. Their representatives
need not be related in K. Each match works simultaneously for every letter
on the coset by the support constraint on q. -/
theorem match_coset (m : Counts C D θ inside edge) (k l : K) :
    ∃ P : Equiv.Perm (Vertices m.p), ∀ v (c : C),
       edge (v.1 (k*(θ c : K))) ((P v).1 (l*(c : K))) := by
  let q' := fun b d => m.q (shift k b) (shift l d)
  have hr b : ∑ d, q' b d = m.p b := by
    change (∑ d,m.q (shift k b) (shift l d)) = _
    rw [Equiv.sum_comp (shift l),m.row]
    exact m.stationary _ _
  have hc d : ∑ b, q' b d = m.p d := by
    change (∑ b,(fun b' => m.q b' (shift l d)) (shift k b)) = _
    rw [Equiv.sum_comp (shift k) (fun b' => m.q b' (shift l d)),m.col]
    exact m.stationary _ _
  exact ⟨matchEdges m.p q' hr hc,matchEdges_allowed m.p q' hr hc _ (fun b d h=>m.join _ _ h)⟩

/-- Implement the stable letter after writing a group element as its coset
representative times a subgroup element. -/
def sew {V R J : Type*} (outE inE : K ≃ R × J) (pairs : R → Equiv.Perm V) :
    Equiv.Perm (V × K) where
  toFun v := (pairs (outE v.2).1 v.1,inE.symm (outE v.2))
  invFun v := ((pairs (inE v.2).1).symm v.1,outE.symm (inE v.2))
  left_inv v := by simp
  right_inv v := by simp

/-- Right multiplication on copies of K, expressed as a homomorphism to
permutations by taking inverses. -/
def rightInv (V : Type*) : K →* Equiv.Perm (V × K) where
  toFun k := (Equiv.refl V).prodCongr (Equiv.mulRight k⁻¹)
  map_one' := by ext v : 1; simp
  map_mul' k l := by ext ⟨v,g⟩ : 1; simp [mul_assoc]

theorem hnn_quotient_of_counts (m : Counts C D θ inside edge) :
    ∃ (Q : Type u) (_ : Group Q) (_ : Finite Q)
      (π : HNNExtension K C D θ →* Q), Function.Surjective π ∧ ∃ x : Q → A, ∀ h,
        inside (fun k : K => x (h * π (HNNExtension.of k))) ∧
        edge (x h) (x (h * π HNNExtension.t)) := by
  classical
  obtain ⟨R,hR,_⟩ := D.exists_isComplement_left 1
  obtain ⟨T,hT,_⟩ := C.exists_isComplement_left 1
  have card : Nat.card R = Nat.card T := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := C))
    calc
      Nat.card R * Nat.card C = Nat.card R * Nat.card D := by rw [Nat.card_congr θ.toEquiv]
      _ = Nat.card K := hR.card_mul_card
      _ = Nat.card T * Nat.card C := hT.card_mul_card.symm
  let _ := Fintype.ofFinite R
  let _ := Fintype.ofFinite T
  let j : R ≃ T := Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using card)
  choose P hp using fun r : R => match_coset m (r:K) (j r : K)
  let outE := hR.equiv.trans ((Equiv.refl R).prodCongr θ.symm.toEquiv)
  let inE := hT.equiv.trans (j.symm.prodCongr (Equiv.refl C))
  let U := sew outE inE P
  let V := Vertices m.p
  let φ := rightInv (K:=K) V
  have sew_at (v : V) (r : R) (c : C) :
      U (v,r.val*(θ c : K)) = (P r v,(j r : K)*(c : K)) := by
    change (P (hR.equiv (r.val*(θ c : K))).1 v,
      hT.equiv.symm (j (hR.equiv (r.val*(θ c : K))).1,θ.symm (hR.equiv (r.val*(θ c : K))).2)) = _
    rw [show hR.equiv (r.val*(θ c : K)) = (r,θ c) from hR.equiv.apply_symm_apply (r,θ c)]
    simp only [MulEquiv.symm_apply_apply]; rfl
  have rel (c : C) : U⁻¹ * φ (c:K) = φ (θ c : K) * U⁻¹ := by
    apply inv_injective
    rw [mul_inv_rev,mul_inv_rev,inv_inv,←map_inv,←map_inv]
    ext ⟨v,k⟩ : 1
    obtain ⟨⟨r,d⟩,rfl⟩ := (hR.equiv.symm).surjective k
    obtain ⟨c',rfl⟩ := θ.surjective d
    change ((U (v,r.val*(θ c' : K))).1, (U (v,r.val*(θ c' : K))).2*((c:K)⁻¹)⁻¹) = _
    rw [sew_at]
    change (_,((j r : K)*(c' : K))*((c:K)⁻¹)⁻¹) = U (v,(r.val*(θ c' : K))*((θ c : K)⁻¹)⁻¹)
    simp only [inv_inv,mul_assoc,←Subgroup.coe_mul,←map_mul]
    exact (sew_at v r (c'*c)).symm
  let f := HNNExtension.lift φ U⁻¹ rel
  obtain ⟨b,hb⟩ := m.mass
  let v₀ : V × K := (⟨b,0,hb⟩,1)
  let label (z : V × K) := z.1.1 z.2
  let x (h : f.range) := label (h.val⁻¹ v₀)
  refine ⟨↥f.range,inferInstance,inferInstance,f.rangeRestrict,f.rangeRestrict_surjective,x,?_⟩
  intro h
  let w := h.val⁻¹ v₀
  have base (k : K) : x (h*f.rangeRestrict (HNNExtension.of k)) = w.1.1 (w.2*k) := by
    change label (((h.val*f (HNNExtension.of k))⁻¹) v₀) = _
    simp [f,mul_inv_rev,Equiv.Perm.mul_apply,φ,rightInv,w,label]
  have time : x (h*f.rangeRestrict HNNExtension.t) = label (U w) := by
    change label (((h.val*f HNNExtension.t)⁻¹) v₀) = _
    simp [f,w]
  constructor
  · simp_rw [base]
    apply m.localOK
    rw [m.stationary]; exact Nat.zero_lt_of_lt w.1.2.isLt
  · rw [time]
    change edge (label w) (label (U w))
    generalize w = z
    obtain ⟨v,k⟩ := z
    obtain ⟨⟨r,d⟩,rfl⟩ := (hR.equiv.symm).surjective k
    obtain ⟨c,rfl⟩ := θ.surjective d
    change edge (v.1 (r.val*(θ c : K))) (label (U (v,r.val*(θ c : K))))
    rw [sew_at]
    exact hp r v c

end BallierStein.Stage
