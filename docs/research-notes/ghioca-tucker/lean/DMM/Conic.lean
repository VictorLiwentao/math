import DMM.Segre
import DMM.Green

/-! Local projective factorization for the explicit quintics. Both affine
charts on the conic are included. -/
noncomputable section
namespace DMM
open Filter Function
open scoped Topology

inductive Side | X | W

def pivot : Side → Point ℂ → ℂ
  | .X, p => p.x
  | .W, p => p.w

def param : Side → ℂ → Point ℂ
  | .X, r => ⟨1,r,0,r^2⟩
  | .W, r => ⟨r^2,r,0,1⟩

def coord (j : Side) (p : Point ℂ) := p.y / pivot j p

theorem charts_cover {p : Point ℂ} (hp : onDiagonal p) (hn : p ≠ ⟨0,0,0,0⟩) :
    ∃ j, pivot j p ≠ 0 := by
  by_cases hx : p.x = 0
  · refine ⟨.W,?_⟩
    intro hw
    change p.w = 0 at hw
    obtain ⟨hq,hz⟩ := hp
    have hy : p.y = 0 := by simpa [q,hx,hz] using hq
    apply hn
    cases p; simp_all
  · exact ⟨.X,hx⟩

lemma conic_rep (j : Side) {p : Point ℂ} (hp : onDiagonal p) (hne : pivot j p ≠ 0) :
    scaled (pivot j p) (param j (coord j p)) = p := by
  rcases p with ⟨x,y,z,w⟩
  change x*w-y^2-z^2 = 0 ∧ z = 0 at hp
  obtain ⟨eq,rfl⟩ := hp
  cases j <;> simp only [pivot] at hne <;>
    simp only [scaled,param,coord,pivot,Point.mk.injEq,mul_one,mul_zero,true_and,and_true]
  · constructor
    · field_simp
    · field_simp; linear_combination -eq
  · constructor
    · field_simp; linear_combination -eq
    · field_simp

lemma homogeneous_iterate (t c : ℂ) (p : Point ℂ) (n : ℕ) :
    (F t)^[n] (scaled c p) = scaled (c^(5^n)) ((F t)^[n] p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',ih,homogeneous,iterate_succ_apply' (F t) n p,
      pow_succ 5, pow_mul]

/-- For any target chart constant on nonzero scalar multiples. -/
theorem chart_formula (out : Point ℂ → Ambient)
    (hom : ∀ c : ℂ, c ≠ 0 → ∀ p, out (scaled c p) = out p)
    (n : ℕ) (t : ℂ) (p : Point ℂ) (hc : onCurve t p)
    (j : Side) (hn : pivot j (F t p) ≠ 0) :
    out ((F t)^[n+1] p) = out ((F 0)^[n] (param j (coord j (F t p)))) := by
  rw [iterate_succ_apply, same_iterate t (into_diagonal t hc).1]
  have eq := congrArg (fun s => out ((F 0)^[n] s)) (conic_rep j (into_diagonal t hc) hn)
  rw [homogeneous_iterate,hom _ (pow_ne_zero _ hn)] at eq
  exact eq.symm

/-- For a patch of the total family, the parameter `t` may vary in both
complex variables. Only derivatives of a scalar coordinate and of the
fixed one-dimensional parametrization are needed. -/
theorem family_density_zero
    (out : Point ℂ → Ambient) (hom : ∀ c : ℂ, c ≠ 0 → ∀ p, out (scaled c p) = out p)
    (t : Patch → ℂ) (p : Patch → Point ℂ) (n : ℕ) (x : Patch) (j : Side)
    (live : ∀ᶠ y in 𝓝 x, onCurve (t y) (p y) ∧ pivot j (F (t y) (p y)) ≠ 0)
    (smooth₁ : DifferentiableAt ℂ (fun y => coord j (F (t y) (p y))) x)
    (smooth₂ : DifferentiableAt ℂ (fun z => out ((F 0)^[n] (param j z)))
       (coord j (F (t x) (p x))))
    (h : Ambient → Ambient → ℂ) (hh : weightLaw h) :
    density h (fderiv ℂ (fun y => out ((F (t y))^[n+1] (p y))) x) = 0 := by
  apply patch_square_zero _ hh
  refine ⟨_,_,_,_,smooth₁.hasFDerivAt,smooth₂.hasFDerivAt,?_⟩
  filter_upwards [live] with y hy
  exact (chart_formula out hom n (t y) (p y) hy.1 j hy.2).symm

end DMM
