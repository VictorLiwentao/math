import DMM.TorsionOrbit

/-! The finite invariant levels descend to projective points of the
actual quintics. The argument uses no theorem on elliptic curves. -/
noncomputable section
namespace DMM
open Function Set

variable {K : Type*} [Field K] [CharZero K] {i t : K}

lemma seg_chart_ne (i x y : K) : vector (seg i x 1 y 1) ≠ 0 := by
  intro h
  have e : (2:K)*1*1 = 0 := congrFun h 3
  norm_num at e

def segChart (i : K) (p : K × K) : P3 K :=
  Projectivization.mk K (vector (seg i p.1 1 p.2 1)) (seg_chart_ne i _ _)

def diagonalPoint (i x : K) : P3 K := segChart i (x,x)

lemma diagonalPoint_injective (i : K) : Injective (diagonalPoint i) := by
  intro x y e
  obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp e
  have e1 : c * (y*1+1*y) = x*1+1*x := congrFun hc 1
  have e2 : c * (2*1*1) = 2*1*1 := congrFun hc 3
  have h : c = 1 := by linear_combination e2 / 2
  rw [h] at e1
  linear_combination -e1 / 2

lemma diagonalPoint_diag (hi : i^2 = -1) (x : K) :
    diagonalPoint i x ∈ locus onDiagonal := by
  refine ⟨vector (seg i x 1 x 1),seg_chart_ne _ _ _,?_,rfl⟩
  rw [point_vector]
  exact ⟨seg_q hi _ _ _ _,by simp [seg]⟩

lemma seg_chart_scale (i s u t v : K) (ht : t ≠ 0) (hv : v ≠ 0) :
    scaled (16*t*v) (seg i (s/t) 1 (u/v) 1) = scaled 16 (seg i s t u v) := by
  simp only [scaled,seg,Point.mk.injEq]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp

omit [CharZero K] in
lemma vector_scale (c : K) (p : Point K) : c • vector p = vector (scaled c p) := by
  funext k
  fin_cases k <;> rfl

lemma seg_chart_step (ht : BaseFree t) (hi : i^2 = -1) {x y : K}
    (hx : b i x 1 ≠ 0) (hy : b (-i) y 1 ≠ 0) :
    projectiveMap t ht (segChart i (x,y)) =
      segChart i (latRatio i x, latRatio (-i) y) := by
  unfold segChart
  rw [proj_apply]
  apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
  refine ⟨16*b i x 1*b (-i) y 1,?_⟩
  rw [vector_scale,coneMap,point_vector]
  simp only [latRatio]
  rw [segre_restriction hi,seg_chart_scale _ _ _ _ _ hx hy]

theorem lat_projective_preper (ht : BaseFree t) (hi : i^2 = -1)
    {n : ℕ} {x : K} (hx : x ∈ latLevel i n) :
    Preper (projectiveMap t ht) (diagonalPoint i x) := by
  let S := segChart i '' (latLevel i n ×ˢ latLevel i n)
  have hf : S.Finite := ((lat_level_finite hi n).prod (lat_level_finite hi n)).image _
  have hm : MapsTo (projectiveMap t ht) S S := by
    rintro _ ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
    obtain ⟨hb,hu'⟩ := (lat_level_both hi hu).1
    obtain ⟨hc,hv'⟩ := (lat_level_both hi hv).2
    exact ⟨(latRatio i u,latRatio (-i) v),⟨hu',hv'⟩,(seg_chart_step ht hi hb hc).symm⟩
  have h : diagonalPoint i x ∈ S := ⟨(x,x),⟨hx,hx⟩,rfl⟩
  exact return_in_finite_set hf (fun m => hm.iterate m h)

/-- Over every algebraically closed field of characteristic zero,
infinitely many points on the fixed diagonal have finite orbit under
every member of the family for which the projective map is defined. -/
theorem diagonal_preper_all [IsAlgClosed K] :
    {p : P3 K | p ∈ locus onDiagonal ∧
      ∀ t : K, ∀ ht : BaseFree t, Preper (projectiveMap t ht) p}.Infinite := by
  obtain ⟨i,hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1:K) (n := 2) (by decide)
  apply ((lat_union_infinite hi).image (diagonalPoint_injective i).injOn).mono
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx
  exact ⟨diagonalPoint_diag hi x,fun t ht => lat_projective_preper ht hi hn⟩

theorem diagonal_preper [IsAlgClosed K] (ht : BaseFree t) :
    {p ∈ locus onDiagonal | Preper (projectiveMap t ht) p}.Infinite :=
  diagonal_preper_all.mono (fun _ h => ⟨h.1,h.2 t ht⟩)

end DMM
