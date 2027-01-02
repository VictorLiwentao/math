import DMM.Quintic
/-! Homogeneous Segre coordinates scaled by two. The factor of sixteen
is projectively invisible in characteristic zero. -/
namespace DMM

set_option maxHeartbeats 32000000
set_option maxRecDepth 12000
variable {K : Type*} [CommRing K]

def seg (i s t u v : K) : Point K :=
  ⟨2*s*u, s*v+t*u, -i*(s*v-t*u), 2*t*v⟩

def a (i s t : K) : K := s*(s^2+(-1+2*i)*t^2)^2
def b (i s t : K) : K := t*((2+i)*s^2-i*t^2)^2

def scaled (c : K) (p : Point K) : Point K := ⟨c*p.x,c*p.y,c*p.z,c*p.w⟩

lemma seg_q {i : K} (hi : i^2 = -1) (s t u v : K) : q (seg i s t u v) = 0 := by
  simp only [q,seg]
  linear_combination -(s*v-t*u)^2 * hi

lemma seg_x {i : K} (hi : i^2 = -1) (s t u v : K) :
    fx (seg i s t u v) = 32 * a i s t * a (-i) u v := by
  simp only [fx, seg, a]
  grind only

lemma seg_y {i : K} (hi : i^2 = -1) (s t u v : K) :
    fy (seg i s t u v) = 16 * (a i s t * b (-i) u v + b i s t * a (-i) u v) := by
  simp only [fy, seg, a, b]
  grind only

lemma seg_z {i : K} (hi : i^2 = -1) (s t u v : K) :
    fz (seg i s t u v) = 16 * (-i*(a i s t * b (-i) u v - b i s t * a (-i) u v)) := by
  simp only [fz, seg, a, b]
  grind only

lemma seg_w {i : K} (hi : i^2 = -1) (s t u v : K) :
    fw (seg i s t u v) = 32 * b i s t * b (-i) u v := by
  simp only [fw, seg, b]
  grind only

theorem segre_restriction {i : K} (hi : i^2 = -1) (r s t u v : K) :
    F r (seg i s t u v) =
      scaled 16 (seg i (a i s t) (b i s t) (a (-i) u v) (b (-i) u v)) := by
  rw [F,seg_x hi,seg_y hi,seg_z hi,seg_w hi,seg_q hi]
  simp only [scaled,seg,Point.mk.injEq]
  refine ⟨by ring,trivial,trivial,by ring⟩

theorem homogeneous (r c : K) (p : Point K) :
    F r (scaled c p) = scaled (c^5) (F r p) := by
  cases p
  simp only [F, scaled, fx, fy, fz, fw, q, Point.mk.injEq]
  refine ⟨?_,?_,?_,?_⟩ <;> grind only

end DMM
