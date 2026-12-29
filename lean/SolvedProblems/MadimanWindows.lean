module

public import SolvedProblems.MadimanExplicit

/-! A uniform obstruction in four narrow windows of slopes. -/
@[expose] public section
noncomputable section
namespace RectangleMagnitude.Windows
open FirstMagnitude Finset

def anchors : Finset ℝ := {-1,1,2,3}
def err (A B C s : ℝ) := A+B*s+C*s^2-(1+|s|)^2
def width : ℝ := 1/10000
def toll : ℝ := 1/100000000

theorem bounds {s : ℝ} (hs : s ∈ anchors) : |s| ≤ 3 := by
  simp [anchors] at hs
  rcases hs with rfl|rfl|rfl|rfl <;> norm_num

set_option maxHeartbeats 800000 in
theorem anchor (A B C : ℝ) :
    ∃ s ∈ anchors, 1+|A|+|B|+|C| ≤ 100*|err A B C s| := by
  by_contra! h
  let M := (1+|A|+|B|+|C|)/100
  have hm : 0 < M := by unfold M; positivity
  have low (s : ℝ) (hs : s ∈ anchors) := abs_lt.mp (show |err A B C s| < M by
    unfold M;linarith only [h s hs])
  have p := low (-1) (by simp [anchors])
  have q := low 1 (by simp [anchors])
  have r := low 2 (by simp [anchors])
  have v := low 3 (by simp [anchors])
  norm_num [err] at p q r v
  have one : 1 ≤ 5*M := by linarith only [p,q,r,v]
  have a : |A| ≤ 13*M := abs_le.mpr ⟨by linarith only [q,r,v,one,hm], by linarith only [q,r,v,one,hm]⟩
  have b : |B| ≤ 2*M := abs_le.mpr ⟨by linarith only [p,q,hm],by linarith only [p,q,hm]⟩
  have c : |C| ≤ 8*M := abs_le.mpr ⟨by linarith only [q,r,v,one,hm],by linarith only [q,r,v,one,hm]⟩
  unfold M at *
  linarith only [a,b,c,one,hm]

theorem near {A B C s v : ℝ} (hs : s ∈ anchors)
    (bad : 1+|A|+|B|+|C| ≤ 100*|err A B C s|) (h : |v-s| ≤ width) :
    1/200 ≤ |err A B C v| := by
  have hs' := bounds hs
  unfold width at h
  have hv : |v| ≤ 4 := by linarith [abs_sub_abs_le_abs_sub v s]
  have d : |B*(s-v)| ≤ |B|/10000 := by
    rw [abs_mul,abs_sub_comm s]
    linarith only [mul_le_mul_of_nonneg_left h (abs_nonneg B)]
  have d' : |C*(s+v)*(s-v)| ≤ 7*|C|/10000 := by
    rw [abs_mul,abs_mul,abs_sub_comm s]
    have p : |s+v| ≤ 7 := by linarith only [abs_add_le s v,hs',hv]
    have q := mul_le_mul_of_nonneg_left p (abs_nonneg C)
    linarith only [mul_le_mul q h (abs_nonneg (v-s)) (by positivity)]
  have d'' : |(2+|s|+|v|)*(|s|-|v|)| ≤ 9/10000 := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2+|s|+|v|)]
    have a : abs (|s|-|v|) ≤ 1/10000 :=
      (abs_abs_sub_abs_le_abs_sub s v).trans ((abs_sub_comm s v).le.trans h)
    linarith only [mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 2+|s|+|v|),hs',hv]
  have e : err A B C s = err A B C v+B*(s-v)+C*(s+v)*(s-v)-(2+|s|+|v|)*(|s|-|v|) := by
    unfold err;ring
  rw [e] at bad
  linarith only [bad,abs_sub (err A B C v+B*(s-v)+C*(s+v)*(s-v)) ((2+|s|+|v|)*(|s|-|v|)),
    abs_add_le (err A B C v+B*(s-v)) (C*(s+v)*(s-v)),abs_add_le (err A B C v) (B*(s-v)),
    d,d',d'',abs_nonneg A,abs_nonneg B,abs_nonneg C]

end RectangleMagnitude.Windows
