module

public import SolvedProblems.TriangularGrahamWitnesses

@[expose] public section
namespace TriangularGraham

def Short (n : ℕ) := ∃ s : List ℕ, Positive s ∧ weight s=n ∧ mass s=1 ∧
  s.length≤7409+12*Nat.log2 n

theorem part_bound {k : ℕ} (hk : 0<k) : k ≤ triangle k := by
  have := doubled k
  nlinarith only [this,Nat.mul_le_mul_left k (show 2≤k+1 by omega)]

theorem length_bound (s : List ℕ) (h : Positive s) : s.length ≤ weight s := by
  induction s with
  | nil => rfl
  | cons k s ih =>
    have hk := h k (by simp)
    have old := ih (fun j hj => h j (by simp [hj]))
    change s.length+1 ≤ triangle k+weight s
    have := part_bound hk
    omega

/-- Eight additional copies of k are in reserve; the list contains the unmarked indices. -/
def Marked (k n : ℕ) := ∃ s : List ℕ, Positive s ∧
  weight s + 8*triangle k = n ∧ mass s + 8/(k:ℚ) = 1 ∧ s.length ≤ 7401+12*Nat.log2 k

theorem reserve_positive (k : ℕ) (hk : 0<k) (a : ℕ) : Positive (List.replicate a k) :=
  fun _ h => List.eq_of_mem_replicate h ▸ hk

theorem weight_replicate (a k : ℕ) : weight (List.replicate a k)=a*triangle k := by simp [weight]

theorem mass_replicate (a k : ℕ) : mass (List.replicate a k)=(a:ℚ)/k := by simp [mass,div_eq_mul_inv]

theorem release {k n : ℕ} (hk : 0<k) (h : Marked k n) : Short n := by
  obtain ⟨s,hs,w,m,small⟩ := h
  refine ⟨s++List.replicate 8 k,positive_append hs (reserve_positive _ hk _),?_,?_,?_⟩
  · simpa only [weight_append,weight_replicate] using w
  · simpa only [mass_append,mass_replicate,Nat.cast_ofNat] using m
  · have lb := part_bound hk
    have kn : k≤n := by omega
    have logs := (Nat.le_log2 (show n≠0 by omega)).2 ((Nat.log2_self_le hk.ne').trans kn)
    simp only [List.length_append,List.length_replicate]; omega

def shift (k : ℕ) := 14*k^2+6*k
def jump (k : ℕ) := 13*k^2+4*k

theorem split (k n j : ℕ) (hk : 0<k) (hj : j≤4) (h : Marked k n) :
    Marked (2*k) (n+shift k+j*jump k) := by
  obtain ⟨s,hs,w,m,small⟩ := h
  let rest := List.replicate (4-j) k ++ List.replicate (3*j) (3*k)
  have positive : Positive rest := positive_append (reserve_positive _ hk _) (reserve_positive _ (by omega) _)
  refine ⟨s++rest,positive_append hs positive,?_,?_,?_⟩
  · rw [weight_append,w.symm,show weight rest=(4-j)*triangle k+(3*j)*triangle (3*k) by simp [rest,weight]]
    have e : 4-j+j=4 := by omega
    have eq := congrArg (·*triangle k) e
    have a := doubled k
    have b := doubled (2*k)
    have c := doubled (3*k)
    unfold shift jump
    nlinarith only [eq,a,b,congrArg (j*·) a,congrArg (j*·) c]
  · rw [mass_append,show mass rest=((4-j:ℕ):ℚ)/k+(3*j:ℕ)/(3*(k:ℚ)) by simp [rest,mass,div_eq_mul_inv]]
    have e : ((4-j:ℕ):ℚ)=4-(j:ℚ) := by rw [Nat.cast_sub hj]; norm_num
    push_cast
    rw [e]
    have nz : (k:ℚ) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp [nz] at m ⊢
    nlinarith only [m]
  · simp only [rest,List.length_append,List.length_replicate,Nat.log2_two_mul hk.ne']
    omega

theorem tiles {u w D : ℕ} (hDw : D≤w) (r : ℕ) (hu : u≤w+r*D) :
    ∃ j : ℕ, j≤r ∧ j*D≤u ∧ u≤j*D+w := by
  induction r with
  | zero => exact ⟨0,by omega,by simp,by simpa using hu⟩
  | succ r ih =>
    rw [Nat.succ_mul] at hu
    by_cases early : u≤w+r*D
    · obtain ⟨j,hj,lo,hi⟩ := ih early; exact ⟨j,by omega,lo,hi⟩
    · exact ⟨r+1,le_rfl,by rw [Nat.succ_mul]; omega,by rw [Nat.succ_mul]; omega⟩

def Interval (k a w : ℕ) := ∀ d≤w, Marked k (a+d)

theorem next_interval {k a w : ℕ} (hk : 0<k) (wide : shift k≤w) (old : Interval k a w) :
    Interval (2*k) (a+shift k) (w+4*jump k) := by
  intro u hu
  have jle : jump k≤shift k := by unfold shift jump; omega
  obtain ⟨j,hj,lo,hi⟩ := tiles (jle.trans wide) 4 hu
  have prev := old (u-j*jump k) (by omega)
  have h := split k _ j hk hj prev
  convert h using 1 <;> omega

theorem fill (d : ℕ) {a k w : ℕ} (hk : 0<k) (wide : shift k≤w) (I : Interval k a w) :
    Short (a+d) := by
  induction d using Nat.strong_induction_on generalizing a k w with
  | h d ih =>
    by_cases low : d≤w
    · exact release hk (I d low)
    · have hpos : 0<shift k := by unfold shift; omega
      have nextwide : shift (2*k) ≤ w+4*jump k := by dsimp [shift,jump] at *; nlinarith
      have farther := ih (d-shift k) (by omega) (a:=a+shift k) (by omega : 0<2*k)
        nextwide (next_interval hk wide I)
      convert farther using 1 <;> omega

end TriangularGraham
