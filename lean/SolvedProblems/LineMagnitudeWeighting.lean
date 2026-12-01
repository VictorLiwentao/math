module

public import SolvedProblems.LineMagnitudeGaps
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
noncomputable section
namespace LineMagnitude

def kernel (x y : ℝ) := Real.exp (-|x-y|)

theorem kernel_swap (x y : ℝ) : kernel x y = kernel y x := by simp [kernel,abs_sub_comm]

@[simp] theorem kernel_self (x : ℝ) : kernel x x = 1 := by simp [kernel]

theorem kernel_chain {a b x : ℝ} (ab : a ≤ b) (bx : b ≤ x) :
    kernel a x = Real.exp (-(b-a)) * kernel b x := by
  rw [kernel,kernel,abs_of_nonpos (by linarith : a-x ≤ 0),abs_of_nonpos (by linarith : b-x ≤ 0),
    ←Real.exp_add]
  congr 1
  ring

def atoms : List ℝ → List (ℝ × ℝ)
  | [] => []
  | [x] => [(x,1)]
  | a::b::l =>
    let q := Real.exp (-(b-a))
    (a,(1+q)⁻¹)::(b,-q*(1+q)⁻¹)::atoms (b::l)

def mass : List (ℝ × ℝ) → ℝ
  | [] => 0
  | p::ps => p.2 + mass ps

def potential (x : ℝ) : List (ℝ × ℝ) → ℝ
  | [] => 0
  | p::ps => kernel x p.1 * p.2 + potential x ps

theorem atoms_mem : ∀ (l : List ℝ) (z : ℝ × ℝ), z ∈ atoms l → z.1∈l
  | [], _, h => by simp [atoms] at h
  | [a], z, h => by simpa [atoms] using congrArg Prod.fst (List.mem_singleton.mp h)
  | a::b::l, z, h => by
    rcases List.mem_cons.mp h with rfl|h
    · simp
    rcases List.mem_cons.mp h with rfl|h
    · simp
    exact List.mem_cons_of_mem a (atoms_mem _ _ h)

theorem mass_atoms : ∀ a (l : List ℝ), mass (atoms (a::l)) = 1+gaps (a::l)
  | a, [] => by simp [atoms,mass,gaps]
  | a, b::l => by
    simp only [atoms,mass,gaps,mass_atoms b l,gap,div_eq_mul_inv]
    ring

theorem potential_left {a b : ℝ} (ab : a ≤ b) (w : List (ℝ × ℝ)) (hs : ∀ z∈w,b ≤ z.1) :
    potential a w = Real.exp (-(b-a)) * potential b w := by
  induction w with
  | nil => simp [potential]
  | cons z w ih =>
    simp only [potential,kernel_chain ab (hs z (by simp)),ih (fun t h => hs t (by simp [h]))]
    ring

theorem unit_potential : ∀ a (l : List ℝ), (a::l).Pairwise (· < ·) →
    ∀ x∈a::l, potential x (atoms (a::l)) = 1
  | a, [], _, x, hx => by simpa [List.mem_singleton.mp hx,atoms,potential]
  | a, b::l, sorted, x, hx => by
    have ab := (List.pairwise_cons.mp sorted).1 b (by simp)
    have tail := (List.pairwise_cons.mp sorted).2
    have ge (z : ℝ) (hz : z∈b::l) : b ≤ z := by
      rcases List.mem_cons.mp hz with rfl|h
      · rfl
      · exact ((List.pairwise_cons.mp tail).1 z h).le
    let q := Real.exp (-(b-a))
    have pos : 0 < 1+q := by dsimp [q]; positivity
    rcases List.mem_cons.mp hx with rfl|hx
    · have prev := potential_left ab.le (atoms (b::l)) (fun z h => ge _ (atoms_mem _ _ h))
      rw [unit_potential b l tail b (by simp)] at prev
      have edge : kernel x b = q := by simpa [q] using (kernel_chain ab.le (le_refl b))
      change kernel x x * (1+q)⁻¹ + (kernel x b * (-q*(1+q)⁻¹) + potential x (atoms (b::l)))=1
      rw [kernel_self,edge,prev]
      change 1 * (1+q)⁻¹ + (q * (-q*(1+q)⁻¹) + q*1)=1
      field_simp
      ring
    · have factor : kernel x a = q * kernel x b := by
        rw [kernel_swap x a,kernel_swap x b]
        exact kernel_chain ab.le (ge x hx)
      change kernel x a * (1+q)⁻¹ + (kernel x b * (-q*(1+q)⁻¹) + potential x (atoms (b::l)))=1
      rw [unit_potential _ _ tail _ hx,factor]
      ring

/-- Weights carried at a site, adding together repeated contributions. -/
def weightAt (x : ℝ) : List (ℝ × ℝ) → ℝ
  | [] => 0
  | p::ps => (if x=p.1 then p.2 else 0) + weightAt x ps

theorem sum_atoms (s : Finset ℝ) (v : ℝ → ℝ) (l : List (ℝ × ℝ)) (hs : ∀ z∈l,z.1∈s) :
    ∑ x∈s,v x * weightAt x l = (l.map fun p => v p.1 * p.2).sum := by
  induction l with
  | nil => simp [weightAt]
  | cons p l ih =>
    simp only [weightAt,mul_add,Finset.sum_add_distrib,List.map_cons,List.sum_cons]
    rw [ih (fun z h => hs z (by simp [h]))]
    congr 1
    simp_rw [mul_ite,mul_zero]
    simp [hs p (by simp)]

theorem mass_map (l : List (ℝ × ℝ)) : (l.map Prod.snd).sum=mass l := by
  induction l <;> simp_all [mass]

theorem potential_map (x : ℝ) (l : List (ℝ × ℝ)) :
    (l.map fun p => kernel x p.1 * p.2).sum=potential x l := by
  induction l <;> simp_all [potential]

def Weighting (s : Finset ℝ) (w : ℝ → ℝ) := ∀ y∈s, ∑ x∈s, kernel y x*w x=1

theorem weighting_exists (s : Finset ℝ) (sn : s.Nonempty) :
    ∃ w, Weighting s w ∧ ∑ x∈s,w x = magnitude s := by
  let l := s.sort
  have mem (z : ℝ × ℝ) (h : z∈atoms l) : z.1 ∈ s := by simpa [l] using atoms_mem l z h
  obtain ⟨a,t,eq⟩ : ∃ a t,l=a::t := by cases h : l with
    | nil => have := congrArg List.toFinset h; simp [l] at this; exact (sn.ne_empty this).elim
    | cons a t => exact ⟨a,t,rfl⟩
  refine ⟨fun x => weightAt x (atoms l), ?_, ?_⟩
  · intro y ys
    rw [sum_atoms _ _ _ mem,potential_map,eq]
    apply unit_potential
    · rw [←eq]; exact s.sortedLT_sort.pairwise
    · rw [←eq]; simpa [l] using ys
  · have h := sum_atoms s (fun _ => 1) (atoms l) mem
    simp only [one_mul] at h
    rw [h,mass_map,eq,mass_atoms,magnitude,if_neg sn.ne_empty]
    rw [←eq]

theorem magnitude_weighting {s : Finset ℝ} (sn : s.Nonempty) {w : ℝ → ℝ} (h : Weighting s w) :
    ∑ x∈s,w x = magnitude s := by
  obtain ⟨v,hv,ht⟩ := weighting_exists s sn
  rw [←ht]
  calc
    _ = ∑ x∈s, ∑ y∈s, (kernel x y*v y)*w x := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [←Finset.sum_mul,hv x hx,one_mul]
    _ = ∑ y∈s, ∑ x∈s, (kernel y x*w x)*v y := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro x _
      rw [kernel_swap]
      ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [←Finset.sum_mul,h y hy,one_mul]

end LineMagnitude
