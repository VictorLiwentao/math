module

public import SolvedProblems.MadimanSquare
public import SolvedProblems.MadimanInterpolation

@[expose] public section
noncomputable section
namespace RectangleMagnitude
open FirstMagnitude Finset MeasureTheory

def oneCut (r x y : ℝ) := max |x| (r*|y|)
def symCut (r : ℝ) (z : ℂ) := oneCut r z.re z.im + oneCut r z.im z.re
def kernelMix (w : Mixture) (z : ℂ) := (w.map (fun t => t.1*symCut t.2 z)).sum

theorem cut_abs {r : ℝ} (hr : 0≤r) (x y : ℝ) : oneCut r x y = (|x+r*y|+|x-r*y|)/2 := by
  unfold oneCut
  rw [show r*|y|=|r*y| by rw [abs_mul,abs_of_nonneg hr]]
  generalize r*y=z
  simp only [abs_eq_max_neg,max_def]
  split_ifs <;> linarith

theorem energy_linear {n : ℕ} (w : Fin n→ℝ) (A B : Fin n→Fin n→ℝ) (s t : ℝ) :
    energy (fun i j=>s*A i j+t*B i j) w=s*energy A w+t*energy B w := by
  simp only [energy,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intro i _ <;> apply sum_congr rfl <;> intros <;> ring

theorem linear_form_bound {n : ℕ} (w x y : Fin n→ℝ) {r : ℝ}
    (hx : ∀ i,|x i|≤1) (hy : ∀ i,|y i|≤1) :
    energy (fun i j=>|(x i+r*y i)-(x j+r*y j)|) w≤(1+|r|)*(∑i,w i)^2 := by
  let u:=1+|r|
  have su (i) : x i+r*y i ∈ Set.Icc (-u) u := by
    apply abs_le.mp
    calc
      _ ≤ |x i|+|r*y i| := abs_add_le .. 
      _ ≤ _ := by rw [abs_mul];dsimp [u];linarith only [hx i,mul_le_mul_of_nonneg_left (hy i) (abs_nonneg r)]
  have e:=line_exact_deficit (show -u≤u by dsimp [u];linarith [abs_nonneg r]) w _ su
  have h:=integral_nonneg (μ:=interval (-u) u) (fun s => sq_nonneg (cumulative w (fun i=>x i+r*y i) s-(∑ i,w i)/2))
  change _≤u*(∑ i,w i)^2
  linarith only [e,h]

theorem one_cut_bound {n : ℕ} (w x y : Fin n→ℝ) {r : ℝ} (hr : 0≤r)
    (hx : ∀ i,|x i|≤1) (hy : ∀ i,|y i|≤1) :
    energy (fun i j=>oneCut r (x i-x j) (y i-y j)) w≤(1+r)*(∑i,w i)^2 := by
  have eq (i j : Fin n) : oneCut r (x i-x j) (y i-y j)=
    (1/2:ℝ)*|(x i+r*y i)-(x j+r*y j)|+(1/2:ℝ)*|(x i+(-r)*y i)-(x j+(-r)*y j)| := by
    rw [cut_abs hr,show x i-x j+r*(y i-y j)=(x i+r*y i)-(x j+r*y j) by ring,
      show x i-x j-r*(y i-y j)=(x i+(-r)*y i)-(x j+(-r)*y j) by ring];ring
  simp_rw [eq]
  rw [energy_linear]
  have a := linear_form_bound w x y (r:=r) hx hy
  have b := linear_form_bound w x y (r:=-r) hx hy
  simp only [abs_neg,abs_of_nonneg hr] at a b
  linarith

theorem sym_cut_bound {n : ℕ} (w : Fin n→ℝ) (p : Fin n→ℂ) {r : ℝ} (hr : 0≤r)
    (hp : ∀ i,p i∈rect 1 1) :
    energy (fun i j=>symCut r (p i-p j)) w≤2*(1+r)*(∑i,w i)^2 := by
  let x:=fun i=>(p i).re
  let y:=fun i=>(p i).im
  let a:=fun i j => oneCut r (x i-x j) (y i-y j)
  let b:=fun i j => oneCut r (y i-y j) (x i-x j)
  change energy (fun i j => a i j+b i j) w≤_
  have e:=energy_linear w a b 1 1
  simp only [one_mul] at e
  have h1:=one_cut_bound w x y hr (fun i=>(hp i).1) (fun i=>(hp i).2)
  have h2:=one_cut_bound w y x hr (fun i=>(hp i).2) (fun i=>(hp i).1)
  change energy a w≤_ at h1
  change energy b w≤_ at h2
  linarith only [e,h1,h2]

theorem mixture_bound {n : ℕ} (w : Fin n→ℝ) (p : Fin n→ℂ) (hp : ∀ i,p i∈rect 1 1)
    {c : Mixture} (hc : supported c 1) :
    energy (fun i j=>kernelMix c (p i-p j)) w≤2*mix c 0*(∑i,w i)^2 := by
  induction c with
  | nil => simp [kernelMix,mix,energy]
  | cons t l ih =>
    have ht:=hc t (List.mem_cons_self ..)
    have h:=ih (fun z hz => hc z (List.mem_cons_of_mem _ hz))
    have e:=energy_linear w (fun i j=>symCut t.2 (p i-p j)) (fun i j=>kernelMix l (p i-p j)) t.1 1
    simp only [one_mul] at e
    have h' := mul_le_mul_of_nonneg_left (sym_cut_bound w p ht.2.1 hp) ht.1
    change energy _ _≤2*(t.1*(1+max 0 t.2)+mix l 0)*(∑i,w i)^2
    rw [max_eq_right ht.2.1]
    change energy (fun i j=>t.1*symCut t.2 (p i-p j)+kernelMix l (p i-p j)) w≤_
    rw [e];linarith only [h,h']

end RectangleMagnitude
