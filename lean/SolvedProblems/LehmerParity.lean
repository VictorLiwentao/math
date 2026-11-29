module

public import SolvedProblems.LehmerFiberAverages

@[expose] public section
namespace Lehmer

/-- Exchange 0 with 1, 2 with 3, and so on in an even-size radix. -/
def adjacentSwap {m : ℕ} (even : 2∣m) (i : Fin m) : Fin m :=
  ⟨if i.val%2=0 then i.val+1 else i.val-1,by have := i.isLt; split <;> omega⟩

theorem swap_invol {m} (h : 2∣m) (i : Fin m) : adjacentSwap h (adjacentSwap h i)=i := by
  apply Fin.ext; simp only [adjacentSwap]
  split <;> split <;> omega

theorem swap_parity {m} (h : 2∣m) (i : Fin m) :
    (adjacentSwap h i).val%2 ≠ i.val%2 := by
  simp only [adjacentSwap]; split <;> omega

def toggle {n} (even : 2∣n+1) (a : Trip n) : Trip n :=
  if a.2.1.val%2=1 then (adjacentSwap (by omega : 2∣n+3) a.1,a.2.1,a.2.2)
  else (a.1,a.2.1,adjacentSwap even a.2.2)

theorem toggle_invol {n} (even : 2∣n+1) (a : Trip n) : toggle even (toggle even a)=a := by
  by_cases b : a.2.1.val%2=1 <;> simp [toggle,b,swap_invol]

theorem toggle_parity {n} (even : 2∣n+1) (a : Trip n) : parity (toggle even a)≠parity a := by
  have hi := swap_parity (by omega : 2∣n+3) a.1
  have hj := swap_parity even a.2.2
  by_cases b : a.2.1.val%2=1 <;> simp only [toggle,b,ite_true,ite_false,parity] <;> omega

def rising {n} (a : Trip n) := a.1.val≤a.2.1.val ∧ a.2.1.val≤a.2.2.val
def falling {n} (a : Trip n) := a.2.1.val<a.1.val ∧ a.2.2.val<a.2.1.val

theorem toggle_slopes {n} (even : 2∣n+1) (a : Trip n) :
    (rising (toggle even a) ↔ rising a) ∧ (falling (toggle even a) ↔ falling a) := by
  by_cases e : a.2.1.val%2=1 <;> simp only [toggle,e,ite_true,ite_false,rising,falling,adjacentSwap] <;>
    split <;> omega

def event (inc : Bool) {n} (a : Trip n) : ℕ :=
  if inc then (if a.1.val≤a.2.1.val ∧ a.2.1.val≤a.2.2.val then 1 else 0)
  else if a.2.1.val<a.1.val ∧ a.2.2.val<a.2.1.val then 1 else 0

theorem balanced_monotone {n} (inc : Bool) : balanced (n := n+3) (fun c => event inc (getTrip c)) := by
  apply balanced_trip
  intro even
  let e : Trip n ≃ Trip n := ⟨toggle even,toggle even,toggle_invol even,toggle_invol even⟩
  refine ⟨e,toggle_parity even,?_⟩
  intro x
  change event inc (toggle even x) = _
  have ⟨hr,hf⟩ := toggle_slopes even x
  unfold rising at hr
  unfold falling at hf
  cases inc <;> simp only [event,hr,hf]

end Lehmer
