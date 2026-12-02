module

public import Mathlib.Init

@[expose] public section

section
namespace CoulterDoFinite

/-- Dense integral coefficient lists, in increasing powers of b. -/
abbrev Poly := List Int

def trim (p : Poly) : Poly := (p.reverse.dropWhile (· == 0)).reverse

def addRaw : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b)::addRaw p q

def add (p q : Poly) : Poly := trim (addRaw p q)
def neg (p : Poly) : Poly := p.map (- ·)
def sub (p q : Poly) : Poly := add p (neg q)

def mulRaw : Poly → Poly → Poly
  | [], _ => []
  | a::p, q => addRaw (q.map (a * ·)) (0::mulRaw p q)

def mul (p q : Poly) : Poly := trim (mulRaw p q)
def integer (n : Int) : Poly := trim [n]

/-- The Jack parameter is α=1+b in the manuscript's rational-function field. -/
def alpha : Poly := [1,1]

structure Fraction where
  num : Poly
  den : Poly
  deriving BEq, DecidableEq

def integerFrac (p : Poly) : Fraction := ⟨p,[1]⟩

def Fraction.plus (a b : Fraction) : Fraction :=
  if a.num.isEmpty then b else if b.num.isEmpty then a else
  if a.den == b.den then ⟨add a.num b.num,a.den⟩ else
  ⟨add (mul a.num b.den) (mul b.num a.den),mul a.den b.den⟩

def Fraction.scale (p : Poly) (v : Fraction) : Fraction :=
  if p.isEmpty then integerFrac [] else ⟨mul p v.num,v.den⟩

def Fraction.divide (v : Fraction) (p : Poly) : Fraction := ⟨v.num,mul v.den p⟩

def sameFraction (a b : Fraction) : Bool :=
  !a.den.isEmpty && !b.den.isEmpty && mul a.num b.den == mul b.num a.den

abbrev Pairing := List (Nat × Nat)
abbrev Shape := List Nat
abbrev Corner := Nat × Nat

def pairings : Nat → List Nat → List Pairing
  | 0, [] => [[]]
  | 0, _::_ => []
  | _+1, [] => []
  | k+1, a::xs => xs.flatMap (fun b => (pairings k (xs.erase b)).map ((a,b)::·))

def allPairings (k : Nat) := pairings k (List.range (2*k))

def partner (m : Pairing) (x : Nat) : Nat :=
  match m.find? (fun e => e.1 == x || e.2 == x) with
  | some (a,b) => if x == a then b else a
  | none => x

def evenWalk (m : Pairing) (x : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => x :: evenWalk m (partner m (x ^^^ 1)) n

/-- Alternating cycles use the original identity pairing. The even
sites containing the greatest label of their cycle have positive charge. -/
def cycleParts (k : Nat) (m : Pairing) (x : Nat) : List Nat × List Nat :=
  let even := (evenWalk m x k).eraseDups
  (even,even.map (· ^^^ 1))

def positive (k : Nat) (m : Pairing) (x : Nat) : Bool :=
  let c := cycleParts k m x
  c.1.contains ((c.1++c.2).foldl max 0)

def insertOrdered {T : Type} (before : T → T → Bool) (v : T) : List T → List T
  | [] => [v]
  | w::tail => if before v w then v::w::tail else w::insertOrdered before v tail

def ordered {T : Type} (before : T → T → Bool) : List T → List T
  | [] => []
  | v::tail => insertOrdered before v (ordered before tail)

def shapeType (k : Nat) (m : Pairing) : Shape :=
  let (_,parts) := (List.range (2*k)).foldl (fun (v : List Nat × List Nat) x =>
    if v.1.contains x then v else
    let c := cycleParts k m x
    (c.1++c.2++v.1,c.1.length::v.2)) ([],[])
  ordered (· ≥ ·) parts

def predecessor (k a : Nat) (m : Pairing) : Pairing :=
  let pivot := 2*k-2
  let t := fun x => if x == a then pivot else if x == pivot then a else x
  ordered (fun e f => e.1 ≤ f.1) (m.map fun (x,y) => (min (t x) (t y),max (t x) (t y)))

abbrev Vec := List (Pairing × Fraction)

def atMatching (v : Vec) (m : Pairing) : Fraction :=
  ((v.find? (fun e => e.1 == m)).map Prod.snd).getD (integerFrac [])

def jValue (k : Nat) (v : Vec) (m : Pairing) : Fraction :=
  (List.range (2*k-2)).foldl (fun acc a =>
    let w := if positive k m a == positive k m (2*k-2) then [1] else [0,1]
    acc.plus ((atMatching v (predecessor k a m)).scale w)) (integerFrac [])

def corners (μ : Shape) : List Corner :=
  ((List.range (μ.length+1)).filter fun row =>
    row == 0 || μ[row-1]?.getD 0 > μ[row]?.getD 0).map (fun row => (row,μ[row]?.getD 0))

def child (μ : Shape) (s : Corner) : Shape :=
  if s.1 == μ.length then μ++[1] else μ.set s.1 (s.2+1)

def content (s : Corner) : Poly := sub (mul alpha (integer s.2)) (integer s.1)

def project (k : Nat) (μ : Shape) (s : Corner) (v : Vec) : Vec :=
  let extended := v.map (fun (m,a) => (m++[(2*k-2,2*k-1)],a))
  ((corners μ).erase s).foldl (fun current t =>
    (allPairings k).map (fun m => (m,((jValue k current m).plus
      ((atMatching current m).scale (neg (content t)))).divide (sub (content s) (content t))))) extended

def tableauVectors : Nat → List (Shape × Vec)
  | 0 => [([], [([],integerFrac [1])])]
  | n+1 => (tableauVectors n).flatMap (fun (μ,v) =>
      (corners μ).map (fun s => (child μ s,project (n+1) μ s v)))

def sumShape (rows : List (Shape × Vec)) (shape : Shape) (m : Pairing) : Fraction :=
  (rows.filter (fun e => e.1 == shape)).foldl (fun c e => c.plus (atMatching e.2 m)) (integerFrac [])

/-- Power-sum types in degree at most three; their order is also the order
of the columns of the integral Jack vectors below. -/
def partitions : Nat → List Shape
  | 0 => [[]]
  | 1 => [[1]]
  | 2 => [[1,1],[2]]
  | 3 => [[1,1,1],[2,1],[3]]
  | _ => []

def alphaPower : Nat → Poly | 0 => [1] | n+1 => mul alpha (alphaPower n)

def factorial : Nat → Nat | 0 => 1 | n+1 => (n+1)*factorial n

def zWeight (μ : Shape) : Poly :=
  let z := μ.eraseDups.foldl (fun a j => a*j^(μ.count j)*factorial (μ.count j)) 1
  mul (integer z) (alphaPower μ.length)

def jack : Shape → List Poly
  | [] | [1] => [[1]]
  | [2] => [[1],alpha]
  | [1,1] => [[1],[-1]]
  | [3] => [[1],mul [3] alpha,mul [2] (mul alpha alpha)]
  | [2,1] => [[1],sub alpha [1],neg alpha]
  | [1,1,1] => [[1],[-3],[2]]
  | _ => []

def inner (k : Nat) (v w : List Poly) : Poly :=
  ((partitions k).zip (v.zip w)).foldl (fun a e => add a (mul (zWeight e.1) (mul e.2.1 e.2.2))) []

def jackClass (k : Nat) (shape ρ : Shape) : Fraction :=
  let v := jack shape
  let a := (((partitions k).zip v).find? (fun e => e.1 == ρ)).map Prod.snd
  ⟨mul (zWeight ρ) (a.getD []),inner k v v⟩

/-- Audit triangularity in the monomial basis. At rank three the sum of
power-sum coefficients is the m₃ coefficient; the column is 6m₁₁₁.
The analogous column at rank two is 2m₁₁. -/
def jackChecks (k : Nat) : Bool :=
  (partitions k).all (fun s => (jack s).head? == some [1] && !(inner k (jack s) (jack s)).isEmpty &&
    (partitions k).all (fun t => s == t || (inner k (jack s) (jack t)).isEmpty)) &&
  (if k == 2 then jack [1,1] == [[1],[-1]] else true) &&
  (if k == 3 then jack [1,1,1] == [[1],[-3],[2]] && ((jack [2,1]).foldl add []).isEmpty else true)

def allTableauIdentities (k : Nat) : Bool :=
  let vs := tableauVectors k
  (partitions k).all (fun shape => (allPairings k).all (fun m =>
    sameFraction (sumShape vs shape m) (jackClass k shape (shapeType k m))))

set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

theorem rank_three_pairings : (allPairings 3).length = 15 := by decide +kernel

theorem middle_tableaux : ((tableauVectors 3).filter (fun s => s.1 == [2,1])).length = 2 := by decide +kernel

theorem jack_normalization_orthogonality : ∀ k ∈ [0,1,2,3], jackChecks k = true := by
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  intro k h
  rcases h with rfl|rfl|rfl|rfl <;> decide +kernel

theorem tableaus_through_rank_three : ∀ k ∈ [0,1,2,3], allTableauIdentities k = true := by
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  intro k h
  rcases h with rfl|rfl|rfl|rfl <;> decide +kernel

/-- The coefficients at each individual pairing agree as exact integer
polynomial cross products. The underlying checks include nonzero denominators. -/
theorem tableau_sum_coefficients {k : Nat} (hk : k ∈ [0,1,2,3])
    {s : Shape} (hs : s ∈ partitions k) {m : Pairing} (hm : m ∈ allPairings k) :
    let a := sumShape (tableauVectors k) s m
    let b := jackClass k s (shapeType k m)
    mul a.num b.den = mul b.num a.den := by
  have chk := tableaus_through_rank_three k hk
  have one := List.all_eq_true.mp chk s hs
  have both := List.all_eq_true.mp one m hm
  exact eq_of_beq (Bool.and_eq_true_iff.mp both).2

end CoulterDoFinite

end
