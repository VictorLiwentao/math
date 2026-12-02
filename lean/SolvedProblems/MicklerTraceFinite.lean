module
public import Mathlib.Init
public import Init.Data.Rat

@[expose] public section
set_option maxRecDepth 12000
set_option maxHeartbeats 800000
namespace MicklerTraceFinite

/-- English diagrams are weakly decreasing lists of positive row lengths.
A basis key is the marked power followed by the power-sum partition. -/
abbrev Shape := List Nat
abbrev Mark := Nat × Shape
abbrev Term := Mark × Rat
abbrev Corner := Nat × Nat
abbrev Label := Shape × Corner

def insertPart (a : Nat) : Shape → Shape
  | [] => [a]
  | b::p => if b≤a then a::b::p else b::insertPart a p

def corners (p : Shape) : List Corner :=
  ((List.range (p.length+1)).filter fun i =>
    i==0 || (p[i-1]?.getD 0) > (p[i]?.getD 0)).map fun i => (i,p[i]?.getD 0)

/-- Content at the specialization ε₁ = −1, ε₂ = 4. -/
def content (s : Corner) : Int := 4*(Int.ofNat s.2) - Int.ofNat s.1

def keys : List Mark :=
  [(0,[1,1,1]),(0,[2,1]),(0,[3]),(1,[1,1]),(1,[2]),(2,[1]),(3,[])]
def shapes : List Shape := [[1,1,1],[2,1],[3]]
def labels := shapes.flatMap fun p => (corners p).map (p,·)

/-- An entry of L on a marked monomial. Summing over parts, including repetitions,
implements the ordinary power-sum partial derivative. -/
def laxEntry (out src : Mark) : Int :=
  (if out==src then Int.ofNat (3*src.1) else 0) +
  Int.ofNat (((List.range src.1).filter (fun j =>
    out==(src.1-(j+1),insertPart (j+1) src.2))).length) +
  (src.2.map fun k => if out==(src.1+k,src.2.erase k) then Int.ofNat (4*k) else 0).sum

def dot (a b : List Int) : Int := (List.zipWith (·*·) a b).sum
def lax (v : List Int) : List Int := keys.map (fun o => dot (keys.map (laxEntry o)) v)
def shift (v : List Int) (s : Corner) : List Int := List.zipWith (fun x y => x-content s*y) (lax v) v

/-- The integral representatives of the three homogeneous Jack lines, with zero
coefficients in positive marked degree. -/
def jack (p : Shape) : List Int :=
  if p==[1,1,1] then [1,-3,2,0,0,0,0] else if p==[2,1] then [1,3,-4,0,0,0,0]
  else [1,12,32,0,0,0,0]
def augmented : List (List Int) := [[1,-3,2],[0,1,-1],[0,0,1]]
def mixed (cs : List Int) : List Int :=
  (List.range 3).map (fun i => dot cs (augmented.map (fun p => p[i]?.getD 0)))
def jackDot (p q : Shape) := dot (List.zipWith (·*·) [384,32,12] (jack p)) (jack q)

theorem jack_triangular : shapes.map (fun p => (jack p).take 3) =
    [[1],[1,6],[1,15,45]].map mixed := by decide +kernel
theorem jack_orthogonal : (shapes.all fun p => shapes.all fun q =>
    p==q || jackDot p q == 0) = true := by decide +kernel

/-- Apply the other addable-corner projectors before the hatted top
coefficient normalization, as prescribed in the source. -/
def projected (d : Label) :=
  ((corners d.1).filter (· != d.2)).foldl shift (jack d.1)
def normalized (v : List Int) : List Rat :=
  v.map (fun a => Rat.ofInt a / Rat.ofInt (v.getLast?.getD 0))
def expansion (c : List Rat) :=
  (List.range keys.length).map fun j => ((List.zipWith (fun w d =>
    w*((normalized (projected d))[j]?.getD 0)) c labels)).sum
def blockTrace (c : List Rat) (p : Shape) :=
  (((List.zip labels c).filter (fun x => x.1.1==p)).map Prod.snd).sum
def zSpace (v : List Rat) : Prop :=
  ∃ c : List Rat, c.length=labels.length ∧ expansion c=v ∧ ∀ p∈shapes, blockTrace c p=0

def theta : List Rat := [0,0,1,0,1,-1,0]
def thetaCoords : List Rat := [4/35,-4/35,64/75,-28/75,-12/25,128/195,-128/195]
theorem theta_in_domain : zSpace theta := by
  refine ⟨thetaCoords,by decide +kernel,by decide +kernel,?_⟩
  have h : shapes.all (fun p => blockTrace thetaCoords p == 0) = true := by decide +kernel
  intro p hp
  exact eq_of_beq (List.all_eq_true.mp h p hp)
theorem normalized_projectors : (labels.all fun d =>
    (projected d).getLast?.getD 0 != 0 &&
      lax (projected d) == (projected d).map (content d.2 * ·)) = true := by decide +kernel

/-- All coefficient terms in Tₙ, before like monomials are collected. -/
def differential (n : Nat) (t : Term) : List Term :=
  t.1.2.flatMap fun k =>
    let q := (t.1.2.erase k)
    let c := (Rat.ofInt k / Rat.ofInt n)*t.2
    [((t.1.1, insertPart (k+1) q),c),((t.1.1+k,insertPart 1 q),-c)]
def differential3 (v : List Rat) := (List.zip keys v).flatMap (differential 3)
def coefficient (p : Mark) (ts : List Term) : Rat :=
  ((ts.filter (fun t => t.1==p)).map Prod.snd).sum
/-- Constant term of L(wf) on a monomial w^a V_λ is V_(a+1) V_λ. -/
def omegaCoefficient (p : Shape) (ts : List Term) : Rat :=
  ((ts.filter (fun t => insertPart (t.1.1+1) t.1.2 == p)).map Prod.snd).sum
theorem differential_on_witness :
    [(0,[4]),(1,[3]),(2,[2]),(3,[1])].map (fun p => coefficient p (differential3 theta)) =
      [1,2/3,-1/3,-4/3] := by decide +kernel
theorem forbidden_trace :
    omegaCoefficient [3,2] (differential3 theta)=1/3 ∧
    omegaCoefficient [4,1] (differential3 theta) = -1/3 := by decide +kernel
/-- The proposed operator fails the necessary trace condition on its degree-three
domain at this nonsingular specialization. -/
theorem proposed_operator_fails :
    ¬ ∀ x, zSpace x → ∀ p, omegaCoefficient p (differential3 x)=0 := by
  intro h
  have zero := h theta theta_in_domain [3,2]
  have ne : omegaCoefficient [3,2] (differential3 theta) ≠ 0 := by decide +kernel
  exact ne zero

end MicklerTraceFinite
