import DMM.Modular

/-! Signed polynomial multipliers. The last entry clears multiples of 101. -/
namespace DMM.JCurve2
open DMM.Bezout DMM.Bezout.Row
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
def f : Pair :=
  ⟨[⟨4,2,0,0⟩],
   [⟨4,4,0,0⟩,⟨1,0,0,0⟩],
   (cons (cons (cons 79 nil) nil) (cons (cons (cons 85 nil) nil) (cons (cons (cons 44 nil) nil) (cons (cons (cons 91 nil) nil) (cons (cons (cons 90 nil) nil) (cons (cons (cons 100 nil) nil) (cons (cons (cons 62 nil) nil) (cons (cons (cons 63 nil) nil) nil)))))))),
   nil⟩
def g : Pair :=
  ⟨[⟨26,8,0,0⟩,⟨10,4,0,0⟩,⟨9,3,0,0⟩,⟨6,1,0,0⟩,⟨5,0,0,0⟩],
   [⟨6,7,0,0⟩,⟨24,6,0,0⟩,⟨5,5,0,0⟩,⟨16,2,0,0⟩],
   (cons (cons (cons 16 nil) nil) (cons (cons (cons 18 nil) nil) (cons (cons (cons 56 nil) nil) (cons (cons (cons 33 nil) nil) nil)))),
   nil⟩
def modulus : Pair :=
  ⟨[⟨101,0,0,0⟩],
   [],
   (cons nil (cons nil (cons nil (cons nil (cons (cons (cons 6 nil) nil) (cons nil (cons nil (cons (cons (cons 5 nil) nil) (cons (cons (cons 13 nil) nil) (cons (cons (cons 8 nil) nil) nil)))))))))),
   (cons nil (cons (cons (cons 1 nil) nil) (cons (cons (cons 4 nil) nil) (cons (cons (cons 6 nil) nil) (cons nil (cons nil (cons (cons (cons 5 nil) nil) (cons nil (cons nil (cons nil (cons (cons (cons 10 nil) nil) (cons (cons (cons 6 nil) nil) nil))))))))))))⟩
def witness := [f,g,modulus]
end DMM.JCurve2
