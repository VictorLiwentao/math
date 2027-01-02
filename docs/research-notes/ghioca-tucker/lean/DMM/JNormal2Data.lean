import DMM.Modular

/-! Signed polynomial multipliers. The last entry clears multiples of 101. -/
namespace DMM.JNormal2
open DMM.Bezout DMM.Bezout.Row
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
def f : Pair :=
  ⟨[],
   [⟨1,0,0,0⟩],
   (cons (cons (cons 100 nil) nil) nil),
   nil⟩
def modulus : Pair :=
  ⟨[⟨101,0,0,0⟩],
   [],
   (cons (cons (cons 1 nil) nil) nil),
   nil⟩
def witness := [f,modulus]
end DMM.JNormal2
