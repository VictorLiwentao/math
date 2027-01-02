import DMM.Modular

/-! Signed polynomial multipliers. The last entry clears multiples of 101. -/
namespace DMM.JNormal1
open DMM.Bezout DMM.Bezout.Row
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
def g : Pair :=
  ⟨[⟨26,0,0,0⟩],
   [],
   (cons (cons (cons 35 nil) nil) nil),
   nil⟩
def modulus : Pair :=
  ⟨[⟨101,0,0,0⟩],
   [],
   nil,
   (cons (cons (cons 9 nil) nil) nil)⟩
def witness := [g,modulus]
end DMM.JNormal1
