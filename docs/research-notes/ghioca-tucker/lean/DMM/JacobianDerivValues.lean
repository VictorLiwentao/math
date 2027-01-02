import DMM.JacobianForms

/-! Explicit partial derivatives in integer coefficients, with X,Y,Z,W
indexed 0,1,2,3. The subsequent identities verify every coefficient
against the derivatives of the original forms. -/
namespace DMM.Specialize
open MvPolynomial
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

variable {K : Type*} [Field K]

def dQ0 (x : Fin 4 → K) : K :=
  x 3

def dQ1 (x : Fin 4 → K) : K :=
  - 2 * x 1

def dQ2 (x : Fin 4 → K) : K :=
  - 2 * x 2

def dQ3 (x : Fin 4 → K) : K :=
  x 0

def dF0 (x : Fin 4 → K) : K :=
  let X := x 0
  let Y := x 1
  let Z := x 2
  let W := x 3
  let add (a b : K) := a+b
  let mul (a b : K) := a*b
  let pw (a : K) (b : ℕ) := a^b
  let neg (a : K) := -a
  let nu (a : ℕ) : K := a
  (add (add (add (neg ((mul (nu 16) (mul (pw X 3) Y))))
     (add (mul (nu 12) (mul (pw X 3) Z))
      (mul (nu 60) (mul (pw X 2) (mul Y W)))))
    (add (add (neg ((mul (nu 30) (mul (pw X 2) (mul Z W)))))
      (mul (nu 8) (mul X (pw Y 3))))
     (add (mul (nu 12) (mul X (mul (pw Y 2) Z)))
      (neg ((mul (nu 24) (mul X (mul Y (pw Z 2)))))))))
   (add (add (add (neg ((mul (nu 4) (mul X (pw Z 3)))))
      (neg ((mul (nu 40) (mul X (mul Z (pw W 2)))))))
     (add (mul (pw Y 3) W)
      (mul (nu 75) (mul (pw Y 2) (mul Z W)))))
    (add (add (neg ((mul (nu 20) (mul Y (pw W 3)))))
      (neg ((mul (nu 24) (mul (pw Z 3) W)))))
     (add (neg ((mul (nu 10) (mul Z (pw W 3)))))
      (pw W 4)))))

abbrev dFz0 (x : Fin 4 → K) := dF0 x

def dF1 (x : Fin 4 → K) : K :=
  let X := x 0
  let Y := x 1
  let Z := x 2
  let W := x 3
  let add (a b : K) := a+b
  let mul (a b : K) := a*b
  let pw (a : K) (b : ℕ) := a^b
  let neg (a : K) := -a
  let nu (a : ℕ) : K := a
  (add (add (add (add (neg ((mul (nu 4) (pw X 4))))
      (mul (nu 20) (mul (pw X 3) W)))
     (add (mul (nu 12) (mul (pw X 2) (pw Y 2)))
      (mul (nu 12) (mul (pw X 2) (mul Y Z)))))
    (add (add (neg ((mul (nu 12) (mul (pw X 2) (pw Z 2)))))
      (mul (nu 3) (mul X (mul (pw Y 2) W))))
     (add (mul (nu 150) (mul X (mul Y (mul Z W))))
      (neg ((mul (nu 20) (mul X (pw W 3))))))))
   (add (add (add (neg ((mul (nu 5) (pw Y 4))))
      (neg ((mul (nu 20) (mul (pw Y 3) Z)))))
     (add (neg ((mul (nu 3) (mul (pw Y 2) (pw Z 2)))))
      (neg ((mul (nu 12) (mul (pw Y 2) (pw W 2)))))))
    (add (add (mul (nu 18) (mul Y (pw Z 3)))
      (mul (nu 12) (mul Y (mul Z (pw W 2)))))
     (add (neg ((mul (nu 2) (mul Y (pw W 3)))))
      (add (mul (nu 12) (mul (pw Z 2) (pw W 2)))
       (mul (nu 4) (pw W 4)))))))

abbrev dFz1 (x : Fin 4 → K) := dF1 x

def dF2 (x : Fin 4 → K) : K :=
  let X := x 0
  let Y := x 1
  let Z := x 2
  let W := x 3
  let add (a b : K) := a+b
  let mul (a b : K) := a*b
  let pw (a : K) (b : ℕ) := a^b
  let neg (a : K) := -a
  let nu (a : ℕ) : K := a
  (add (add (add (add (mul (nu 3) (pw X 4))
      (neg ((mul (nu 10) (mul (pw X 3) W)))))
     (add (mul (nu 6) (mul (pw X 2) (pw Y 2)))
      (neg ((mul (nu 24) (mul (pw X 2) (mul Y Z)))))))
    (add (add (neg ((mul (nu 6) (mul (pw X 2) (pw Z 2)))))
      (neg ((mul (nu 20) (mul (pw X 2) (pw W 2))))))
     (add (mul (nu 75) (mul X (mul (pw Y 2) W)))
      (add (neg ((mul (nu 72) (mul X (mul (pw Z 2) W)))))
       (neg ((mul (nu 10) (mul X (pw W 3)))))))))
   (add (add (add (neg ((mul (nu 5) (pw Y 4))))
      (neg ((mul (nu 2) (mul (pw Y 3) Z)))))
     (add (mul (nu 27) (mul (pw Y 2) (pw Z 2)))
      (mul (nu 6) (mul (pw Y 2) (pw W 2)))))
    (add (add (mul (nu 24) (mul Y (mul Z (pw W 2))))
      (neg ((mul (nu 10) (pw Z 4)))))
     (add (neg ((mul (nu 6) (mul (pw Z 2) (pw W 2)))))
      (add (neg ((mul (nu 2) (mul Z (pw W 3)))))
       (mul (nu 3) (pw W 4)))))))

abbrev dFz2 (x : Fin 4 → K) := dF2 x

def dF3 (x : Fin 4 → K) : K :=
  let X := x 0
  let Y := x 1
  let Z := x 2
  let W := x 3
  let add (a b : K) := a+b
  let mul (a b : K) := a*b
  let pw (a : K) (b : ℕ) := a^b
  let neg (a : K) := -a
  let nu (a : ℕ) : K := a
  (add (add (add (add (mul (nu 20) (mul (pw X 3) Y))
      (neg ((mul (nu 10) (mul (pw X 3) Z)))))
     (add (neg ((mul (nu 40) (mul (pw X 2) (mul Z W)))))
      (mul X (pw Y 3))))
    (add (add (mul (nu 75) (mul X (mul (pw Y 2) Z)))
      (neg ((mul (nu 60) (mul X (mul Y (pw W 2)))))))
     (add (neg ((mul (nu 24) (mul X (pw Z 3)))))
      (neg ((mul (nu 30) (mul X (mul Z (pw W 2)))))))))
   (add (add (add (mul (nu 4) (mul X (pw W 3)))
      (neg ((mul (nu 8) (mul (pw Y 3) W)))))
     (add (mul (nu 12) (mul (pw Y 2) (mul Z W)))
      (neg ((mul (nu 3) (mul (pw Y 2) (pw W 2)))))))
    (add (add (mul (nu 24) (mul Y (mul (pw Z 2) W)))
      (mul (nu 16) (mul Y (pw W 3))))
     (add (neg ((mul (nu 4) (mul (pw Z 3) W))))
      (add (neg ((mul (nu 3) (mul (pw Z 2) (pw W 2)))))
       (mul (nu 12) (mul Z (pw W 3))))))))

abbrev dFz3 (x : Fin 4 → K) := dF3 x

def dB0 (x : Fin 4 → K) : K :=
  let X := x 0
  let Y := x 1
  let Z := x 2
  let W := x 3
  let add (a b : K) := a+b
  let mul (a b : K) := a*b
  let pw (a : K) (b : ℕ) := a^b
  let neg (a : K) := -a
  let nu (a : ℕ) : K := a
  (add (add (add (add (add (add (mul (nu 208) (pw X 7))
        (add (neg ((mul (nu 42) (mul (pw X 6) Y))))
         (neg ((mul (nu 56) (mul (pw X 6) Z))))))
       (add (mul (nu 175) (mul (pw X 6) W))
        (add (neg ((mul (nu 144) (mul (pw X 5) (pw Y 2)))))
         (neg ((mul (nu 384) (mul (pw X 5) (mul Y Z))))))))
      (add (add (neg ((mul (nu 120) (mul (pw X 5) (mul Y W)))))
        (add (mul (nu 144) (mul (pw X 5) (pw Z 2)))
         (neg ((mul (nu 240) (mul (pw X 5) (mul Z W)))))))
       (add (add (mul (nu 3240) (mul (pw X 5) (pw W 2)))
         (neg ((mul (nu 25) (mul (pw X 4) (pw Y 3))))))
        (add (mul (nu 120) (mul (pw X 4) (mul (pw Y 2) Z)))
         (mul (nu 600) (mul (pw X 4) (mul (pw Y 2) W)))))))
     (add (add (add (mul (nu 60) (mul (pw X 4) (mul Y (pw Z 2))))
        (add (neg ((mul (nu 400) (mul (pw X 4) (mul Y (mul Z W))))))
         (mul (nu 200) (mul (pw X 4) (mul Y (pw W 2))))))
       (add (neg ((mul (nu 40) (mul (pw X 4) (pw Z 3)))))
        (add (mul (nu 800) (mul (pw X 4) (mul (pw Z 2) W)))
         (mul (nu 105) (mul (pw X 4) (pw W 3))))))
      (add (add (mul (nu 40) (mul (pw X 3) (pw Y 4)))
        (add (neg ((mul (nu 56) (mul (pw X 3) (mul (pw Y 3) Z)))))
         (mul (nu 188) (mul (pw X 3) (mul (pw Y 3) W)))))
       (add (add (mul (nu 448) (mul (pw X 3) (mul (pw Y 2) (pw Z 2))))
         (neg ((mul (nu 3296) (mul (pw X 3) (mul (pw Y 2) (pw W 2)))))))
        (add (mul (nu 56) (mul (pw X 3) (mul Y (pw Z 3))))
         (neg ((mul (nu 600) (mul (pw X 3) (mul Y (mul (pw Z 2) W)))))))))))
    (add (add (add (add (mul (nu 9856) (mul (pw X 3) (mul Y (mul Z (pw W 2)))))
        (add (neg ((mul (nu 48) (mul (pw X 3) (mul Y (pw W 3))))))
         (mul (nu 40) (mul (pw X 3) (pw Z 4)))))
       (add (mul (nu 112) (mul (pw X 3) (mul (pw Z 3) W)))
        (add (mul (nu 3296) (mul (pw X 3) (mul (pw Z 2) (pw W 2))))
         (mul (nu 136) (mul (pw X 3) (mul Z (pw W 3)))))))
      (add (add (mul (nu 4104) (mul (pw X 3) (pw W 4)))
        (add (mul (nu 27) (mul (pw X 2) (pw Y 5)))
         (neg ((mul (nu 48) (mul (pw X 2) (mul (pw Y 4) Z)))))))
       (add (add (neg ((mul (nu 1002) (mul (pw X 2) (mul (pw Y 4) W)))))
         (neg ((mul (nu 63) (mul (pw X 2) (mul (pw Y 3) (pw Z 2)))))))
        (add (mul (nu 180) (mul (pw X 2) (mul (pw Y 3) (mul Z W))))
         (neg ((mul (nu 72) (mul (pw X 2) (mul (pw Y 3) (pw W 2))))))))))
     (add (add (add (neg ((mul (nu 9) (mul (pw X 2) (mul (pw Y 2) (pw Z 3))))))
        (add (mul (nu 108) (mul (pw X 2) (mul (pw Y 2) (mul (pw Z 2) W))))
         (neg ((mul (nu 72) (mul (pw X 2) (mul (pw Y 2) (mul Z (pw W 2)))))))))
       (add (add (mul (nu 3696) (mul (pw X 2) (mul (pw Y 2) (pw W 3))))
         (mul (nu 30) (mul (pw X 2) (mul Y (pw Z 4)))))
        (add (neg ((mul (nu 12) (mul (pw X 2) (mul Y (mul (pw Z 3) W))))))
         (mul (nu 36) (mul (pw X 2) (mul Y (mul (pw Z 2) (pw W 2))))))))
      (add (add (neg ((mul (nu 138) (mul (pw X 2) (mul Y (pw W 4))))))
        (add (neg ((mul (nu 9) (mul (pw X 2) (pw Z 5)))))
         (mul (nu 966) (mul (pw X 2) (mul (pw Z 4) W)))))
       (add (add (mul (nu 24) (mul (pw X 2) (mul (pw Z 3) (pw W 2))))
         (mul (nu 3744) (mul (pw X 2) (mul (pw Z 2) (pw W 3)))))
        (add (mul (nu 84) (mul (pw X 2) (mul Z (pw W 4))))
         (mul (nu 63) (mul (pw X 2) (pw W 5)))))))))
   (add (add (add (add (add (neg ((mul (nu 32) (mul X (pw Y 6)))))
        (add (neg ((mul (nu 8) (mul X (mul (pw Y 5) Z)))))
         (mul (nu 64) (mul X (mul (pw Y 4) (pw Z 2))))))
       (add (mul (nu 1392) (mul X (mul (pw Y 4) (pw W 2))))
        (add (neg ((mul (nu 80) (mul X (mul (pw Y 3) (pw Z 3))))))
         (mul (nu 80) (mul X (mul (pw Y 3) (mul Z (pw W 2))))))))
      (add (add (neg ((mul (nu 16) (mul X (mul (pw Y 3) (pw W 3))))))
        (add (neg ((mul (nu 64) (mul X (mul (pw Y 2) (pw Z 4))))))
         (neg ((mul (nu 40) (mul X (mul (pw Y 2) (mul (pw Z 3) W))))))))
       (add (add (mul (nu 1984) (mul X (mul (pw Y 2) (mul (pw Z 2) (pw W 2)))))
         (neg ((mul (nu 24) (mul X (mul (pw Y 2) (mul Z (pw W 3))))))))
        (add (neg ((mul (nu 1568) (mul X (mul (pw Y 2) (pw W 4))))))
         (neg ((mul (nu 8) (mul X (mul Y (pw Z 5))))))))))
     (add (add (add (neg ((mul (nu 160) (mul X (mul Y (mul (pw Z 4) W))))))
        (add (neg ((mul (nu 80) (mul X (mul Y (mul (pw Z 3) (pw W 2)))))))
         (mul (nu 48) (mul X (mul Y (mul (pw Z 2) (pw W 3)))))))
       (add (neg ((mul (nu 4608) (mul X (mul Y (mul Z (pw W 4)))))))
        (add (mul (nu 32) (mul X (pw Z 6)))
         (mul (nu 40) (mul X (mul (pw Z 5) W))))))
      (add (add (mul (nu 1392) (mul X (mul (pw Z 4) (pw W 2))))
        (add (mul (nu 48) (mul X (mul (pw Z 3) (pw W 3))))
         (mul (nu 1568) (mul X (mul (pw Z 2) (pw W 4))))))
       (add (add (mul (nu 80) (mul X (mul Z (pw W 5))))
         (mul (nu 1000) (mul X (pw W 6))))
        (add (mul (nu 6) (pw Y 7))
         (mul (nu 32) (mul (pw Y 6) Z)))))))
    (add (add (add (add (mul (nu 63) (mul (pw Y 6) W))
        (add (neg ((mul (nu 36) (mul (pw Y 5) (pw Z 2)))))
         (neg ((mul (nu 150) (mul (pw Y 5) (mul Z W)))))))
       (add (mul (nu 20) (mul (pw Y 5) (pw W 2)))
        (add (neg ((mul (nu 32) (mul (pw Y 4) (pw Z 3)))))
         (neg ((mul (nu 105) (mul (pw Y 4) (mul (pw Z 2) W))))))))
      (add (add (neg ((mul (nu 80) (mul (pw Y 4) (mul Z (pw W 2))))))
        (add (neg ((mul (nu 254) (mul (pw Y 4) (pw W 3)))))
         (mul (nu 6) (mul (pw Y 3) (pw Z 4)))))
       (add (add (neg ((mul (pw Y 3) (mul (pw Z 3) W))))
         (neg ((mul (nu 20) (mul (pw Y 3) (mul (pw Z 2) (pw W 2)))))))
        (add (neg ((mul (nu 20) (mul (pw Y 3) (mul Z (pw W 3))))))
         (neg ((mul (nu 26) (mul (pw Y 3) (pw W 4)))))))))
     (add (add (add (neg ((mul (nu 105) (mul (pw Y 2) (mul (pw Z 4) W)))))
        (add (mul (nu 36) (mul (pw Y 2) (mul (pw Z 2) (pw W 3))))
         (neg ((mul (nu 150) (mul (pw Y 2) (mul Z (pw W 4))))))))
       (add (add (mul (nu 120) (mul (pw Y 2) (pw W 5)))
         (mul (nu 150) (mul Y (mul (pw Z 5) W))))
        (add (mul (nu 44) (mul Y (mul (pw Z 3) (pw W 3))))
         (mul (nu 80) (mul Y (mul Z (pw W 5)))))))
      (add (add (mul (nu 40) (mul Y (pw W 6)))
        (add (mul (nu 63) (mul (pw Z 6) W))
         (mul (nu 242) (mul (pw Z 4) (pw W 3)))))
       (add (add (mul (nu 49) (mul (pw Z 3) (pw W 4)))
         (mul (nu 160) (mul (pw Z 2) (pw W 5))))
        (add (mul (nu 20) (mul Z (pw W 6)))
         (mul (nu 23) (pw W 7)))))))))

def dB1 (x : Fin 4 → K) : K :=
  let X := x 0
  let Y := x 1
  let Z := x 2
  let W := x 3
  let add (a b : K) := a+b
  let mul (a b : K) := a*b
  let pw (a : K) (b : ℕ) := a^b
  let neg (a : K) := -a
  let nu (a : ℕ) : K := a
  (add (add (add (add (add (add (neg ((mul (nu 6) (pw X 7))))
        (add (neg ((mul (nu 48) (mul (pw X 6) Y))))
         (neg ((mul (nu 64) (mul (pw X 6) Z))))))
       (add (neg ((mul (nu 20) (mul (pw X 6) W))))
        (add (neg ((mul (nu 15) (mul (pw X 5) (pw Y 2)))))
         (mul (nu 48) (mul (pw X 5) (mul Y Z))))))
      (add (add (mul (nu 240) (mul (pw X 5) (mul Y W)))
        (add (mul (nu 12) (mul (pw X 5) (pw Z 2)))
         (neg ((mul (nu 80) (mul (pw X 5) (mul Z W)))))))
       (add (add (mul (nu 40) (mul (pw X 5) (pw W 2)))
         (mul (nu 40) (mul (pw X 4) (pw Y 3))))
        (add (neg ((mul (nu 42) (mul (pw X 4) (mul (pw Y 2) Z)))))
         (mul (nu 141) (mul (pw X 4) (mul (pw Y 2) W)))))))
     (add (add (add (mul (nu 224) (mul (pw X 4) (mul Y (pw Z 2))))
        (add (neg ((mul (nu 1648) (mul (pw X 4) (mul Y (pw W 2))))))
         (mul (nu 14) (mul (pw X 4) (pw Z 3)))))
       (add (neg ((mul (nu 150) (mul (pw X 4) (mul (pw Z 2) W)))))
        (add (mul (nu 2464) (mul (pw X 4) (mul Z (pw W 2))))
         (neg ((mul (nu 12) (mul (pw X 4) (pw W 3))))))))
      (add (add (mul (nu 45) (mul (pw X 3) (pw Y 4)))
        (add (neg ((mul (nu 64) (mul (pw X 3) (mul (pw Y 3) Z)))))
         (neg ((mul (nu 1336) (mul (pw X 3) (mul (pw Y 3) W)))))))
       (add (add (neg ((mul (nu 63) (mul (pw X 3) (mul (pw Y 2) (pw Z 2))))))
         (mul (nu 180) (mul (pw X 3) (mul (pw Y 2) (mul Z W)))))
        (add (neg ((mul (nu 72) (mul (pw X 3) (mul (pw Y 2) (pw W 2))))))
         (neg ((mul (nu 6) (mul (pw X 3) (mul Y (pw Z 3)))))))))))
    (add (add (add (add (mul (nu 72) (mul (pw X 3) (mul Y (mul (pw Z 2) W))))
        (add (neg ((mul (nu 48) (mul (pw X 3) (mul Y (mul Z (pw W 2)))))))
         (mul (nu 2464) (mul (pw X 3) (mul Y (pw W 3))))))
       (add (mul (nu 10) (mul (pw X 3) (pw Z 4)))
        (add (neg ((mul (nu 4) (mul (pw X 3) (mul (pw Z 3) W)))))
         (mul (nu 12) (mul (pw X 3) (mul (pw Z 2) (pw W 2)))))))
      (add (add (neg ((mul (nu 46) (mul (pw X 3) (pw W 4)))))
        (add (neg ((mul (nu 96) (mul (pw X 2) (pw Y 5)))))
         (neg ((mul (nu 20) (mul (pw X 2) (mul (pw Y 4) Z)))))))
       (add (add (mul (nu 128) (mul (pw X 2) (mul (pw Y 3) (pw Z 2))))
         (mul (nu 2784) (mul (pw X 2) (mul (pw Y 3) (pw W 2)))))
        (add (neg ((mul (nu 120) (mul (pw X 2) (mul (pw Y 2) (pw Z 3))))))
         (mul (nu 120) (mul (pw X 2) (mul (pw Y 2) (mul Z (pw W 2)))))))))
     (add (add (add (neg ((mul (nu 24) (mul (pw X 2) (mul (pw Y 2) (pw W 3))))))
        (add (neg ((mul (nu 64) (mul (pw X 2) (mul Y (pw Z 4))))))
         (neg ((mul (nu 40) (mul (pw X 2) (mul Y (mul (pw Z 3) W))))))))
       (add (mul (nu 1984) (mul (pw X 2) (mul Y (mul (pw Z 2) (pw W 2)))))
        (add (neg ((mul (nu 24) (mul (pw X 2) (mul Y (mul Z (pw W 3)))))))
         (neg ((mul (nu 1568) (mul (pw X 2) (mul Y (pw W 4)))))))))
      (add (add (neg ((mul (nu 4) (mul (pw X 2) (pw Z 5)))))
        (add (neg ((mul (nu 80) (mul (pw X 2) (mul (pw Z 4) W)))))
         (neg ((mul (nu 40) (mul (pw X 2) (mul (pw Z 3) (pw W 2))))))))
       (add (add (mul (nu 24) (mul (pw X 2) (mul (pw Z 2) (pw W 3))))
         (neg ((mul (nu 2304) (mul (pw X 2) (mul Z (pw W 4)))))))
        (add (mul (nu 42) (mul X (pw Y 6)))
         (mul (nu 192) (mul X (mul (pw Y 5) Z)))))))))
   (add (add (add (add (add (mul (nu 378) (mul X (mul (pw Y 5) W)))
        (add (neg ((mul (nu 180) (mul X (mul (pw Y 4) (pw Z 2))))))
         (neg ((mul (nu 750) (mul X (mul (pw Y 4) (mul Z W))))))))
       (add (mul (nu 100) (mul X (mul (pw Y 4) (pw W 2))))
        (add (neg ((mul (nu 128) (mul X (mul (pw Y 3) (pw Z 3))))))
         (neg ((mul (nu 420) (mul X (mul (pw Y 3) (mul (pw Z 2) W)))))))))
      (add (add (neg ((mul (nu 320) (mul X (mul (pw Y 3) (mul Z (pw W 2)))))))
        (add (neg ((mul (nu 1016) (mul X (mul (pw Y 3) (pw W 3))))))
         (mul (nu 18) (mul X (mul (pw Y 2) (pw Z 4))))))
       (add (add (neg ((mul (nu 3) (mul X (mul (pw Y 2) (mul (pw Z 3) W))))))
         (neg ((mul (nu 60) (mul X (mul (pw Y 2) (mul (pw Z 2) (pw W 2))))))))
        (add (neg ((mul (nu 60) (mul X (mul (pw Y 2) (mul Z (pw W 3)))))))
         (neg ((mul (nu 78) (mul X (mul (pw Y 2) (pw W 4))))))))))
     (add (add (add (neg ((mul (nu 210) (mul X (mul Y (mul (pw Z 4) W))))))
        (add (mul (nu 72) (mul X (mul Y (mul (pw Z 2) (pw W 3)))))
         (neg ((mul (nu 300) (mul X (mul Y (mul Z (pw W 4)))))))))
       (add (mul (nu 240) (mul X (mul Y (pw W 5))))
        (add (mul (nu 150) (mul X (mul (pw Z 5) W)))
         (mul (nu 44) (mul X (mul (pw Z 3) (pw W 3)))))))
      (add (add (mul (nu 80) (mul X (mul Z (pw W 5))))
        (add (mul (nu 40) (mul X (pw W 6)))
         (mul (nu 40) (pw Y 7))))
       (add (add (mul (nu 70) (mul (pw Y 6) Z))
         (neg ((mul (nu 84) (mul (pw Y 5) (pw Z 2))))))
        (add (neg ((mul (nu 105) (mul (pw Y 4) (pw Z 3)))))
         (neg ((mul (nu 100) (mul (pw Y 4) (mul Z (pw W 2)))))))))))
    (add (add (add (add (mul (nu 5) (mul (pw Y 4) (pw W 3)))
        (add (mul (nu 104) (mul (pw Y 3) (pw Z 4)))
         (neg ((mul (nu 24) (mul (pw Y 3) (mul (pw Z 3) W)))))))
       (add (neg ((mul (nu 64) (mul (pw Y 3) (mul (pw Z 2) (pw W 2))))))
        (add (mul (nu 40) (mul (pw Y 3) (mul Z (pw W 3))))
         (mul (nu 24) (mul (pw Y 3) (pw W 4))))))
      (add (add (mul (nu 69) (mul (pw Y 2) (pw Z 5)))
        (add (mul (nu 96) (mul (pw Y 2) (mul (pw Z 4) W)))
         (mul (nu 168) (mul (pw Y 2) (mul (pw Z 3) (pw W 2))))))
       (add (add (mul (nu 3) (mul (pw Y 2) (mul (pw Z 2) (pw W 3))))
         (neg ((mul (nu 186) (mul (pw Y 2) (mul Z (pw W 4)))))))
        (add (mul (nu 24) (mul (pw Y 2) (pw W 5)))
         (neg ((mul (nu 28) (mul Y (pw Z 6)))))))))
     (add (add (add (mul (nu 72) (mul Y (mul (pw Z 5) W)))
        (add (mul (nu 32) (mul Y (mul (pw Z 4) (pw W 2))))
         (neg ((mul (nu 46) (mul Y (mul (pw Z 3) (pw W 3))))))))
       (add (add (mul (nu 80) (mul Y (mul (pw Z 2) (pw W 4))))
         (neg ((mul (nu 24) (mul Y (mul Z (pw W 5)))))))
        (add (neg ((mul (nu 28) (mul Y (pw W 6)))))
         (neg ((mul (nu 10) (pw Z 7)))))))
      (add (add (neg ((mul (nu 32) (mul (pw Z 6) W))))
        (add (neg ((mul (nu 20) (mul (pw Z 5) (pw W 2)))))
         (neg ((mul (nu 16) (mul (pw Z 4) (pw W 3)))))))
       (add (add (mul (nu 62) (mul (pw Z 3) (pw W 4)))
         (neg ((mul (nu 24) (mul (pw Z 2) (pw W 5))))))
        (add (mul (nu 96) (mul Z (pw W 6)))
         (neg ((mul (nu 8) (pw W 7)))))))))))

def dB2 (x : Fin 4 → K) : K :=
  let X := x 0
  let Y := x 1
  let Z := x 2
  let W := x 3
  let add (a b : K) := a+b
  let mul (a b : K) := a*b
  let pw (a : K) (b : ℕ) := a^b
  let neg (a : K) := -a
  let nu (a : ℕ) : K := a
  (add (add (add (add (add (add (neg ((mul (nu 8) (pw X 7))))
        (add (neg ((mul (nu 64) (mul (pw X 6) Y))))
         (mul (nu 48) (mul (pw X 6) Z))))
       (add (neg ((mul (nu 40) (mul (pw X 6) W))))
        (add (mul (nu 24) (mul (pw X 5) (pw Y 2)))
         (mul (nu 24) (mul (pw X 5) (mul Y Z))))))
      (add (add (neg ((mul (nu 80) (mul (pw X 5) (mul Y W)))))
        (add (neg ((mul (nu 24) (mul (pw X 5) (pw Z 2)))))
         (mul (nu 320) (mul (pw X 5) (mul Z W)))))
       (add (add (neg ((mul (nu 14) (mul (pw X 4) (pw Y 3)))))
         (mul (nu 224) (mul (pw X 4) (mul (pw Y 2) Z))))
        (add (mul (nu 42) (mul (pw X 4) (mul Y (pw Z 2))))
         (neg ((mul (nu 300) (mul (pw X 4) (mul Y (mul Z W))))))))))
     (add (add (add (mul (nu 2464) (mul (pw X 4) (mul Y (pw W 2))))
        (add (mul (nu 40) (mul (pw X 4) (pw Z 3)))
         (mul (nu 84) (mul (pw X 4) (mul (pw Z 2) W)))))
       (add (mul (nu 1648) (mul (pw X 4) (mul Z (pw W 2))))
        (add (mul (nu 34) (mul (pw X 4) (pw W 3)))
         (neg ((mul (nu 16) (mul (pw X 3) (pw Y 4))))))))
      (add (add (neg ((mul (nu 42) (mul (pw X 3) (mul (pw Y 3) Z)))))
        (add (mul (nu 60) (mul (pw X 3) (mul (pw Y 3) W)))
         (neg ((mul (nu 9) (mul (pw X 3) (mul (pw Y 2) (pw Z 2))))))))
       (add (add (mul (nu 72) (mul (pw X 3) (mul (pw Y 2) (mul Z W))))
         (neg ((mul (nu 24) (mul (pw X 3) (mul (pw Y 2) (pw W 2)))))))
        (add (mul (nu 40) (mul (pw X 3) (mul Y (pw Z 3))))
         (neg ((mul (nu 12) (mul (pw X 3) (mul Y (mul (pw Z 2) W)))))))))))
    (add (add (add (add (mul (nu 24) (mul (pw X 3) (mul Y (mul Z (pw W 2)))))
        (add (neg ((mul (nu 15) (mul (pw X 3) (pw Z 4)))))
         (mul (nu 1288) (mul (pw X 3) (mul (pw Z 3) W)))))
       (add (mul (nu 24) (mul (pw X 3) (mul (pw Z 2) (pw W 2))))
        (add (mul (nu 2496) (mul (pw X 3) (mul Z (pw W 3))))
         (mul (nu 28) (mul (pw X 3) (pw W 4))))))
      (add (add (neg ((mul (nu 4) (mul (pw X 2) (pw Y 5)))))
        (add (mul (nu 64) (mul (pw X 2) (mul (pw Y 4) Z)))
         (neg ((mul (nu 120) (mul (pw X 2) (mul (pw Y 3) (pw Z 2))))))))
       (add (add (mul (nu 40) (mul (pw X 2) (mul (pw Y 3) (pw W 2))))
         (neg ((mul (nu 128) (mul (pw X 2) (mul (pw Y 2) (pw Z 3)))))))
        (add (neg ((mul (nu 60) (mul (pw X 2) (mul (pw Y 2) (mul (pw Z 2) W))))))
         (mul (nu 1984) (mul (pw X 2) (mul (pw Y 2) (mul Z (pw W 2)))))))))
     (add (add (add (neg ((mul (nu 12) (mul (pw X 2) (mul (pw Y 2) (pw W 3))))))
        (add (neg ((mul (nu 20) (mul (pw X 2) (mul Y (pw Z 4))))))
         (neg ((mul (nu 320) (mul (pw X 2) (mul Y (mul (pw Z 3) W))))))))
       (add (neg ((mul (nu 120) (mul (pw X 2) (mul Y (mul (pw Z 2) (pw W 2)))))))
        (add (mul (nu 48) (mul (pw X 2) (mul Y (mul Z (pw W 3)))))
         (neg ((mul (nu 2304) (mul (pw X 2) (mul Y (pw W 4)))))))))
      (add (add (mul (nu 96) (mul (pw X 2) (pw Z 5)))
        (add (mul (nu 100) (mul (pw X 2) (mul (pw Z 4) W)))
         (mul (nu 2784) (mul (pw X 2) (mul (pw Z 3) (pw W 2))))))
       (add (add (mul (nu 72) (mul (pw X 2) (mul (pw Z 2) (pw W 3))))
         (mul (nu 1568) (mul (pw X 2) (mul Z (pw W 4)))))
        (add (mul (nu 40) (mul (pw X 2) (pw W 5)))
         (mul (nu 32) (mul X (pw Y 6)))))))))
   (add (add (add (add (add (neg ((mul (nu 72) (mul X (mul (pw Y 5) Z)))))
        (add (neg ((mul (nu 150) (mul X (mul (pw Y 5) W)))))
         (neg ((mul (nu 96) (mul X (mul (pw Y 4) (pw Z 2))))))))
       (add (neg ((mul (nu 210) (mul X (mul (pw Y 4) (mul Z W))))))
        (add (neg ((mul (nu 80) (mul X (mul (pw Y 4) (pw W 2))))))
         (mul (nu 24) (mul X (mul (pw Y 3) (pw Z 3)))))))
      (add (add (neg ((mul (nu 3) (mul X (mul (pw Y 3) (mul (pw Z 2) W))))))
        (add (neg ((mul (nu 40) (mul X (mul (pw Y 3) (mul Z (pw W 2)))))))
         (neg ((mul (nu 20) (mul X (mul (pw Y 3) (pw W 3))))))))
       (add (add (neg ((mul (nu 420) (mul X (mul (pw Y 2) (mul (pw Z 3) W))))))
         (mul (nu 72) (mul X (mul (pw Y 2) (mul Z (pw W 3))))))
        (add (neg ((mul (nu 150) (mul X (mul (pw Y 2) (pw W 4))))))
         (mul (nu 750) (mul X (mul Y (mul (pw Z 4) W))))))))
     (add (add (add (mul (nu 132) (mul X (mul Y (mul (pw Z 2) (pw W 3)))))
        (add (mul (nu 80) (mul X (mul Y (pw W 5))))
         (mul (nu 378) (mul X (mul (pw Z 5) W)))))
       (add (mul (nu 968) (mul X (mul (pw Z 3) (pw W 3))))
        (add (mul (nu 147) (mul X (mul (pw Z 2) (pw W 4))))
         (mul (nu 320) (mul X (mul Z (pw W 5)))))))
      (add (add (mul (nu 20) (mul X (pw W 6)))
        (add (mul (nu 10) (pw Y 7))
         (neg ((mul (nu 28) (mul (pw Y 6) Z))))))
       (add (add (neg ((mul (nu 63) (mul (pw Y 5) (pw Z 2)))))
         (neg ((mul (nu 20) (mul (pw Y 5) (pw W 2))))))
        (add (mul (nu 104) (mul (pw Y 4) (pw Z 3)))
         (neg ((mul (nu 18) (mul (pw Y 4) (mul (pw Z 2) W))))))))))
    (add (add (add (add (neg ((mul (nu 32) (mul (pw Y 4) (mul Z (pw W 2))))))
        (add (mul (nu 10) (mul (pw Y 4) (pw W 3)))
         (mul (nu 115) (mul (pw Y 3) (pw Z 4)))))
       (add (mul (nu 128) (mul (pw Y 3) (mul (pw Z 3) W)))
        (add (mul (nu 168) (mul (pw Y 3) (mul (pw Z 2) (pw W 2))))
         (mul (nu 2) (mul (pw Y 3) (mul Z (pw W 3)))))))
      (add (add (neg ((mul (nu 62) (mul (pw Y 3) (pw W 4)))))
        (add (neg ((mul (nu 84) (mul (pw Y 2) (pw Z 5)))))
         (mul (nu 180) (mul (pw Y 2) (mul (pw Z 4) W)))))
       (add (add (mul (nu 64) (mul (pw Y 2) (mul (pw Z 3) (pw W 2))))
         (neg ((mul (nu 69) (mul (pw Y 2) (mul (pw Z 2) (pw W 3)))))))
        (add (mul (nu 80) (mul (pw Y 2) (mul Z (pw W 4))))
         (neg ((mul (nu 12) (mul (pw Y 2) (pw W 5)))))))))
     (add (add (add (neg ((mul (nu 70) (mul Y (pw Z 6)))))
        (add (neg ((mul (nu 192) (mul Y (mul (pw Z 5) W)))))
         (neg ((mul (nu 100) (mul Y (mul (pw Z 4) (pw W 2))))))))
       (add (add (neg ((mul (nu 64) (mul Y (mul (pw Z 3) (pw W 3))))))
         (mul (nu 186) (mul Y (mul (pw Z 2) (pw W 4)))))
        (add (neg ((mul (nu 48) (mul Y (mul Z (pw W 5))))))
         (mul (nu 96) (mul Y (pw W 6))))))
      (add (add (mul (nu 40) (pw Z 7))
        (add (neg ((mul (nu 42) (mul (pw Z 6) W))))
         (mul (nu 35) (mul (pw Z 4) (pw W 3)))))
       (add (add (mul (nu 24) (mul (pw Z 3) (pw W 4)))
         (mul (nu 15) (mul (pw Z 2) (pw W 5))))
        (add (mul (nu 36) (mul Z (pw W 6)))
         (neg ((mul (nu 6) (pw W 7)))))))))))

def dB3 (x : Fin 4 → K) : K :=
  let X := x 0
  let Y := x 1
  let Z := x 2
  let W := x 3
  let add (a b : K) := a+b
  let mul (a b : K) := a*b
  let pw (a : K) (b : ℕ) := a^b
  let neg (a : K) := -a
  let nu (a : ℕ) : K := a
  (add (add (add (add (add (add (mul (nu 25) (pw X 7))
        (add (neg ((mul (nu 20) (mul (pw X 6) Y))))
         (neg ((mul (nu 40) (mul (pw X 6) Z))))))
       (add (mul (nu 1080) (mul (pw X 6) W))
        (add (mul (nu 120) (mul (pw X 5) (pw Y 2)))
         (neg ((mul (nu 80) (mul (pw X 5) (mul Y Z))))))))
      (add (add (mul (nu 80) (mul (pw X 5) (mul Y W)))
        (add (mul (nu 160) (mul (pw X 5) (pw Z 2)))
         (mul (nu 63) (mul (pw X 5) (pw W 2)))))
       (add (add (mul (nu 47) (mul (pw X 4) (pw Y 3)))
         (neg ((mul (nu 1648) (mul (pw X 4) (mul (pw Y 2) W))))))
        (add (neg ((mul (nu 150) (mul (pw X 4) (mul Y (pw Z 2))))))
         (mul (nu 4928) (mul (pw X 4) (mul Y (mul Z W))))))))
     (add (add (add (neg ((mul (nu 36) (mul (pw X 4) (mul Y (pw W 2))))))
        (add (mul (nu 28) (mul (pw X 4) (pw Z 3)))
         (mul (nu 1648) (mul (pw X 4) (mul (pw Z 2) W)))))
       (add (mul (nu 102) (mul (pw X 4) (mul Z (pw W 2))))
        (add (mul (nu 4104) (mul (pw X 4) (pw W 3)))
         (neg ((mul (nu 334) (mul (pw X 3) (pw Y 4))))))))
      (add (add (mul (nu 60) (mul (pw X 3) (mul (pw Y 3) Z)))
        (add (neg ((mul (nu 48) (mul (pw X 3) (mul (pw Y 3) W)))))
         (mul (nu 36) (mul (pw X 3) (mul (pw Y 2) (pw Z 2))))))
       (add (add (neg ((mul (nu 48) (mul (pw X 3) (mul (pw Y 2) (mul Z W))))))
         (mul (nu 3696) (mul (pw X 3) (mul (pw Y 2) (pw W 2)))))
        (add (neg ((mul (nu 4) (mul (pw X 3) (mul Y (pw Z 3))))))
         (mul (nu 24) (mul (pw X 3) (mul Y (mul (pw Z 2) W)))))))))
    (add (add (add (add (neg ((mul (nu 184) (mul (pw X 3) (mul Y (pw W 3))))))
        (add (mul (nu 322) (mul (pw X 3) (pw Z 4)))
         (mul (nu 16) (mul (pw X 3) (mul (pw Z 3) W)))))
       (add (mul (nu 3744) (mul (pw X 3) (mul (pw Z 2) (pw W 2))))
        (add (mul (nu 112) (mul (pw X 3) (mul Z (pw W 3))))
         (mul (nu 105) (mul (pw X 3) (pw W 4))))))
      (add (add (mul (nu 1392) (mul (pw X 2) (mul (pw Y 4) W)))
        (add (mul (nu 80) (mul (pw X 2) (mul (pw Y 3) (mul Z W))))
         (neg ((mul (nu 24) (mul (pw X 2) (mul (pw Y 3) (pw W 2))))))))
       (add (add (neg ((mul (nu 20) (mul (pw X 2) (mul (pw Y 2) (pw Z 3))))))
         (mul (nu 1984) (mul (pw X 2) (mul (pw Y 2) (mul (pw Z 2) W)))))
        (add (neg ((mul (nu 36) (mul (pw X 2) (mul (pw Y 2) (mul Z (pw W 2)))))))
         (neg ((mul (nu 3136) (mul (pw X 2) (mul (pw Y 2) (pw W 3))))))))))
     (add (add (add (neg ((mul (nu 80) (mul (pw X 2) (mul Y (pw Z 4))))))
        (add (neg ((mul (nu 80) (mul (pw X 2) (mul Y (mul (pw Z 3) W))))))
         (mul (nu 72) (mul (pw X 2) (mul Y (mul (pw Z 2) (pw W 2)))))))
       (add (neg ((mul (nu 9216) (mul (pw X 2) (mul Y (mul Z (pw W 3)))))))
        (add (mul (nu 20) (mul (pw X 2) (pw Z 5)))
         (mul (nu 1392) (mul (pw X 2) (mul (pw Z 4) W))))))
      (add (add (mul (nu 72) (mul (pw X 2) (mul (pw Z 3) (pw W 2))))
        (add (mul (nu 3136) (mul (pw X 2) (mul (pw Z 2) (pw W 3))))
         (mul (nu 200) (mul (pw X 2) (mul Z (pw W 4))))))
       (add (add (mul (nu 3000) (mul (pw X 2) (pw W 5)))
         (mul (nu 63) (mul X (pw Y 6))))
        (add (neg ((mul (nu 150) (mul X (mul (pw Y 5) Z)))))
         (mul (nu 40) (mul X (mul (pw Y 5) W)))))))))
   (add (add (add (add (add (neg ((mul (nu 105) (mul X (mul (pw Y 4) (pw Z 2))))))
        (add (neg ((mul (nu 160) (mul X (mul (pw Y 4) (mul Z W))))))
         (neg ((mul (nu 762) (mul X (mul (pw Y 4) (pw W 2))))))))
       (add (neg ((mul X (mul (pw Y 3) (pw Z 3)))))
        (add (neg ((mul (nu 40) (mul X (mul (pw Y 3) (mul (pw Z 2) W))))))
         (neg ((mul (nu 60) (mul X (mul (pw Y 3) (mul Z (pw W 2))))))))))
      (add (add (neg ((mul (nu 104) (mul X (mul (pw Y 3) (pw W 3))))))
        (add (neg ((mul (nu 105) (mul X (mul (pw Y 2) (pw Z 4))))))
         (mul (nu 108) (mul X (mul (pw Y 2) (mul (pw Z 2) (pw W 2)))))))
       (add (add (neg ((mul (nu 600) (mul X (mul (pw Y 2) (mul Z (pw W 3)))))))
         (mul (nu 600) (mul X (mul (pw Y 2) (pw W 4)))))
        (add (mul (nu 150) (mul X (mul Y (pw Z 5))))
         (mul (nu 132) (mul X (mul Y (mul (pw Z 3) (pw W 2)))))))))
     (add (add (add (mul (nu 400) (mul X (mul Y (mul Z (pw W 4)))))
        (add (mul (nu 240) (mul X (mul Y (pw W 5))))
         (mul (nu 63) (mul X (pw Z 6)))))
       (add (mul (nu 726) (mul X (mul (pw Z 4) (pw W 2))))
        (add (mul (nu 196) (mul X (mul (pw Z 3) (pw W 3))))
         (mul (nu 800) (mul X (mul (pw Z 2) (pw W 4)))))))
      (add (add (mul (nu 120) (mul X (mul Z (pw W 5))))
        (add (mul (nu 161) (mul X (pw W 6)))
         (neg ((mul (nu 40) (mul (pw Y 5) (mul Z W)))))))
       (add (add (mul (nu 3) (mul (pw Y 5) (pw W 2)))
         (neg ((mul (nu 6) (mul (pw Y 4) (pw Z 3))))))
        (add (neg ((mul (nu 32) (mul (pw Y 4) (mul (pw Z 2) W)))))
         (mul (nu 30) (mul (pw Y 4) (mul Z (pw W 2)))))))))
    (add (add (add (add (mul (nu 24) (mul (pw Y 4) (pw W 3)))
        (add (mul (nu 32) (mul (pw Y 3) (pw Z 4)))
         (mul (nu 112) (mul (pw Y 3) (mul (pw Z 3) W)))))
       (add (mul (nu 3) (mul (pw Y 3) (mul (pw Z 2) (pw W 2))))
        (add (neg ((mul (nu 248) (mul (pw Y 3) (mul Z (pw W 3))))))
         (mul (nu 40) (mul (pw Y 3) (pw W 4))))))
      (add (add (mul (nu 36) (mul (pw Y 2) (pw Z 5)))
        (add (mul (nu 32) (mul (pw Y 2) (mul (pw Z 4) W)))
         (neg ((mul (nu 69) (mul (pw Y 2) (mul (pw Z 3) (pw W 2))))))))
       (add (add (mul (nu 160) (mul (pw Y 2) (mul (pw Z 2) (pw W 3))))
         (neg ((mul (nu 60) (mul (pw Y 2) (mul Z (pw W 4)))))))
        (add (neg ((mul (nu 84) (mul (pw Y 2) (pw W 5)))))
         (neg ((mul (nu 32) (mul Y (pw Z 6)))))))))
     (add (add (add (neg ((mul (nu 40) (mul Y (mul (pw Z 5) W)))))
        (add (neg ((mul (nu 48) (mul Y (mul (pw Z 4) (pw W 2))))))
         (mul (nu 248) (mul Y (mul (pw Z 3) (pw W 3))))))
       (add (neg ((mul (nu 120) (mul Y (mul (pw Z 2) (pw W 4))))))
        (add (mul (nu 576) (mul Y (mul Z (pw W 5))))
         (neg ((mul (nu 56) (mul Y (pw W 6))))))))
      (add (add (neg ((mul (nu 6) (pw Z 7))))
        (add (mul (nu 21) (mul (pw Z 5) (pw W 2)))
         (mul (nu 24) (mul (pw Z 4) (pw W 3)))))
       (add (add (mul (nu 25) (mul (pw Z 3) (pw W 4)))
         (mul (nu 108) (mul (pw Z 2) (pw W 5))))
        (add (neg ((mul (nu 42) (mul Z (pw W 6)))))
         (mul (nu 192) (pw W 7)))))))))


end
end DMM.Specialize
