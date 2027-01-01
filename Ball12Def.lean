import Nat12Run
import Mathlib.Data.Nat.Factorial.Basic

namespace Selection

/-- An integer midpoint and radius in units of 1 / (192 * 10^76). -/
structure Ball12 where
  m : ℤ
  r : ℤ

def ball12S : ℤ := 192*10^76

namespace Ball12

def plus (x y : Ball12) : Ball12 := ⟨x.m+y.m, x.r+y.r⟩
def minus (x y : Ball12) : Ball12 := ⟨x.m-y.m, x.r+y.r⟩
def times (x y : Ball12) : Ball12 :=
  ⟨x.m*y.m/ball12S, ((x.m.natAbs+x.r)*y.r + y.m.natAbs*x.r)/ball12S + 2⟩
def mulZ (x : Ball12) (z : ℤ) : Ball12 := ⟨x.m*z,x.r*z.natAbs⟩
def pad (x : Ball12) : Ball12 := ⟨x.m,x.r+1⟩
def sq (x : Ball12) := times x x
def quarter (x : Ball12) := x.sq.sq

instance : Add Ball12 := ⟨plus⟩
instance : Sub Ball12 := ⟨minus⟩
instance : Mul Ball12 := ⟨times⟩

end Ball12

def ball12Lambda : Ball12 := ⟨541622000205846035470156273498341682410288604155838902570322292842216769703833,1⟩
def ball12Nu : Ball12 := ⟨1628675039676399738621282076127823348586285360647425673794143858152803334538,1⟩
def ball12X (x : ℤ) : Ball12 := ⟨x*10^76,0⟩
def ball12Third : Ball12 := ⟨64*10^76,0⟩
def ball12Width (t : Bool) : Ball12 := if t then ⟨12*10^76,0⟩ else ⟨48*10^76,0⟩

def ball12Ratio (p m : ℕ) : Ball12 :=
  ⟨(((p:ℤ)-m)*ball12S)/((442368:ℤ)^159*(Nat.factorial 320:ℤ)),1⟩

def ball12Run (x y : ℤ) :=
  nat12Run 442368 (3*x.natAbs^2) (4*(x^2-x*y+y^2).natAbs) 160

def ball12Ray (x y : ℤ) : Ball12 :=
  let s := ball12Run x y
  (ball12Ratio s.ep s.em + (ball12Nu.mulZ (2*y-x)) * ball12Ratio s.op s.om).pad

def ball12Edge (x y : ℤ) : Ball12 :=
  let s := ball12Run x y
  ball12Lambda * (ball12Ratio s.hp s.hm + (ball12Nu.mulZ (2*y-x)) * ball12Ratio s.kp s.km).pad

def ball12P (x y : ℤ) : Ball12 :=
  ball12Third + ball12Lambda * (ball12X x * ball12Ray x y + ball12X y * ball12Ray y x)

def ball12Root (u : ℕ) : Ball12 := ⟨u,10^22⟩

def ball12Brackets (p : Ball12) (u : ℕ) : Bool := decide (
  (10:ℤ)^22 ≤ u ∧
  ((u:ℤ)-10^22)^16 ≤ (p.m-p.r)*ball12S^15 ∧
  (p.m+p.r)*ball12S^15 ≤ ((u:ℤ)+10^22)^16)

def ball12Power (d : Bool) (u : ℕ) :=
  if d then ball12Root u else (ball12Root u).quarter

def ball12Test (d : Bool) (x y a b c e f g u v w : Ball12) (n : ℕ) : Bool :=
  let z := x+y
  let W := x*y*z
  let C := y*u-z*v+x*w
  let B := (u-v)*y*z
  let D := e*f+f*g+g*e
  let L := g*y.sq*(B+C*x)+e*z.sq*(B-C*x)+f*x.sq*(B-C*(y+y+x))
  let R := W*ball12Width d*D*(b*c*u*y.sq+a*c*v*z.sq+a*b*w*x.sq)
  let N := a*b*c*L-R
  let Q := W.sq*W*a*b*c
  let V := N.mulZ (10^16)-Q.mulZ n
  decide ((V.m.natAbs:ℤ)+V.r < (Q.m.natAbs:ℤ)-Q.r)

def ball12Check (x y : ℤ) (i j k r s : ℕ) : Bool :=
  let z := x+y
  let a := ball12P x z
  let b := ball12P (-x) y
  let c := ball12P (-z) (-y)
  let e := ball12Edge z x
  let f := ball12Edge x z
  let g := ball12Edge (-y) (-z)
  let test := fun d => ball12Test d (ball12X x) (ball12X y) a b c e f g
    (ball12Power d i) (ball12Power d j) (ball12Power d k)
  ball12Brackets a i && ball12Brackets b j && ball12Brackets c k &&
    test true r && test false s

end Selection
