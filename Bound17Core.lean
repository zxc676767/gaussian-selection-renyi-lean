import Ball12Def

namespace Selection

def bound17Width (d : Bool) : Ball12 :=
  if d then ⟨24*10^76,0⟩ else ⟨48*10^76,0⟩

def bound17Power (d : Bool) (u : ℕ) :=
  if d then (ball12Root u).sq else (ball12Root u).quarter

/-- e, f, g enclose the three profile derivatives. -/
def bound17Test (d : Bool) (x y a b c e f g u v w : Ball12) (n : ℕ) : Bool :=
  let z := x+y
  let W := x*y*z
  let C := y*u-z*v+x*w
  let B := (u-v)*y*z
  let D := e*f*g
  let L := (f*g)*y.sq*(B+C*x)+(e*g)*z.sq*(B-C*x)+(e*f)*x.sq*(B-C*(y+y+x))
  let R := W*bound17Width d*D*(b*c*u*y.sq+a*c*v*z.sq+a*b*w*x.sq)
  let N := a*b*c*L-R
  let Q := W.sq*W*a*b*c
  let V := N.mulZ (10^10)-Q.mulZ n
  decide ((V.m.natAbs:ℤ)+V.r < (Q.m.natAbs:ℤ)-Q.r)

def bound17Check (x y : ℤ) (i j k : ℕ) (e f g : Ball12) (r s : ℕ) : Bool :=
  let z := x+y
  let a := ball12P x z
  let b := ball12P (-x) y
  let c := ball12P (-z) (-y)
  let test := fun d => bound17Test d (ball12X x) (ball12X y) a b c e f g
    (bound17Power d i) (bound17Power d j) (bound17Power d k)
  ball12Brackets a i && ball12Brackets b j && ball12Brackets c k &&
    test true r && test false s


/-- The encoded profile approximations have scale 10⁻²⁸. -/
def bound17Box (p : ℕ) : Ball12 := ⟨(p:ℤ)*192*10^48,2*192*10^48⟩

abbrev Bound17Triple := ℕ × ℕ × ℕ

def bound17Entry (i j : ℕ) (v u : Bound17Triple) (p : ℕ × ℕ) : Bool :=
  bound17Check (4*i-43) (4*j-43) u.1 u.2.1 u.2.2
    (bound17Box v.1) (bound17Box v.2.1) (bound17Box v.2.2) p.1 p.2

def bound17Chunk (i : ℕ) (v u : List Bound17Triple) (p : List (ℕ × ℕ)) (k : ℕ) : Bool :=
    (List.range 6).all fun h =>
      let j := 6*k+h
      if j < min 215 (238-i) then
        bound17Entry i j (v.getD j (0,0,0)) (u.getD j (0,0,0)) (p.getD j (0,0))
      else true

def bound17Strip (i : ℕ) (v u : List Bound17Triple) (p : List (ℕ × ℕ)) : Bool :=
  (List.range 36).all (bound17Chunk i v u p)

theorem bound17_list : List.range 36 =
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35] := by decide +kernel

end Selection
