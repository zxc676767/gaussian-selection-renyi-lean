import Mathlib.Data.List.Basic

namespace Selection

structure Nat12State where
  f : ℕ
  g : ℕ
  h : ℕ
  ep : ℕ
  em : ℕ
  op : ℕ
  om : ℕ
  hp : ℕ
  hm : ℕ
  kp : ℕ
  km : ℕ

def nat12Step (D a b j : ℕ) (s : Nat12State) : Nat12State :=
  let r := 2*j+1
  let u := r+1
  let d := D*r*u
  let e := (j+1)*s.f
  let o := s.h
  let h := r*e
  let k := u*o
  let f' := 2*a*r*s.f
  let g' := 2*b*(r+2)*s.g
  let h' := 4*(j+1)*a*s.h+2*b*s.g
  if j%2=0 then
    ⟨f',g',h',d*s.ep+e,d*s.em,d*s.op+o,d*s.om,
      d*s.hp+h,d*s.hm,d*s.kp+k,d*s.km⟩
  else
    ⟨f',g',h',d*s.ep,d*s.em+e,d*s.op,d*s.om+o,
      d*s.hp,d*s.hm+h,d*s.kp,d*s.km+k⟩

def nat12Run (D a b : ℕ) : ℕ → Nat12State
  | 0 => ⟨1,1,1,0,0,0,0,0,0,0,0⟩
  | j+1 => nat12Step D a b j (nat12Run D a b j)

end Selection
