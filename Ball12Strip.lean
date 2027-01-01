import Node12Data
import Ball12Def

namespace Selection

abbrev Ball12Root := ℕ × ℕ × ℕ

def ball12Entry (i j : ℕ) (u : Ball12Root) (p : Node12Pair) : Bool :=
  ball12Check (4*i-43) (4*j-43) u.1 u.2.1 u.2.2 p.1 p.2

def ball12Chunk (i : ℕ) (p : List Node12Pair) (q : List Ball12Root) (k : ℕ) : Bool :=
  (List.range 6).all fun h =>
    let j := 6*k+h
    if j < min 215 (238-i) then
      ball12Entry i j (q.getD j (0,0,0)) (p.getD j (0,0))
    else true

def ball12Strip (i : ℕ) (p : List Node12Pair) (q : List Ball12Root) : Bool :=
  (List.range 36).all (ball12Chunk i p q)

theorem ball12_list : List.range 36 =
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35] := by decide +kernel

end Selection
