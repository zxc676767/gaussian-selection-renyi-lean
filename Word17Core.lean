import Mathlib.Data.List.Basic

namespace Selection

structure Word17Data where
  x : ℕ → ℕ
  nx : ℕ → ℕ
  nz : ℕ → ℕ
  z : ℕ → ℕ
  y : ℕ → ℕ
  ny : ℕ → ℕ

abbrev Word17Triple := ℕ × ℕ × ℕ

def word17Test (p L R : ℕ) : Bool :=
  let d := ((2^384)*L*R/(2^384)^1792) % (2^384)
  decide (d ≤ p*10^80+10^80 ∧ p*10^80 ≤ d+10^80)

def word17Entry (d : Word17Data) (i j : ℕ) (p : Word17Triple) : Bool :=
  word17Test p.1 (d.x i) (d.z (i+j)) &&
  word17Test p.2.1 (d.nx i) (d.y j) &&
  word17Test p.2.2 (d.nz (i+j)) (d.ny j)

def word17Chunk (d : Word17Data) (i : ℕ) (v : List Word17Triple) (k : ℕ) : Bool :=
  (List.range 6).all fun h =>
    let j := 6*k+h
    if j < min 215 (238-i) then
      word17Entry d i j (v.getD j (0,0,0))
    else true

def word17Strip (d : Word17Data) (i : ℕ) (v : List Word17Triple) : Bool :=
  (List.range 36).all (word17Chunk d i v)

theorem word17_list : List.range 36 =
    [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35] := by decide +kernel

end Selection
