import Mathlib.Data.List.Basic

namespace Selection

/-- A hexadecimal numeral parser for long, positive-base coefficients.
The elaborated term is a plain Nat literal. No arithmetic or theorem is
discharged by the parser. -/
def word17Digits (s : String) : Option ℕ := Id.run do
  let mut x : ℕ := 0
  let mut y : ℕ := 0
  let mut k : ℕ := 0
  for c in s.toList do
    let i := c.toNat
    if i < 48 || (57 < i && i < 97) || 102 < i then return none
    y := 16*y + (if i ≤ 57 then i-48 else i-87)
    k := k+4
    if k == 4096 then
      x := (x <<< 4096) + y
      k := 0
      y := 0
  return some ((x <<< k) + y)

open Lean Elab Term in
elab "word17% " n:str : term => do
  let some v := word17Digits n.getString | throwError "Expected lowercase hexadecimal digits"
  return Lean.mkRawNatLit v

end Selection
