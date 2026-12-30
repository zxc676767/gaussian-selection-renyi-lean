import Cert8Run

/-! A wide integer check. The bit mask reads the sign positions of
all Bernstein digits simultaneously. -/
namespace Selection

def cert8Mask (B n : Nat) : Nat := (B^n-1)/(B-1)*(B/2)

def cert8Bulk (B n x : Nat) : Bool :=
  x < B^n && x &&& cert8Mask B n == 0

def cert8Wide (m : Nat) (xs : List Int) : Bool :=
  let B : Nat := 2^(m+640)
  let u := (B:Int)+1
  let y := cert8Step u ((B:Int)-1) xs
  let z := y.1 * u^(m-111)
  xs.length == 112 && xs.all (fun x => x.natAbs ≤ 10^42) &&
    111 ≤ m && m ≤ 8192 && 0 ≤ z && cert8Bulk B (m+1) z.toNat

end Selection
