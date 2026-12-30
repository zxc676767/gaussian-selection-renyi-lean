/-! Fixed integer arithmetic for three rational subintervals.
Polynomials are packed as their evaluation at a large radix. A separate
bound on the signed coefficients will make each digit unambiguous. -/
namespace Selection

def cert8Step (K T : Int) : List Int → Int × Int × Int
  | [] => (0,1,T)
  | x::xs =>
    let r := cert8Step K T xs
    (K*r.1+x*r.2.1,r.2.2,2*T*r.2.2-K^2*r.2.1)

def cert8B : Nat := 2^500

def cert8Pos : Nat → Nat → Bool
  | 0, x => x == 0
  | n+1, x => x%cert8B < cert8B/2 && cert8Pos n (x/cert8B)

def cert8Direct (a b : Int) (xs : List Int) : Bool :=
  let y := cert8Step (2*(1+(cert8B:Int))) (a+b*(cert8B:Int)) xs
  0 ≤ y.1 && cert8Pos 88 y.1.toNat

def cert8Test (xs : List Int) : Bool :=
  xs.length == 88 && xs.all (fun x => x.natAbs ≤ 10^32) &&
    cert8Direct (-2) 0 xs && cert8Direct 0 1 xs && cert8Direct 1 2 xs

end Selection
