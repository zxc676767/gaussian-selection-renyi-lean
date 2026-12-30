import Cert8Bulk

/-! Compressed local Taylor models for the Gaussian score.
The table is untrusted. The tests concern the differential residual,
endpoint agreement and positivity, independently of its construction. -/
namespace Selection

def cert8Rad : Nat := 2^432
def cert8Mid : Nat := 2^431
def cert8Scale : Nat := 10^125
def cert8Base : Nat := 2^1024
def cert8Limit : Nat := 10^180

def cert8Head (p : Nat) : Int := (p%cert8Rad:Int)-cert8Mid

def cert8List (p : Nat) : Nat → List Int
  | 0 => []
  | n+1 => cert8Head (p / cert8Rad^n) :: cert8List p n

def cert8Local (p : Nat) := (cert8List p 39).reverse

def cert8Jet (b : Int) : List Int → Int × Int
  | [] => (0,0)
  | x::xs =>
    let a := cert8Jet b xs
    (x+b*a.1,a.1+b*a.2)

def cert8Negative : List Int → Int
  | [] => 0
  | x::xs => min x 0 + cert8Negative xs

def cert8BulkInt (z : Int) : Bool :=
  0 ≤ z && cert8Bulk cert8Base 77 z.toNat

def cert8Residual (c : Int) (xs : List Int) : Int :=
  let b : Int := cert8Base
  let d : Int := cert8Scale
  let a := cert8Jet b xs
  1024*d*a.2 + d*(c+b)*a.1 + 32*a.1^2

def cert8Offset : Nat := cert8Limit * ((cert8Base^77-1)/(cert8Base-1))

def cert8Verify (c : Int) (p q : Nat) : Bool :=
  let xs := cert8Local p
  let r := cert8Residual c xs
  0 ≤ cert8Head p + cert8Negative xs.tail &&
  xs.sum == cert8Head q &&
  cert8BulkInt ((cert8Offset:Int)+r) && cert8BulkInt ((cert8Offset:Int)-r)

def cert8Batch (f : Nat → Nat) (j : Nat) : Nat → Bool
  | 0 => true
  | n+1 => cert8Batch f j n &&
    cert8Verify ((j+n:Int)-736) (f (j+n)) (f (j+n+1))

end Selection
