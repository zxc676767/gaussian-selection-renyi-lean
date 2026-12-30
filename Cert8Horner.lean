import Cert8Local

/-! Natural-number, fixed-point Horner evaluation of the packed score.
At degree n the offset is n times the middle digit. -/
namespace Selection

def cert8DenX : Nat := 10^100

def cert8DigitsUp (p : Nat) : Nat → List Int
  | 0 => []
  | n+1 => cert8Head p :: cert8DigitsUp (p/cert8Rad) n

def cert8Horner (p z : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => p%cert8Rad +
    ((cert8DenX-z)*(n*cert8Mid)+z*cert8Horner (p/cert8Rad) z n)/cert8DenX

def cert8H (p z : Nat) : Int :=
  ((cert8Horner p z 39 : Nat) : Int) - (39:Nat)*cert8Mid

theorem cert8_digits_tail (p n : Nat) :
    cert8List p (n+1) = cert8List (p/cert8Rad) n ++ [cert8Head p] := by
  induction n with
  | zero => simp [cert8List]
  | succ n ih =>
    rw [cert8List,ih,cert8List,List.cons_append,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm cert8Rad]

theorem cert8_digits_up (p n : Nat) :
    (cert8List p n).reverse = cert8DigitsUp p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => rw [cert8_digits_tail,List.reverse_append,ih];rfl

end Selection
