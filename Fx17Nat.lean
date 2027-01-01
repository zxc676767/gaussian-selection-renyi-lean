import Quad17Data
import Mathlib.Data.List.Basic

/-! Kernel data for the finite Gaussian checks. A zero state means
failure and propagates through every remaining step. -/
namespace Selection

def fx17Scale : Nat := 10^180
def fx17Bias : Nat := 10^285

def fx17Tick (r a b n u : Nat) : Nat :=
  if u = 0 then 0 else
    fx17Bias + fx17Scale / (r*n+1) + a*fx17Bias / (b*(n+1)) - a*u / (b*(n+1))

def fx17Eval (r a b : Nat) : Nat → Nat → Nat
  | _, 0 => fx17Bias
  | n, len+1 => fx17Tick r a b n (fx17Eval r a b (n+1) len)


def fx17D : ℕ := 192 * 10^48
def fx17X (j i : ℕ) : ℤ := 192 * quad17U i - j*(10:ℤ)^48

def fx17Calc (r : ℕ) (x : ℤ) : ℕ :=
  fx17Eval r (x.natAbs^2) (2*fx17D^2) 0 672

def fx17C : ℤ := 398942280401432677939946059934381868475858631164934657665925
def fx17E : ℤ := 10^60 * (fx17Scale:ℤ)
def fx17N (u : ℕ) : ℤ := fx17C * ((u:ℤ)-fx17Bias)

def fx17P (x : ℤ) (v : ℕ) : ℤ := (fx17D:ℤ)*fx17E + 2*x*fx17N v
def fx17Z : ℤ := 2*(fx17D:ℤ)*fx17E

def fx17Close (z d : ℤ) (w : ℕ) : Bool :=
  let diff := 5 * (z*10^36 - (w:ℤ)*d)
  decide (0 < d ∧ -(3*d) ≤ diff ∧ diff ≤ 3*d)

def fx17Test (j i w : ℕ) : Bool :=
  let x := fx17X j i
  let v := fx17Calc 2 x
  decide (w ≤ 10^36 ∧ 0 < v) && fx17Close (fx17P x v) fx17Z w

def fx17Block (j : ℕ) (u : List ℕ) (k : ℕ) : Bool :=
  (List.range 8).all fun i => fx17Test j (8*k+i) (u.getD (8*k+i) 0)

def fx17Row (j : ℕ) (u : List ℕ) : Bool :=
  (List.range 8).all (fx17Block j u)

def fx17T (k i : ℕ) : ℤ := 192*quad17U i + (192*(k:ℤ)-2592)*quad17B

def fx17Weight (k i w : ℕ) : Bool :=
  let x := fx17T k i
  let u := fx17Calc 0 x
  let v := fx17Calc 2 x
  let p := fx17P x v
  let f := fx17N u
  decide (w ≤ 20*10^36 ∧ 0 < u ∧ 0 < v) &&
    fx17Close (quad17V i*f*(x*p+2*(fx17D:ℤ)^2*f)) (quad17B*fx17E*fx17D*p) w

def fx17WBlock (k : ℕ) (u : List ℕ) (h : ℕ) : Bool :=
  (List.range 8).all fun i => fx17Weight k (8*h+i) (u.getD (8*h+i) 0)

def fx17WRow (k : ℕ) (u : List ℕ) : Bool :=
  (List.range 8).all (fx17WBlock k u)

end Selection
