import MillsBase

/-! Even and odd sums for the reciprocal normal score. The residual
of the first-order differential equation consists of the last term. -/
noncomputable section
open Real
namespace Selection

def gridFact (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => (2*(n+1)+k) * gridFact k n

theorem gridFact_pos (k n : ℕ) : 0 < gridFact k n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih => rw [gridFact];exact Nat.mul_pos (by omega) ih

def gridSum (k : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n+1, x => gridSum k n x + x^(2*(n+1)) / (gridFact k (n+1) : ℝ)

def gridPoly (k n : ℕ) (x : ℝ) := x^k * gridSum k n x

def gridLast (k n : ℕ) (x : ℝ) := x^(2*n+k) / (gridFact k n : ℝ)

theorem gridPoly_add (k n : ℕ) :
    gridPoly k (n+1) = fun x => gridPoly k n x + gridLast k (n+1) x := by
  funext x
  rw [gridPoly,gridSum,gridPoly,gridLast,pow_add]
  ring

theorem gridLast_deriv (k n : ℕ) (x : ℝ) :
    HasDerivAt (gridLast k (n+1)) (x * gridLast k n x) x := by
  have h : (2*((n:ℝ)+1)+k) ≠ 0 := by positivity
  have hv : (gridFact k n:ℝ) ≠ 0 := (Nat.cast_pos.mpr (gridFact_pos k n)).ne'
  convert ((hasDerivAt_id' x).pow (2*(n+1)+k)).div_const (gridFact k (n+1):ℝ) using 1
  rw [show 2*(n+1)+k-1 = 2*n+k+1 by omega,pow_succ,gridLast,gridFact]
  push_cast
  field_simp
  ring

theorem gridPoly_deriv (k n : ℕ) (x : ℝ) :
    HasDerivAt (gridPoly k n)
      (k * x^(k-1) + x*(gridPoly k n x - gridLast k n x)) x := by
  induction n with
  | zero =>
    simp only [gridPoly,gridSum,gridLast,gridFact,Nat.cast_one,div_one,Nat.mul_zero,
      zero_add,mul_one,sub_self,mul_zero,add_zero]
    rw [show gridPoly k 0 = fun y => y^k by funext y; simp [gridPoly,gridSum]]
    simpa only [mul_one] using (hasDerivAt_id' x).pow k
  | succ n ih =>
    rw [gridPoly_add]
    convert ih.add (gridLast_deriv k n x) using 1
    ring

theorem gridSum_sq (k n : ℕ) {x y : ℝ} (h : x^2 = y^2) :
    gridSum k n x = gridSum k n y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [gridSum,gridSum,ih,pow_mul,pow_mul,h]

theorem gridSum_pos (k n : ℕ) (x : ℝ) : 0 < gridSum k n x := by
  induction n with
  | zero => simp [gridSum]
  | succ n ih =>
    rw [gridSum,pow_mul]
    exact add_pos_of_pos_of_nonneg ih (by positivity)

end Selection
