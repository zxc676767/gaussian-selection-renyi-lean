import GridSeries

/-! Integer evaluation of the even sums on a dyadic lattice.
All closed comparisons are checked by reduction in Lean. -/
noncomputable section
namespace Selection

def gridD : ℕ := 268435456

def gridNum (k m : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => (2*(n+1)+k) * gridD^2 * gridNum k m n + m^(2*(n+1))

def gridDen (k n : ℕ) := gridFact k n * gridD^(2*n)

theorem gridDen_pos (k n : ℕ) : 0 < gridDen k n :=
  Nat.mul_pos (gridFact_pos k n) (pow_pos (by decide : 0 < gridD) _)

theorem gridNum_eq (k m n : ℕ) {x : ℝ} (hx : (x*gridD)^2 = (m:ℝ)^2) :
    gridSum k n x * (gridDen k n:ℝ) = (gridNum k m n : ℝ) := by
  induction n with
  | zero => simp [gridSum,gridDen,gridNum,gridFact]
  | succ n ih =>
    have hd : (gridDen k (n+1):ℝ) =
        (gridDen k n:ℝ)*((2*((n:ℝ)+1)+k)*gridD^2) := by
      unfold gridDen
      rw [gridFact,show 2*(n+1) = 2*n+2 by omega,pow_add]
      push_cast
      ring
    have hv : (gridFact k (n+1):ℝ) ≠ 0 := (Nat.cast_pos.mpr (gridFact_pos _ _)).ne'
    have ht : x^(2*(n+1)) / (gridFact k (n+1):ℝ) * (gridDen k (n+1):ℝ) =
        (m:ℝ)^(2*(n+1)) := by
      unfold gridDen
      rw [Nat.cast_mul,Nat.cast_pow,← mul_assoc,div_mul_cancel₀ _ hv,← mul_pow,pow_mul,hx,pow_mul]
    rw [gridSum,add_mul,ht,hd,← mul_assoc,ih,gridNum]
    push_cast
    ring

end Selection
