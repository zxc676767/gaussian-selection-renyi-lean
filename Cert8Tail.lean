import GridSeries

/-! Tail estimates for the two Taylor polynomials used to evaluate
Gaussian quantities at all arguments of the quadrature. -/
noncomputable section
namespace Selection

set_option maxRecDepth 12000 in
set_option exponentiation.threshold 10000 in
set_option maxHeartbeats 3000000 in
theorem cert8_factorial (k : ℕ) (hk : k = 0 ∨ k = 1) :
    36^(2*2400+k) * 10^280 ≤ gridFact k 2400 := by
  rcases hk with rfl|rfl <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem cert8_grid_tail (k : ℕ) (hk : k = 0 ∨ k = 1) {x : ℝ} (hx : |x| ≤ 36) :
    |gridLast k 2400 x| ≤ 1 / 10^280 := by
  have hp := gridFact_pos k 2400
  have hr : (36:ℝ)^(2*2400+k)*10^280 ≤ gridFact k 2400 := by
    exact_mod_cast cert8_factorial k hk
  have h := pow_le_pow_left₀ (abs_nonneg _) hx (2*2400+k)
  unfold gridLast
  rw [abs_div,abs_pow,abs_of_pos (show 0 < (gridFact k 2400:ℝ) from Nat.cast_pos.mpr hp),
    div_le_div_iff₀ (Nat.cast_pos.mpr hp) (by norm_num),one_mul]
  exact (mul_le_mul_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 10^280)).trans hr

theorem cert8_denom (n : ℕ) : gridFact 0 n ≤ gridFact 1 n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [gridFact,gridFact]
    exact Nat.mul_le_mul (by omega) ih

theorem cert8_even (n : ℕ) (x : ℝ) : gridSum 1 n x ≤ gridSum 0 n x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [gridSum,gridSum,pow_mul]
    exact add_le_add ih (div_le_div_of_nonneg_left (by positivity)
      (Nat.cast_pos.mpr (gridFact_pos ..)) (Nat.cast_le.mpr (cert8_denom _)))

def cert8Seed (n : ℕ) : ℝ := 36*gridSum 1 n (-36)/gridSum 0 n (-36)

def cert8Inv (n : ℕ) (x : ℝ) : ℝ := cert8Seed n * gridPoly 0 n x + gridPoly 1 n x

theorem cert8_seed (n : ℕ) : |cert8Seed n| ≤ 36 := by
  have he := gridSum_pos 0 n (-36)
  have ho := gridSum_pos 1 n (-36)
  rw [cert8Seed,abs_of_pos (by positivity),div_le_iff₀ he]
  exact mul_le_mul_of_nonneg_left (cert8_even n _) (by norm_num)

theorem cert8_inv_init (n : ℕ) : cert8Inv n (-36) = 0 := by
  simp only [cert8Inv,cert8Seed,gridPoly,pow_zero,one_mul,pow_one,
    div_mul_cancel₀ _ (gridSum_pos ..).ne']
  ring

theorem cert8_inv_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (cert8Inv n) (1 + x*cert8Inv n x -
      x*(cert8Seed n * gridLast 0 n x + gridLast 1 n x)) x := by
  convert ((gridPoly_deriv 0 n x).const_mul (cert8Seed n)).add (gridPoly_deriv 1 n x) using 1
  unfold cert8Inv
  norm_num
  ring

end Selection
