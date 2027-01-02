import Mathlib.Tactic

/-! Move six powers of the displacement onto the two Gaussian variables. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

theorem scaleenvelope18_pow (x : ℝ) (k : ℕ) (hk : k ≤ 8) :
    |x|^k ≤ 1 + |x|^8 := by
  rcases le_total |x| 1 with h|h
  · exact (pow_le_one₀ (abs_nonneg x) h).trans (le_add_of_nonneg_right (by positivity))
  exact (pow_le_pow_right₀ h hk).trans (le_add_of_nonneg_left zero_le_one)

theorem scaleenvelope18_poly (x t : ℝ) :
    |x-t|^6 * (1 + |x|) ≤ 128 * (1+t^6) * (1+|x|^8) := by
  have he : 1 + |x| ≤ 2 * (1+|x|^8) := by
    linarith [scaleenvelope18_pow x 1 (by decide),pow_nonneg (abs_nonneg x) 8]
  have ht := abs_sub x t
  rcases le_total |x| |t| with h|h
  · calc
      _ ≤ (2*|t|)^6 * (2 * (1+|x|^8)) := mul_le_mul
        (pow_le_pow_left₀ (abs_nonneg _) (by linarith) _) he (by positivity) (by positivity)
      _ ≤ _ := by
        rw [mul_pow,Even.pow_abs (by decide : Even 6)]
        nlinarith [pow_nonneg (abs_nonneg x) 8]
  have hs : |x|^6*(1+|x|) ≤ 2*(1+|x|^8) := by
    linarith [scaleenvelope18_pow x 6 (by decide),scaleenvelope18_pow x 7 (by decide)]
  calc
    _ ≤ (2*|x|)^6 * (1+|x|) := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (by linarith) _) (by positivity)
    _ ≤ 128 * 1 * (1+|x|^8) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by norm_num))
      (by positivity)

end Selection
