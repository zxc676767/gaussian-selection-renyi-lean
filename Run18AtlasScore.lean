import Run18DaggerSize
import Jump18First

/-! An explicit cutoff with the sharp exponent. The floor cutoff is
no larger than the sufficient ceiling cutoff in the statement. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

def atlas18V (b : ℝ) := √(dagger18Z/b)
def atlas18Size (b : ℝ) := atlas18V b * √(2*π) * exp ((atlas18V b)^2/2)
def atlas18R (b : ℝ) := 1 + ⌈atlas18Size b⌉₊
def atlas18K (b : ℝ) := max 1 ⌊atlas18Size b⌋₊

variable {n : ℕ} [NeZero n] {b h : ℝ} {p : Fin n → ℝ}

theorem atlas18_ceiling (b : ℝ) : atlas18K b ≤ atlas18R b := by
  rw [atlas18K,atlas18R]
  have hs : ⌊atlas18Size b⌋₊ ≤ ⌈atlas18Size b⌉₊ := Nat.floor_le_ceil _
  omega

theorem atlas18_score {S : ℝ} (hb : 0 < b) (hs : 0 < S) (he : b*S^2 ≤ dagger18Z) :
    S*√(2*π)*exp (S^2/2) ≤ atlas18Size b := by
  have hh := (le_div_iff₀ hb).mpr ((mul_comm (S^2) b).trans_le he)
  have hv := sqrt_le_sqrt hh
  rw [sqrt_sq hs.le] at hv
  have hx : S ≤ atlas18V b := hv
  unfold atlas18Size
  exact mul_le_mul (mul_le_mul_of_nonneg_right hx (sqrt_nonneg _))
    (exp_le_exp.mpr (div_le_div_of_nonneg_right (pow_le_pow_left₀ hs.le hx _) (by norm_num)))
    (exp_pos _).le (mul_nonneg (hs.le.trans hx) (sqrt_nonneg _))

theorem atlas18_support (hb : 0 < b) (hp : Orbit11Opt false (1+b) h p) (he : ¬ smallEnd p) :
    (positiveSupport p).card ≤ ⌊atlas18Size b⌋₊ := by
  obtain ⟨S,hs,hu,hc⟩ := dagger18_score (show 1 < 1+b by linarith only [hb]) hp he
  rw [show 1+b-1 = b by ring] at hu
  exact Nat.le_floor (hc.trans (atlas18_score hb hs hu))

end Selection
