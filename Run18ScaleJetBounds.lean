import Run18ScaleJetBase

/-! Elementary inequalities for the derivative terms in a product. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {f g : ℝ → ℝ → ℝ} {A B : ℝ}

variable {x y z w : ℝ}

theorem scalejet18_add (hx : z * |x| ≤ A) (hy : z * |y| ≤ B) (hz : 0 ≤ z) :
    z * |x+y| ≤ A+B :=
  (mul_le_mul_of_nonneg_left (abs_add_le x y) hz).trans
    ((mul_add z _ _).trans_le (add_le_add hx hy))

theorem scalejet18_factor (hx : z * |x| ≤ A) (hy : |y| ≤ 1) (hz : 0 ≤ z) :
    z * |x*y| ≤ A := by
  rw [abs_mul,← mul_assoc]
  exact (mul_le_of_le_one_right (mul_nonneg hz (abs_nonneg _)) hy).trans hx

theorem scalejet18_cross (hf : ScaleJet18 f A) (hg : ScaleJet18 g B) (t d : ℝ) :
    d^6 * |deriv (f t) d * deriv (g t) d| ≤ A * B * (1+t^6) := by
  rw [abs_mul,← mul_assoc,mul_right_comm A B]
  exact mul_le_mul (hf.first t d) (hg.slope t d) (abs_nonneg _)
    (mul_nonneg hf.pos (by positivity))

end Selection
