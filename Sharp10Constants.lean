import Cert8Geom
import Sharp10Form

/-! Rational enclosures of the order parameter and the two explicit
moments used to tune the margin. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Selection
variable {n k : ℕ} {p v : Fin n → ℝ} {x y z κ β α : ℝ}


def sharp10Gi := cert8Bracket 76980035891949 76980035891951 (10^14)
def sharp10C0i := cert8Bracket 41349667156634 41349667156635 (10^14)
def sharp10IBi := cert8Bracket 236327180120735 236327180120736 (10^14)

theorem sharp10_sqrt3 : √(3:ℝ) ∈ Icc (1.7320508075688772:ℝ) 1.7320508075688774 := by
  constructor
  · nlinarith only [sq_sqrt (by norm_num : (0:ℝ) ≤ 3),sqrt_nonneg (3:ℝ)]
  nlinarith only [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem sharp10_gi : Cert8In sharp10Gi sharp10g := by
  have he : sharp10g = 4/(3*√3) := by unfold sharp10g triadOrder; ring
  rw [he]
  refine cert8_bracket (by norm_num) ?_ ?_
  · rw [le_div_iff₀ (by positivity)]
    push_cast
    linarith only [sharp10_sqrt3.2]
  rw [div_le_iff₀ (by positivity)]
  push_cast
  linarith only [sharp10_sqrt3.1]

theorem sharp10_C0i : Cert8In sharp10C0i (9/(4*π*√3)) := by
  have h1 := mul_le_mul pi_gt_d20.le sharp10_sqrt3.1 (by norm_num) pi_pos.le
  have h2 := mul_le_mul pi_lt_d20.le sharp10_sqrt3.2 (sqrt_nonneg _) (by norm_num)
  refine cert8_bracket (by norm_num) ?_ ?_
  · rw [le_div_iff₀ (by positivity)]
    push_cast
    linarith only [h2]
  rw [div_le_iff₀ (by positivity)]
  push_cast
  linarith only [h1]

theorem sharp10_IBi : Cert8In sharp10IBi (4*√π/3) := by
  have h1 : 1.7724538509055159 ≤ √π := by
    nlinarith only [sq_sqrt pi_pos.le,sqrt_nonneg π,pi_gt_d20]
  have h2 : √π ≤ 1.7724538509055161 := by nlinarith only [sq_sqrt pi_pos.le,pi_lt_d20]
  refine cert8_bracket (by norm_num) ?_ ?_
  · push_cast
    linarith only [h1]
  push_cast
  linarith only [h2]

theorem sharp10_one : Cert8In (cert8BoxConst 1) 1 := by
  simpa only [Int.cast_one] using cert8_box_const 1

theorem sharp10_two : Cert8In (cert8BoxConst 2) 2 := by
  simpa only [Int.cast_ofNat] using cert8_box_const 2

theorem sharp10_three : Cert8In (cert8BoxConst 3) 3 := by
  simpa only [Int.cast_ofNat] using cert8_box_const 3

theorem sharp10_four : Cert8In (cert8BoxConst 4) 4 := by
  simpa only [Int.cast_ofNat] using cert8_box_const 4

theorem sharp10_eps (k : ℕ) : Cert8In (cert8BoxRat 1 (10^k)) (1/(10:ℝ)^k) := by
  simpa only [Int.cast_one,Int.cast_pow,Int.cast_ofNat] using
    cert8_box_rat 1 (10^k) (by positivity)

end Selection
