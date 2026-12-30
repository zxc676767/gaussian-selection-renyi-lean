import ScoreDerivGap

/-! The logarithmic derivative as the expectation of the sum of reverse
hazard rates under a normalized, everywhere positive density. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real
namespace Selection
variable {n : ℕ} {p : Fin n → ℝ}

def gaussianReverseSum (p c : Fin n → ℝ) (v : ℝ) :=
  ∑ i ∈ positiveSupport p, gaussianOmega (v - c i)

def gaussianTilt (p c : Fin n → ℝ) (y t : ℝ) :=
  gaussianK p c t * gaussianOmega (t-y) / gaussianJ p c y

theorem gaussianTilt_pos (hp : Law p) (c : Fin n → ℝ) (y t : ℝ) :
    0 < gaussianTilt p c y t :=
  div_pos (gaussianJ_kernel_pos p c y t) (gaussianJ_pos hp c y)

theorem gaussianTilt_one (hp : Law p) (c : Fin n → ℝ) (y : ℝ) :
    (∫ t, gaussianTilt p c y t) = 1 := by
  unfold gaussianTilt
  rw [integral_div]
  exact div_self (gaussianJ_pos hp c y).ne'

theorem scoreDerivative_sum (p c : Fin n → ℝ) (y t : ℝ) :
    scoreDerivative p c y t =
      gaussianK p c (t+y) * gaussianOmega t * gaussianReverseSum p c (t+y) := by
  unfold scoreDerivative gaussianReverseSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_right_comm (gaussianK p c (t+y)), gaussianK_mul_omega
    (mem_positiveSupport.mp hi)]
  ring

theorem gaussianJ_deriv_sum (hp : Law p) (c : Fin n → ℝ) (y : ℝ) :
    deriv (gaussianJ p c) y =
      ∫ t, gaussianK p c t * gaussianOmega (t-y) * gaussianReverseSum p c t := by
  rw [(gaussianJ_integral_deriv hp c y).2.deriv]
  conv_rhs => rw [← integral_add_right_eq_self _ y]
  apply integral_congr_ae
  filter_upwards with t
  rw [scoreDerivative_sum, add_sub_cancel_right]

theorem gaussianM_mean (hp : Law p) (c : Fin n → ℝ) (x : ℝ) :
    gaussianM p c x = ∫ t, gaussianTilt p c (-x) t * gaussianReverseSum p c t := by
  rw [gaussianM, gaussianJ_deriv_sum hp c, ← integral_div]
  apply integral_congr_ae
  filter_upwards with t
  rw [gaussianTilt, div_mul_eq_mul_div]

end Selection
