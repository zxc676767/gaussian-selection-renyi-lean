import Run18ShannonLog

/-! Gaussian exponential tilting in the two directions. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


theorem winning18_density (r t : ℝ) :
    gaussianPDFReal 0 1 t = exp (r*t+r^2/2) * gaussianPDFReal (-r) 1 t := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_left_comm (exp _), ← Real.exp_add]
  ring_nf

theorem winning18_chernoff (x : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    gaussianPhi x ≤ exp (r*x+r^2/2) := by
  have hi := (integrable_gaussianPDFReal (-r) 1).const_mul (exp (r*x+r^2/2))
  rw [gaussianPhi_density]
  calc
    _ ≤ ∫ t in Iio x, exp (r*x+r^2/2) * gaussianPDFReal (-r) 1 t := by
      apply setIntegral_mono_on (integrable_gaussianPDFReal _ _).integrableOn
        hi.integrableOn measurableSet_Iio
      intro t ht
      rw [winning18_density r t]
      exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
        (add_le_add (mul_le_mul_of_nonneg_left (le_of_lt ht) hr) le_rfl))
        (gaussianPDFReal_nonneg _ _ _)
    _ ≤ ∫ t, exp (r*x+r^2/2) * gaussianPDFReal (-r) 1 t :=
      setIntegral_le_integral hi (ae_of_all _ fun _ => mul_nonneg (exp_pos _).le
        (gaussianPDFReal_nonneg _ _ _))
    _ = _ := by rw [integral_mul_left, integral_gaussianPDFReal_eq_one (-r) one_ne_zero,mul_one]

theorem winning18_square (k r t : ℝ) :
    gaussianPDFReal 0 1 t * exp (k*(r*(t-(k+1)*r)+r^2/2)) =
      exp (-(k*(k+1)*r^2)/2) * gaussianPDFReal (k*r) 1 t := by
  rw [winning18_density (-(k*r)) t,neg_neg,mul_right_comm,← Real.exp_add]
  ring_nf

end Selection
