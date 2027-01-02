import Run18WinningBase
import Run18WinningTilt

/-! A sharp quadratic exponent by tilting all k leading opponents. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {d x r : ℝ}

theorem winning18_factor (j m : ℕ) (t : ℝ) (hd : 0 ≤ d) (hr : 0 ≤ r) (x : ℝ) :
    winning18F j m d x t ≤ exp (((j:ℝ)+1)*(r*(t-x+d) + r^2/2)) := by
  have hp := (gaussianPhi_pos (t-x+d)).le
  have he := winning18_chernoff (t-x+d) hr
  have ht := gaussianPhi_mono (le_add_of_nonneg_right (a := t-x) hd)
  have ho := pow_le_one₀ (gaussianPhi_pos t).le (gaussianPhi_le_one t) (n := m-1)
  refine le_trans (mul_le_of_le_one_right
    (mul_nonneg (pow_nonneg (gaussianPhi_pos _).le _) hp) ho) ?_
  rw [show (j:ℝ)+1 = ((j+1:ℕ):ℝ) by simp,exp_nat_mul,pow_succ]
  exact mul_le_mul (pow_le_pow_left₀ (gaussianPhi_pos _).le (ht.trans he) _) he hp
    (pow_nonneg (exp_pos _).le _)

theorem winning18_upper (j m : ℕ) (hd : 0 ≤ d) (hr : 0 ≤ r)
    (he : x-d = ((j:ℝ)+1+1)*r) :
    winning18V j m d x ≤ exp (-(((j:ℝ)+1)*((j:ℝ)+1+1)*r^2)/2) := by
  let k := (j:ℝ)+1
  let c := exp (-(k*(k+1)*r^2)/2)
  have hi := (integrable_gaussianPDFReal (k*r) 1).const_mul c
  calc
    _ ≤ ∫ t, c * gaussianPDFReal (k*r) 1 t := by
      apply integral_mono (winning18_integrable _ _ _ _) hi
      intro t
      have hh := mul_le_mul_of_nonneg_left (winning18_factor j m t hd hr x)
        (gaussianPDFReal_nonneg (0:ℝ) 1 t)
      rw [show t-x+d = t-((j:ℝ)+1+1)*r by rw [← he]; ring,winning18_square] at hh
      exact hh
    _ = _ := by rw [integral_mul_left,integral_gaussianPDFReal_eq_one _ one_ne_zero,mul_one]

end Selection
