import Run18TwinSecantResult

/-! Identify the Gaussian winning probability and the reward at the uniform point in the signed parameter. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory ProbabilityTheory
variable {x y a b : ℝ} {f w : ℝ → ℝ}

def masscost18F (m : ℕ) (d : ℝ) := ∫ t : ℝ, gaussianPDFReal 0 1 (t-d) * gaussianPhi t ^ m

theorem masscost18_kernel (m : ℕ) :
    masscost18F m = orbit11A 1 0 m (1/2) := by
  funext d
  rw [masscost18F,orbit11A,orbit11J]
  conv_lhs => rw [← integral_add_right_eq_self _ d]
  apply integral_congr_ae
  filter_upwards with t
  simp only [orbit11D,pow_zero,pow_one,mul_one,add_sub_cancel_right,sub_zero,gaussianOmega]
  field_simp [(gaussianPhi_pos t).ne']
  ring

theorem masscost18_regular (m : ℕ) (d : ℝ) : AnalyticAt ℝ (masscost18F m) d := by
  rw [masscost18_kernel,scalesmooth18_a zero_lt_one]
  exact scalemix18_analytic _ _ _ _ _ _ _

theorem masscost18_strict (hm : 0 < m) : StrictMono (masscost18F m) := by
  rw [masscost18_kernel]
  exact (twinlevel18_shape zero_lt_one hm).first_strict

theorem masscost18_origin (m : ℕ) :
    twinray18W 1 m 0 = orbit11UniformWidth (1+m) := by
  simp only [twinray18W,upper17Moment,neg_zero,sub_zero,orbit11D,add_zero,pow_zero,
    mul_one,pow_one,orbit11UniformWidth,pow_add,Nat.cast_add]
  ring

end Selection
