import Run18ShannonLog

/-! A label trails j leaders by x and one other label by x-d.
The remaining m-1 labels are tied with it. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


def winning18F (j m : ℕ) (d x t : ℝ) :=
  gaussianPhi (t-x)^j * gaussianPhi (t-x+d) * gaussianPhi t^(m-1)

def winning18V (j m : ℕ) (d x : ℝ) :=
  ∫ t, gaussianPDFReal 0 1 t * winning18F j m d x t

theorem winning18_pos (j m : ℕ) (d x t : ℝ) : 0 < winning18F j m d x t :=
  mul_pos (mul_pos (pow_pos (gaussianPhi_pos _) _) (gaussianPhi_pos _))
    (pow_pos (gaussianPhi_pos _) _)

theorem winning18_one (j m : ℕ) (d x t : ℝ) : winning18F j m d x t ≤ 1 :=
  mul_le_one₀ (mul_le_one₀ (pow_le_one₀ (gaussianPhi_pos _).le (gaussianPhi_le_one _))
    (gaussianPhi_pos _).le (gaussianPhi_le_one _)) (pow_nonneg (gaussianPhi_pos _).le _)
      (pow_le_one₀ (gaussianPhi_pos _).le (gaussianPhi_le_one _))

theorem winning18_integrable (j m : ℕ) (d x : ℝ) :
    Integrable (fun t => gaussianPDFReal 0 1 t * winning18F j m d x t) := by
  have hc : Continuous gaussianPhi := continuous_iff_continuousAt.mpr
    (fun t => (gaussianPhi_deriv t).continuousAt)
  have hf : Continuous (winning18F j m d x) := by
    unfold winning18F
    exact (((hc.comp (continuous_id.sub continuous_const)).pow _).mul
      (hc.comp ((continuous_id.sub continuous_const).add continuous_const))).mul (hc.pow _)
  apply (integrable_gaussianPDFReal 0 1).mono'
    ((integrable_gaussianPDFReal 0 1).aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards with t
  have ht := gaussianPDFReal_nonneg (0:ℝ) 1 t
  rw [Pi.mul_apply,Real.norm_of_nonneg (mul_nonneg ht (winning18_pos _ _ _ _ _).le)]
  exact mul_le_of_le_one_right ht (winning18_one _ _ _ _ _)

end Selection
