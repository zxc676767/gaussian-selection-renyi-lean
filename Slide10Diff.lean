import Slide10Raw

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem slide10_initial (x k K : ℝ) (g : ℝ → ℝ) :
    slide10Raw μ x k K g 0 = ∫ t, g t ∂μ := by
  simp only [slide10Raw,slide10_zero,mul_one]

theorem slide10_mass (x k K : ℝ) :
    slide10Raw μ x k K (fun _ => 1) 0 = 1 := by
  simp [slide10_initial]

theorem slide10_start (x k K : ℝ) (g : ℝ → ℝ) :
    slide10Moment μ x k K g 0 = ∫ t, g t ∂μ := by
  rw [slide10Moment,slide10_mass,slide10_initial,div_one]

theorem slide10_diff (hi : Act9Finite μ) (x : ℝ) {k K : ℝ} (hk : 0 ≤ k)
    (hK : 0 ≤ K) {g : ℝ → ℝ} (hg : Pg9 g) :
    HasDerivAt (slide10Moment μ x k K g)
      ((∫ t, g t ∂μ) * (∫ t, k*slide10W x t-K*slide10H x t ∂μ) -
        ∫ t, g t*(k*slide10W x t-K*slide10H x t) ∂μ) 0 := by
  have hd := slide10_raw_diff hi x hk hK hg
  have he := slide10_raw_diff hi x hk hK (Pg9.cn 1)
  convert hd.div he (by rw [slide10_mass];exact one_ne_zero) using 1
  simp [slide10_initial]
  ring

end Selection
