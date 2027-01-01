import Run18BinaryNormal
import Run18BinaryCentered

/-! Strict one-dimensional stop-loss comparison at each real threshold. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Selection

theorem bin18_gaussian {ι : Type*} [Fintype ι] [Nontrivial ι] (a : ι → ℝ) (z : ℝ) :
    (∫ x, max (bin18Q a x - (∫ t, bin18Q a t ∂gaussianReal 0 1) - z) 0
      ∂gaussianReal 0 1) < ∫ x, max (x-z) 0 ∂gaussianReal 0 1 := by
  obtain ⟨hu,hl⟩ := bin18_tails z
  simpa only [bin18Centered,bin18_mean.2,sub_zero] using bin18_comparison a bin18_mean.1 hu hl

end Selection
