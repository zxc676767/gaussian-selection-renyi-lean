import Quad17Tail
import Quad17Mesh

noncomputable section
open Set MeasureTheory
namespace Selection

theorem quad17_global {x w : ℕ → ℝ} (hq : Quad17Rule x w) (a b : ℝ) :
    |d17g a b - quad17Grid x w a b| ≤ 1/10^30 := by
  have hn (t : ℝ) : 0 ≤ quad17G a b t :=
    mul_nonneg (mul_nonneg (d17_weight_nonneg _) (gaussianPhi_pos _).le)
      (gaussianPhi_pos _).le
  have hu (t : ℝ) : quad17G a b t ≤ d17Weight t := by
    rw [quad17G,mul_assoc]
    exact mul_le_of_le_one_right (d17_weight_nonneg _)
      (mul_le_one₀ (gaussianPhi_le_one _) (gaussianPhi_pos _).le (gaussianPhi_le_one _))
  have ht := quad17_tails (f := quad17G a b) (d17_g_int a b) hn hu
  have hh := quad17_mesh hq a b
  change |(∫ t, quad17G a b t) - quad17Grid x w a b| ≤ 1/10^30
  exact (abs_sub_le _ _ _).trans ((add_le_add ht hh).trans (by norm_num))

end Selection
