import MaxKernel
import MillsTailIntegral
import MillsMixture
import MillsSqrtMean

/-! A strictly convex square root for the actual product score, on any
positive face. Both sides of the unbounded integral swap are integrable. -/
noncomputable section
open MeasureTheory Real Set
namespace Selection
variable {n : ℕ} {p : Fin n → ℝ}

theorem maxKernel_tail (hp : Law p) (v : Fin n → ℝ) (y : ℝ) (x : Fin n → ℝ) :
    (∫ t, maxKernel hp v y t x) = normalLoss (supportMax hp v x-y) := by
  rw [← mills_tail_integral, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with t
  simp only [maxKernel, indicator, mem_Ioi]

theorem gaussianJ_mixture (hp : Law p) (v : Fin n → ℝ) (y : ℝ) :
    gaussianJ p v y = ∫ x, normalLoss (supportMax hp v x-y) ∂gaussianSpace n := by
  have he := integral_integral_swap (f := maxKernel hp v y) (maxKernel_integrable hp v y)
  simp_rw [maxKernel_slice hp v y, maxKernel_tail hp v y] at he
  exact he

theorem maxLoss_integrable (hp : Law p) (v : Fin n → ℝ) (y : ℝ) :
    Integrable (fun x => normalLoss (supportMax hp v x-y)) (gaussianSpace n) := by
  apply Integrable.of_integral_ne_zero
  rw [← gaussianJ_mixture]
  exact (gaussianJ_pos hp v y).ne'

theorem gaussianJ_sqrt_strictConvex (hp : Law p) (v : Fin n → ℝ) :
    StrictConvexOn ℝ Set.univ (fun x => √(gaussianJ p v x)) := by
  simp_rw [gaussianJ_mixture hp v]
  exact normalLoss_sqrt_integral_strictConvex (maxLoss_integrable hp v)

variable {α h : ℝ} {v : Fin n → ℝ}

theorem PriceSolution.two_high (hs : PriceSolution α h p v) (ha : 3/2 ≤ α) :
    (positiveMasses p).card ≤ 2 :=
  hs.two_of_sqrt_strictConvex ha (gaussianJ_sqrt_strictConvex hs.law v)

end Selection
