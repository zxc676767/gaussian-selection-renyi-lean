import Run18ScoreOddsProduct
import Run18ScoreOddsTilt

/-! Sandwich the actual unnormalized density for the runner-up between the binary density and the same density minus a tilted error. -/
noncomputable section
open SharpGap MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {p v : Fin n → ℝ} {i j k : Fin n} {a h x u t y z d : ℝ}
variable {ι : Type*} {F : Filter ι} {f g : ι → ℝ}

theorem PriceSolution.scoreodds18_density (hs : PriceSolution a h p v) (ha : 1 < a)
    (hi : 0 < p i) (hj : 0 < p j) (hne : i ≠ j)
    (ho : ∀ k, k ≠ i → p k ≤ p j) (he : v i - v j = x) (t : ℝ) :
    cross (-x) t - nearDensity p v (-v j) t * p j ≤
      (n:ℝ) * lowband18Tilt x (-2) 1 t := by
  have hc : 0 ≤ cross (-x) t :=
    mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPhi_pos _).le
  have hr := hs.scoreodds18_rest ha hj ho t
  have hd : nearDensity p v (-v j) t * p j =
      cross (-x) t * restWeight p v j i (t+v j) := by
    rw [nearDensity,neg_neg,← hs.mass j hj,div_mul_cancel₀ _ hj.ne',sub_neg_eq_add]
    rw [← he,neg_sub]
    simpa only [pairKernel_eq,add_sub_cancel_right] using
      (pairKernel_rest v hj hi hne.symm (t+v j)).symm
  rw [hd,←scoreodds18_tilt]
  linarith only [mul_le_mul_of_nonneg_left hr hc]

end Selection
