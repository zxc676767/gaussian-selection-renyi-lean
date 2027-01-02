import Run18ScoreMeanMoment
import Run18ScoreOddsResult

/-! A sharp upper bound on the actual score of the runner-up, up to an error that decays exponentially in its gap to the leader. -/
noncomputable section
open SharpGap MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {p v : Fin n → ℝ} {i j k : Fin n} {a h x u t y z d : ℝ}
variable {ι : Type*} {F : Filter ι} {f g : ι → ℝ}

theorem PriceSolution.scoremean18_raw (hs : PriceSolution a h p v)
    (hi : 0 < p i) (hj : 0 < p j) (hne : i ≠ j) (he : v i-v j = x) :
    gaussianM p v (-v j) * p j ≤ scoreodds18B x * (scoremean18S x + exp (4-x)) := by
  have ht := ((scoremean18_limit (scoremean18S x)).add_const (exp (4-x))).const_mul
    (scoreodds18B x)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact hs.scoremean18_moment hi hj hne he hu

theorem PriceSolution.scoremean18_result (hs : PriceSolution a h p v) (ha : 1 < a)
    (hi : 0 < p i) (hj : 0 < p j) (hne : i ≠ j)
    (ho : ∀ k, k ≠ i → p k ≤ p j) (he : v i-v j = x) :
    gaussianM p v (-v j) * (1 - (n:ℝ)*exp (4-x)) ≤ scoremean18S x + exp (4-x) := by
  have hm := (hs.scoreodds18_result ha hi hj hne ho he).1
  have ht := hs.scoremean18_raw hi hj hne he
  have hg : 0 ≤ gaussianM p v (-v j) := by
    rw [← (near_first hs.law v (-v j)).2]
    exact integral_nonneg fun t => mul_nonneg
      (div_pos (mul_pos (long_K_pos _ _ _) (gaussianOmega_pos _))
        (gaussianJ_pos hs.law _ _)).le (millsL_pos _).le
  apply le_of_mul_le_mul_left _ (scoreodds18_pos x)
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hm hg).trans ht

end Selection
