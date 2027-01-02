import Run18LowBandAverage
import Run18LowBandBudget
import Run18LowBandLine

/-! A one-sided parameter test for the middle score that does not
require separate integration of the observation and its hazard. -/
noncomputable section
open SharpGap MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {p v : Fin n → ℝ} {i j : Fin n} {a h x u : ℝ}

theorem PriceSolution.lowband18_point (hs : PriceSolution a h p v)
    (hi : 0 < p i) (hj : 0 < p j) (hne : i ≠ j)
    (hx : 0 ≤ x) (he : v i-v j = x) (hu : 1 ≤ u) (t : ℝ) :
    nearDensity p v (-v j) t * (1+u*(millsL t-(x/2+2+u))) ≤
      lowband18Tilt x u (x/2+1+u) t / p j := by
  have hd : 0 ≤ nearDensity p v (-v j) t :=
    (div_pos (mul_pos (long_K_pos _ _ _) (gaussianOmega_pos _)) (gaussianJ_pos hs.law _ _)).le
  apply le_trans (mul_le_mul_of_nonneg_left (lowband18_line hx hu t) hd)
  rw [le_div_iff₀ hj,← lowband18_tilt,mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  rw [← he,neg_sub]
  exact hs.lowband18_density hi hj hne t

theorem PriceSolution.lowband18_score (hs : PriceSolution a h p v) (ha : 1 < a)
    (hn : 3 ≤ n) (hj : 0 < p j) (hli : p j < p i)
    (ho : ∀ k, k ≠ i → p k ≤ p j) :
    gaussianM p v (-v j) ≤ (v i-v j)/2+2+√(2*log (↑(n-1 : ℕ):ℝ)) := by
  have hi := hj.trans hli
  have hne : i ≠ j := fun e => hli.ne (congrArg p e.symm)
  have hx := (sub_pos.mpr (hs.ordered ha hj hli)).le
  have hr : 2 ≤ (↑(n-1 : ℕ):ℝ) := by exact_mod_cast (show 2 ≤ n-1 by omega)
  obtain ⟨hu,hu'⟩ := lowband18_scale hr
  have hp := hs.lowband18_tail hi hj hne ho
  rw [← neg_sub (v i) (v j)] at hp
  have hv := zero_lt_one.trans_le hu
  have ht := lowband18_budget (by linarith only [hr] : 0 < (↑(n-1 : ℕ):ℝ)) hj hx hv hu' hp
  exact lowband18_average hs.law hv ht.1 ht.2 (hs.lowband18_point hi hj hne hx rfl hu)

end Selection
