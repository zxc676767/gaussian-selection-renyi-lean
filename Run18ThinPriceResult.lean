import Run18ThinPriceGap

/-! A tail probability condition on each follower gives an overlap bound with the actual number of positive followers. -/
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace Selection

variable {n : ℕ} {p c : Fin n → ℝ} {i j k : Fin n} {L t z x s : ℝ}

theorem thinprice18_cost (hL : 1 ≤ L) :
    star18R L ≤ 2 * exp (-(L^2)/3) := by
  have hl := zero_lt_one.trans_le hL
  rw [star18R,div_le_iff₀ (by positivity : 0 < 2*(L/3))]
  apply le_trans (b := exp (-(L^2)/3))
  · exact exp_le_exp.mpr (by linarith)
  have hs := mul_le_mul_of_nonneg_right hL (exp_pos (-(L^2)/3)).le
  linarith only [hs,exp_pos (-(L^2)/3)]

theorem thinprice18_result [NeZero n] (hp : Law p) (hj : 0 < p j) (hz : 1 ≤ z)
    (hs : ∀ i ∈ star18Set p j, p i ≤ x)
    (he : x + ((star18Set p j).card : ℝ) * exp (-((√2*z)^2)/3) < gaussianPhi (-z)) :
    star18Cost p j - gaussianWidth p ∈ Icc 0
      (((star18Set p j).card : ℝ)^2 * (2 * exp (-((√2*z)^2)/3))) := by
  have hz' := zero_lt_one.trans_le hz
  have hL : 1 ≤ √2*z :=
    one_le_mul_of_one_le_of_one_le (by norm_num) hz
  obtain ⟨c,hc,hlo,hhi⟩ := star18_sandwich hp hj
  refine ⟨hlo,(hhi.trans (star18_sum (zero_lt_one.trans_le hL)
    (thinprice18_gap hp hz' hc hs he))).trans ?_⟩
  apply mul_le_mul _ (thinprice18_cost hL) (by unfold star18R; positivity) (by positivity)
  rw [star18Pairs,sq]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le _ 1)) (by positivity)

end Selection
