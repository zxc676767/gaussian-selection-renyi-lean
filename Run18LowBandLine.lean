import Run18LowBandMills

/-! For a negative observation the affine lower bound to the
exponential can be made nonpositive. This avoids any separate
conditional moment estimate on the negative half line. -/
noncomputable section
open SharpGap MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {p v : Fin n → ℝ} {i j : Fin n} {a h x u : ℝ}

theorem lowband18_line (hx : 0 ≤ x) (hu : 1 ≤ u) (t : ℝ) :
    1+u*(millsL t-(x/2+2+u)) ≤ exp (u*(t-(x/2+1+u))) := by
  have hp : 0 ≤ u := by linarith
  rcases le_total 0 t with h|h
  · have ho := (gaussianOmega_strictAnti.antitone h).trans lowband18_at_zero
    apply le_trans _ (add_one_le_exp _)
    unfold millsL
    linarith only [mul_le_mul_of_nonneg_left ho hp]
  have hl : millsL t ≤ 1 := (millsL_strict.monotone h).trans (by
    simpa only [millsL,zero_add] using lowband18_at_zero)
  have hneg : millsL t-(x/2+2+u) ≤ -1 := by linarith only [hl,hx,hu]
  apply le_trans _ (exp_pos _).le
  linarith only [hu,mul_le_mul_of_nonneg_left hneg hp]

theorem lowband18_scale {r : ℝ} (hr : 2 ≤ r) :
    1 ≤ √(2*log r) ∧ (√(2*log r))^2 = 2*log r := by
  have ht : 1 ≤ 2*log r := by
    linarith only [Real.log_two_gt_d9,log_le_log (by norm_num) hr]
  have hn := zero_le_one.trans ht
  exact ⟨(le_sqrt zero_le_one hn).mpr (by simpa only [one_pow] using ht),sq_sqrt hn⟩

end Selection
