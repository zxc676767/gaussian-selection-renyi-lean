import LongRatio
import ThresholdLift

/-! Elementary exponential comparison for translates of the binary
winning probability. The same Mills bound controls the score. -/
noncomputable section
open SharpGap MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {p v : Fin n → ℝ} {i j : Fin n} {a h x u : ℝ}

theorem lowband18_at_zero : gaussianOmega 0 ≤ 1 := by
  rw [long_omega_zero,div_le_iff₀ (by positivity : 0 < √(2*π)),one_mul]
  exact (le_sqrt (by norm_num) (by positivity)).mpr (by linarith only [pi_gt_three])

theorem lowband18_mills (hx : 0 ≤ x) : gaussianOmega (-x) ≤ x+1 := by
  have hm := millsL_strict.monotone (neg_nonpos.mpr hx)
  unfold millsL at hm
  linarith only [hm,lowband18_at_zero]

theorem lowband18_log {y z : ℝ} (hyz : y < z) :
    log (gaussianPhi z) - log (gaussianPhi y) ≤ gaussianOmega y * (z-y) := by
  have hd (t : ℝ) : HasDerivAt (fun r => log (gaussianPhi r)) (gaussianOmega t) t :=
    (gaussianPhi_deriv t).log (gaussianPhi_pos t).ne'
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope _ _ hyz
    (continuous_iff_continuousAt.mpr fun r => (hd r).continuousAt).continuousOn
    (fun r _ => hd r)
  have hu := gaussianOmega_strictAnti.antitone ht.1.le
  rw [he] at hu
  exact (div_le_iff₀ (sub_pos.mpr hyz)).mp hu

theorem lowband18_shift (hx : 0 ≤ x) (hu : 0 < u) :
    gaussianPhi ((u-x)/√2) ≤ gaussianPhi (-x/√2) * exp (u*(x/2+1)) := by
  have hs : 0 < √(2:ℝ) := by positivity
  have hr : 1 ≤ √(2:ℝ) := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hc : gaussianOmega (-x/√2)/√2 ≤ x/2+1 := by
    rw [neg_div]
    apply (div_le_div_of_nonneg_right (lowband18_mills (div_nonneg hx hs.le)) hs.le).trans
    rw [add_div,div_div,Real.mul_self_sqrt (by norm_num)]
    exact add_le_add le_rfl (one_div_le_one_div_of_le zero_lt_one hr |>.trans_eq (by norm_num))
  have hz := lowband18_log (div_lt_div_of_pos_right (show -x < u-x by linarith) hs)
  apply (log_le_log_iff (gaussianPhi_pos _) (mul_pos (gaussianPhi_pos _) (exp_pos _))).mp
  rw [Real.log_mul (gaussianPhi_pos _).ne' (exp_pos _).ne',log_exp]
  have ht := mul_le_mul_of_nonneg_left hc hu.le
  rw [show gaussianOmega (-x/√2)*((u-x)/√2 - -x/√2) =
    u*(gaussianOmega (-x/√2)/√2) by ring] at hz
  linarith only [hz,ht]

end Selection
