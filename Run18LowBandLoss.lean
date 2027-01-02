import Run18LowBandMills

/-! The Gaussian tail loss at the binary deficit. -/
noncomputable section
open SharpGap MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {p v : Fin n → ℝ} {i j : Fin n} {a h x u : ℝ}

theorem lowband18_binary {r b : ℝ} (hr : 0 < r) (hb : 0 < b)
    (hx : 0 ≤ x) (hp : gaussianPhi (-x/√2) ≤ r*b) :
    -log b ≤ x^2/4 + log (r*√(2*π)*(1+x/√2)) := by
  have hs : 0 < √(2:ℝ) := by positivity
  have hc : 0 < √(2*π) := by positivity
  have he := lowband18_mills (div_nonneg hx hs.le)
  rw [← neg_div,gaussianOmega,div_le_iff₀ (gaussianPhi_pos _),pdf_eq,wo,ga,
    div_pow,neg_sq,Real.sq_sqrt (by norm_num),show -(x^2/2)/2 = -(x^2)/4 by ring] at he
  have hd : 0 < 1+x/√2 := by positivity
  have hl : exp (-(x^2)/4) ≤ r*√(2*π)*(1+x/√2)*b := by
    rw [← div_eq_inv_mul,div_le_iff₀ hc] at he
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hd.le) hc.le
    rw [add_comm 1] at h1
    exact (he.trans h1).trans_eq (by ring)
  have ht := log_le_log (exp_pos _) hl
  rw [log_exp, log_mul (by positivity : r*√(2*π)*(1+x/√2) ≠ 0) hb.ne'] at ht
  linarith only [ht]

def lowband18Loss (r z : ℝ) := log (r * √(2*π) * (1+√(2*z)))

theorem lowband18_cost {r z : ℝ} (hr : 1 ≤ r) (_hz : 0 ≤ z) :
    0 ≤ lowband18Loss r z := by
  have hs : 1 ≤ √(2*π) := (le_sqrt zero_le_one (by positivity)).mpr (by linarith [pi_gt_three])
  exact log_nonneg (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hr hs) (le_add_of_nonneg_right (sqrt_nonneg _)))

end Selection
