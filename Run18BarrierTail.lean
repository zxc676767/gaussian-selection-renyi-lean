import Run18BinaryValue
import Clip10Diff

/-! Uniform control of overshoot above a deterministic threshold. -/
noncomputable section
open Real Set MeasureTheory ProbabilityTheory
namespace Selection

theorem barrier18_reflect (z : ℝ) : clip10U (-z) = z + clip10U z := by
  rw [clip10U,clip10U,triad_pdf_even,neg_neg]
  linarith only [congrArg (fun t => z*t) (triad_phi_add_neg z)]

theorem barrier18_second (z : ℝ) : 0 ≤ clip10V z := by
  rw [←clip10_raw_two,←clip10_value z (by norm_num : 2 ≠ 0)]
  exact integral_nonneg fun _ => sq_nonneg _

theorem barrier18_overshoot {z : ℝ} (hz : 0 ≤ z) :
    clip10U z ≤ gaussianPDFReal 0 1 z / (1+z^2) := by
  apply (le_div_iff₀ (by positivity : 0 < 1+z^2)).mpr
  have h := mul_nonneg hz (barrier18_second z)
  unfold clip10V at h
  linarith only [h,show clip10U z = gaussianPDFReal 0 1 z - z*gaussianPhi (-z) from rfl]

def barrier18K (m : ℕ) := √(2*log (m:ℝ))
def barrier18C := (√(2*π))⁻¹

theorem barrier18_K_sq {m : ℕ} (hm : 0 < m) :
    (barrier18K m)^2 = 2 * log (m:ℝ) := by
  have h := log_nonneg (show 1 ≤ (m:ℝ) by exact_mod_cast hm)
  exact sq_sqrt (by positivity)

theorem barrier18_pdf (z : ℝ) :
    gaussianPDFReal 0 1 z = barrier18C * exp (-(z^2)/2) := by
  simp [gaussianPDFReal,barrier18C]

theorem barrier18_low {m : ℕ} (hm : 0 < m) :
    m * clip10U (barrier18K m) ≤ barrier18C / (1+(barrier18K m)^2) := by
  have hk : 0 ≤ barrier18K m := sqrt_nonneg _
  refine (mul_le_mul_of_nonneg_left (barrier18_overshoot hk) (Nat.cast_nonneg m)).trans_eq ?_
  rw [←mul_div_assoc,barrier18_pdf,barrier18_K_sq hm,
    show -(2 * log (m:ℝ))/2 = -log (m:ℝ) by ring,exp_neg,exp_log (Nat.cast_pos.mpr hm)]
  rw [mul_left_comm,mul_inv_cancel₀ (Nat.cast_pos.mpr hm).ne',mul_one]

end Selection
