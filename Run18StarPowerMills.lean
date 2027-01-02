import Run18StarRateResult
import Run18LowBandMills

/-! Coarse Mills bounds with rational constants, used only for
converting the Gaussian price bound to a tail mass estimate. -/
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace Selection

variable {n : ℕ} {p : Fin n → ℝ} {j : Fin n} {x z : ℝ}

theorem star18_pdf (z : ℝ) :
    exp (-(z^2)/2) = √(2*π) * (gaussianPhi (-z) * gaussianOmega (-z)) := by
  rw [gaussianPhi_mul_omega,triad_pdf_even]
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
  rw [←mul_assoc,mul_inv_cancel₀ (by positivity : √(2*π) ≠ 0),one_mul]

theorem star18_mills (hz : 1 ≤ z) :
    gaussianPhi (-z) ≤ exp (-(z^2)/2) ∧
      exp (-(z^2)/2) ≤ 6*z*gaussianPhi (-z) := by
  have hp : 0 ≤ z := zero_le_one.trans hz
  have hu := lowband18_mills hp
  have hv := millsL_pos (-z)
  unfold millsL at hv
  have h1 : 1 ≤ √(2*π) :=
    (le_sqrt (by norm_num) (by positivity)).mpr (by linarith only [pi_gt_three])
  have h2 : √(2*π) ≤ 3 := (sqrt_le_iff.mpr ⟨by norm_num,by linarith only [pi_lt_four]⟩)
  have ht : 1 ≤ gaussianOmega (-z) := by linarith only [hv,hz]
  have hl : 1 ≤ √(2*π) * gaussianOmega (-z) := one_le_mul_of_one_le_of_one_le h1 ht
  have hh : √(2*π) * gaussianOmega (-z) ≤ 6*z := by
    have he := mul_le_mul h2 hu (gaussianOmega_pos (-z)).le (by norm_num)
    linarith only [he,hz]
  rw [star18_pdf,mul_left_comm]
  constructor
  · exact le_mul_of_one_le_right (gaussianPhi_pos _).le hl
  rw [mul_comm (6*z)]
  exact mul_le_mul_of_nonneg_left hh (gaussianPhi_pos _).le

theorem star18_quantile (hx : 0 < x) (hu : x ≤ gaussianPhi (-1)) :
    ∃ z, 1 ≤ z ∧ gaussianPhi (-z) = x ∧ z^2 ≤ 2 * (-log x) := by
  obtain ⟨u,he⟩ := bin18_inverse (show x ∈ Ioo (0:ℝ) 1 from
    ⟨hx,hu.trans_lt (gaussianPhi_lt_one _)⟩)
  have h : 1 ≤ -u := by
    have hv := gaussianPhi_strict.le_iff_le.mp (he.trans_le hu)
    linarith only [hv]
  refine ⟨-u,h,by rw [neg_neg,he],?_⟩
  have hq := (star18_mills h).1
  rw [neg_neg,he] at hq
  have hs := log_le_log hx hq
  rw [log_exp] at hs
  linarith only [hs]

end Selection
