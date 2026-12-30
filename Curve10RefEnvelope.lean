import Curve10RefDown
import LocalCutArea

/-! Two lower supporting lines for the Gaussian logarithmic slope. -/
noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} {p v : Fin n → ℝ} {α h x z : ℝ}

theorem curve10_ref_omega : 0.138 ≤ gaussianOmega (3/2) := by
  have h1 := gaussianPhi_mul_omega (3/2)
  have h2 := gaussianPhi_mul_omega (-(3/2))
  rw [strong_pdf_id] at h1
  rw [strong_pdf_id,neg_sq] at h2
  have h3 : 0.5696 ≤ exp (-9/16) := by
    apply le_trans _ (SharpGap.pade_exp _)
    norm_num [SharpGap.num,SharpGap.den]
  have h4 := mul_le_mul h3 h3 (by norm_num) (exp_pos _).le
  rw [← exp_add,show (-9:ℝ)/16+(-9)/16= -((3/2:ℝ)^2)/2 by norm_num] at h4
  have h5 := mul_le_mul strong_omega_zero.1.le h4 (by norm_num) (half_pos (gaussianOmega_pos _)).le
  have h6 : gaussianOmega (-(3/2)) ≤ 2 := by
    have hv := millsV_pos (-(3/2))
    unfold millsV millsL at hv
    linarith only [hv,sq_nonneg (gaussianOmega (-(3/2))-2)]
  have hh : gaussianPhi (3/2) ≤ 0.936 := by
    linarith only [h2,h5,triad_phi_add_neg (3/2),
      mul_le_mul_of_nonneg_left h6 (gaussianPhi_pos (-(3/2))).le]
  linarith only [h1,h5,mul_le_mul_of_nonneg_right hh (gaussianOmega_pos (3/2)).le]

theorem curve10_ref_tangent_first (hx : 0 ≤ x) (hz : 0 ≤ z)
    (he : gaussianOmega (z-x) ≤ millsL z) : 0.795+0.229*x ≤ millsL z := by
  have h0 : 0.797 ≤ millsL 0 := by unfold millsL; linarith only [strong_omega_zero.1]
  have hv : 0.36 ≤ millsV 0 := by
    unfold millsV millsL
    linarith only [pow_le_pow_left₀ (gaussianOmega_pos 0).le
      (show gaussianOmega 0 ≤ 0.8 by linarith only [strong_omega_zero.2]) 2]
  have h1 : 0.797+0.36*z ≤ millsL z := by
    linarith only [h0,localCut_L_tangent 0 z,mul_le_mul_of_nonneg_right hv hz]
  rcases le_total z x with h|h
  · have h2 := long_omega_tangent 0 (z-x)
    rw [(gaussianOmega_deriv 0).deriv] at h2
    have h3 : 0.636 ≤ gaussianOmega 0*gaussianOmega 0 := by
      linarith only [mul_le_mul strong_omega_zero.1.le strong_omega_zero.1.le
        (by norm_num) (half_pos (gaussianOmega_pos 0)).le]
    linarith only [hx,h1,h2,he,strong_omega_zero.1,
      mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr h)]
  linarith only [hx,h,h1]

theorem curve10_ref_tangent_next (hx : 0 ≤ x) (hz : 0 ≤ z)
    (he : gaussianOmega (z-x) ≤ millsL z) : 0.59+0.39*x ≤ millsL z := by
  have h1 : 0.477+0.77*z ≤ millsL z := by
    have ht := localCut_L_tangent (3/2) z
    have h2 := mul_le_mul curve10_ref_omega (show 1.638 ≤ millsL (3/2) by
      unfold millsL; linarith only [curve10_ref_omega]) (by norm_num) (gaussianOmega_pos _).le
    have h3 := mul_le_mul moment_short_three_halves.le (show millsL (3/2) ≤ 1.64 by
      unfold millsL;linarith only [moment_short_three_halves]) (millsL_pos _).le (by norm_num)
    have h4 : 0.77 ≤ millsV (3/2) := by unfold millsV;linarith only [h3]
    have h5 : millsL (3/2)-1.5*millsV (3/2) ≥ 0.477 := by
      unfold millsV
      unfold millsL at h2 ⊢
      linarith only [h2,curve10_ref_omega]
    linarith only [ht,h5,mul_le_mul_of_nonneg_right h4 hz]
  rcases le_total z x with h|h
  · have h2 := long_omega_tangent (-1) (z-x)
    rw [(gaussianOmega_deriv (-1)).deriv] at h2
    have h3 := mul_le_mul strong_omega_neg_one.le (show 0.523 ≤ -1+gaussianOmega (-1) by
      linarith only [strong_omega_neg_one]) (by norm_num) (gaussianOmega_pos _).le
    have h4 := mul_le_mul moment_short_minus_one.le (show -1+gaussianOmega (-1) ≤ 0.53 by
      linarith only [moment_short_minus_one]) (by linarith only [strong_omega_neg_one]) (by norm_num)
    have h5 : 0.796 ≤ gaussianOmega (-1)*(-1+gaussianOmega (-1)) := by linarith only [h3]
    linarith only [h1,h2,he,hx,h4,strong_omega_neg_one,
      mul_le_mul_of_nonneg_left h5 (sub_nonneg.mpr h)]
  linarith only [hx,h,h1,curve10_ref_tangent_first hx hz he]

theorem PriceSolution.curve10_ref_envelope (hs : PriceSolution α h p v) (hx : 0 ≤ x) :
    0.795+0.229*x ≤ gaussianM p v x ∧ 0.59+0.39*x ≤ gaussianM p v x := by
  obtain ⟨z,hz,he⟩ := gap8_mode hs.top hx
  obtain ⟨i,hi,hvi⟩ := hs.top
  have hr : gaussianOmega (z-x) ≤ millsL z := by
    rw [← he,gaussianReverseSum]
    have hle := Finset.single_le_sum
      (f := fun j => gaussianOmega (z-x-v j)) (fun j _ => (gaussianOmega_pos _).le)
      (mem_positiveSupport.mpr hi)
    simpa only [hvi,sub_zero] using hle
  have hm := localCut_mode_bound hs.law v x z he.ge
  exact ⟨(curve10_ref_tangent_first hx hz hr).trans hm,
    (curve10_ref_tangent_next hx hz hr).trans hm⟩

end Selection
