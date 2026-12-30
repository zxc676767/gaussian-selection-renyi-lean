import Clip10Base

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

theorem clip10_u_pos (a : ℝ) : 0 < clip10U a := by
  have h := mul_pos (millsL_pos (-a)) (gaussianPhi_pos (-a))
  rw [millsL,add_mul,gaussianOmega,div_mul_cancel₀ _ (gaussianPhi_pos _).ne',triad_pdf_even] at h
  unfold clip10U
  linarith only [h]

theorem clip10_survival (a : ℝ) :
    HasDerivAt (fun x => gaussianPhi (-x)) (-gaussianPDFReal 0 1 a) a := by
  have h := (gaussianPhi_deriv (-a)).comp a (hasDerivAt_id' a).neg
  rw [triad_pdf_even,mul_neg,mul_one] at h
  exact h

theorem clip10_ud (a : ℝ) : HasDerivAt clip10U (-gaussianPhi (-a)) a := by
  convert (standardPDF_deriv a).sub ((hasDerivAt_id' a).mul (clip10_survival a)) using 1
  ring

theorem clip10_vd (a : ℝ) : HasDerivAt clip10V (-2*clip10U a) a := by
  convert (clip10_survival a).sub ((hasDerivAt_id' a).mul (clip10_ud a)) using 1
  unfold clip10U
  ring

theorem clip10_td (a : ℝ) : HasDerivAt clip10T (-3*clip10V a) a := by
  convert ((clip10_ud a).const_mul 2).sub ((hasDerivAt_id' a).mul (clip10_vd a)) using 1
  unfold clip10V
  ring

theorem clip10_vard (a : ℝ) :
    HasDerivAt clip10Var (-2*clip10U a*gaussianPhi a) a := by
  convert (clip10_vd a).sub ((clip10_ud a).pow 2) using 1
  rw [show gaussianPhi a = 1-gaussianPhi (-a) by linarith only [triad_phi_add_neg a]]
  norm_num
  ring

theorem clip10_thirdd (a : ℝ) :
    HasDerivAt clip10Third (3*gaussianPhi a*(2*(clip10U a)^2-clip10V a)) a := by
  convert ((clip10_td a).sub (((clip10_ud a).const_mul 3).mul (clip10_vd a))).add
    (((clip10_ud a).pow 3).const_mul 2) using 1
  rw [show gaussianPhi a = 1-gaussianPhi (-a) by linarith only [triad_phi_add_neg a]]
  norm_num
  ring

theorem clip10_strict : StrictAnti clip10Var := by
  apply strictAnti_of_deriv_neg
  intro a
  rw [(clip10_vard a).deriv]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (clip10_u_pos a))
    (gaussianPhi_pos _)

end Selection
