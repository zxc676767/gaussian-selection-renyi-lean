import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TriadMoments
import NormalLogTail
import LastPoly

/-! A closed analytic lower bound for the unweighted tail mean. -/
noncomputable section
open Real
namespace Selection

theorem last_log (x : ℝ) : 2*gaussianPhi x*normalLoss x ≤
    gaussianPhi (-x) * (1+gaussianPhi x) := by
  have hp := gaussianPhi_pos x
  have h := self_le_sinh_iff.mpr (normalLoss_pos x).le
  rw [Real.sinh_eq,normalLoss,exp_neg,exp_log hp,neg_neg,exp_log hp] at h
  have he := mul_le_mul_of_nonneg_left h hp.le
  rw [show gaussianPhi (-x) = 1-gaussianPhi x by linarith only [triad_phi_add_neg x]]
  unfold normalLoss
  linarith only [he,mul_inv_cancel₀ hp.ne']

theorem last_ratio (x : ℝ) :
    2 * gaussianOmega (-x)/(1+gaussianPhi x) ≤ gaussianOmega x/normalLoss x := by
  have hp := gaussianPhi_pos x
  rw [div_le_div_iff₀ (by positivity) (normalLoss_pos x)]
  apply le_of_mul_le_mul_left _ hp
  have he : gaussianPhi x*gaussianOmega x = gaussianPhi (-x)*gaussianOmega (-x) := by
    rw [gaussianPhi_mul_omega,gaussianPhi_mul_omega,triad_pdf_even]
  rw [← mul_assoc (gaussianPhi x) (gaussianOmega x),he]
  linarith only [mul_le_mul_of_nonneg_right (last_log x) (gaussianOmega_pos (-x)).le]

theorem last_tail {x : ℝ} (hmin : 1/2 ≤ x) (hmax : x ≤ 6.5)
    (hl : 0.775+0.71*x ≤ gaussianOmega (-x)) (hu : gaussianPhi x ≤ 0.5+0.4*x)
    {m : ℝ} (hm : gaussianOmega x/normalLoss x ≤ m) :
    0 < zoneTail (3.5-x) m := by
  have hw : 0 < zoneWeight (3.5-x) := by
    have hs : (3.5-x)^2 ≤ 3^2 := sq_le_sq' (by linarith) (by linarith)
    unfold zoneWeight
    linarith
  have hp := gaussianPhi_pos x
  have hn : 0 < 310+284*x := by linarith
  have hg : 0 < 300+80*x := by linarith
  have h := (last_ratio x).trans hm
  rcases le_total (4*x) 5 with h1|h2
  · refine zone_after hw (div_pos hn hg) (le_trans ?_ h) (last_poly_left (by linarith) h1)
    rw [div_le_div_iff₀ hg (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hu hn.le,mul_le_mul_of_nonneg_right hl hg.le]
  refine zone_after hw (div_pos hn (by norm_num)) (le_trans ?_ h)
    (last_poly_right h2 (by linarith))
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith only [hl,mul_le_mul_of_nonneg_left (gaussianPhi_le_one x) hn.le]

end Selection
