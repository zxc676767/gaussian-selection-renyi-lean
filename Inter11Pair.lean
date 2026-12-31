import Full10Closed
import ThresholdLift

noncomputable section
open Real Set Profiles
namespace Selection

open MeasureTheory ProbabilityTheory SharpGap

theorem inter11_pair_linear {a b : ℝ} (h : b < a) :
    pairWin (a-b) - pairWin (b-a) ≤ 0.566*(a-b) := by
  rw [pairWin_eq,pairWin_eq]
  have hx : 0 < a-b := sub_pos.mpr h
  have ht : (b-a)/√2 < (a-b)/√2 := div_lt_div_of_pos_right (by linarith only [h]) (by positivity)
  obtain ⟨s,_,hs⟩ := exists_hasDerivAt_eq_slope gaussianPhi (gaussianPDFReal 0 1) ht
    (fun t _ => (gaussianPhi_deriv t).continuousAt.continuousWithinAt) (fun t _ => gaussianPhi_deriv t)
  have h0 : gaussianPDFReal 0 1 s ≤ 0.4 := by
    rw [strong_pdf_id]
    linarith only [strong_omega_zero.2,mul_le_mul_of_nonneg_left
      (exp_le_one_iff.mpr (show -(s^2)/2 ≤ 0 by linarith only [sq_nonneg s]))
      (half_pos (gaussianOmega_pos 0)).le]
  rw [hs,div_le_iff₀ (sub_pos.mpr ht)] at h0
  refine h0.trans ?_
  rw [←sub_div,←mul_div_assoc,div_le_iff₀ (by positivity)]
  have hh : (1.414:ℝ) ≤ √2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  linarith only [hx,mul_le_mul_of_nonneg_left hh hx.le]

theorem inter11_pair_estimate {n : ℕ} {p v : Fin n → ℝ} {i k : Fin n}
    (hp : Law p) (hi : 0 < p i) (hk : 0 < p k) (hki : v k < v i) :
    gaussianJ p v (v i) - gaussianJ p v (v k) ≤ 0.566*(v i-v k) := by
  have hne : i ≠ k := fun e => hki.ne (congrArg v e.symm)
  refine le_trans ?_ (inter11_pair_linear hki)
  rw [gaussianJ,gaussianJ,← pairKernel_mass,← pairKernel_mass,
    ← integral_sub (gaussianJ_kernel_integrable hp _ _) (gaussianJ_kernel_integrable hp _ _),
    ← integral_sub (pairKernel_integrable _ _) (pairKernel_integrable _ _)]
  apply integral_mono
    ((gaussianJ_kernel_integrable hp _ _).sub' (gaussianJ_kernel_integrable hp _ _))
    ((pairKernel_integrable _ _).sub' (pairKernel_integrable _ _))
  intro t
  have h1 : pairKernel (v k) (v i) t ≤ pairKernel (v i) (v k) t := by
    have hh := gaussianOmega_strictAnti.antitone (sub_le_sub_left hki.le t)
    rw [gaussianOmega,gaussianOmega,div_le_div_iff₀ (gaussianPhi_pos _) (gaussianPhi_pos _)] at hh
    exact hh
  dsimp only
  rw [← pairKernel_rest v hi hk hne,← pairKernel_rest v hk hi hne.symm]
  have h2 : restWeight p v k i t = restWeight p v i k t := by
    simp only [restWeight,Finset.erase_right_comm (s := positiveSupport p) (a := i) (b := k)]
  rw [h2,←sub_mul]
  exact mul_le_of_le_one_right (sub_nonneg.mpr h1)
    (Finset.prod_le_one (fun _ _ => (gaussianPhi_pos _).le) (fun _ _ => gaussianPhi_le_one _))

end Selection
