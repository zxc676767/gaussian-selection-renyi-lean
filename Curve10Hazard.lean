import Curve9Crest
import MomentShortNumeric
import LocalCutArea

/-! An affine barrier for the hazard ratio on the positive-offset interval. -/
noncomputable section
open Real Set
namespace Selection

theorem curve10_turn {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 3)
    (hc : 0.82 ≤ (0.875-0.18*a)*millsL a) :
    0.82 ≤ (0.875-0.18*b)*millsL b := by
  have hp : 0 ≤ 0.875-0.18*b := by linarith only [hb]
  rcases le_total 1.3 b with h|h
  · unfold millsL
    linarith only [h,hb,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hb),
      mul_nonneg hp (gaussianOmega_pos b).le]
  have h0 : millsL 0 ≤ 0.8 := by unfold millsL; linarith only [strong_omega_zero.2]
  have h1 : 0.36 ≤ millsV 0 := by
    unfold millsV
    linarith only [mul_le_mul h0 (show gaussianOmega 0 ≤ 0.8 by linarith only [strong_omega_zero.2])
      (gaussianOmega_pos _).le (by norm_num)]
  have hv := h1.trans (moment_v_mono ha)
  have hl : 0.18*millsL a ≤ (0.875-0.18*b)*millsV a := by
    have h2 : a+b ≤ 2.6 := by linarith only [hab,h]
    linarith only [h0,localCut_L_tangent a 0,hv,
      mul_le_mul_of_nonneg_right h2 (millsV_pos a).le]
  linarith only [hc,mul_le_mul_of_nonneg_left (localCut_L_tangent a b) hp,
    mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hab)]

theorem curve10_hazard {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 3) :
    hazardScale d ≤ 0.875-0.18*d := by
  let F := fun z => (0.875-0.18*z)*gaussianOmega z-normalLoss z
  have hF (z : ℝ) : HasDerivAt F
      ((0.82-(0.875-0.18*z)*millsL z)*gaussianOmega z) z := by
    convert (((((hasDerivAt_id' z).const_mul 0.18).const_sub 0.875).mul
      (gaussianOmega_deriv z)).sub (normalLoss_deriv z)) using 1
    unfold millsL
    ring
  have h0 : 0 ≤ F 0 := by
    have h := hazardScale_zero
    rw [hazardScale,div_lt_iff₀ (gaussianOmega_pos _)] at h
    unfold F
    linarith only [h]
  have h3 : 0 ≤ F 3 := by
    have h := mills_loss_strict 3
    unfold F
    unfold millsL at h
    linarith only [h,mul_pos (gaussianOmega_pos 3) (normalLoss_pos 3),gaussianOmega_pos 3]
  rw [hazardScale,div_le_iff₀ (gaussianOmega_pos d)]
  by_contra! bad
  have hf : F d < 0 := sub_neg.mpr bad
  have hd0 := hd.lt_of_ne (by intro e;rw [← e] at hf;exact hf.not_le h0)
  have hd3 := hu.lt_of_ne (by intro e;rw [e] at hf;exact hf.not_le h3)
  obtain ⟨a,ha,he⟩ := exists_hasDerivAt_eq_slope F _ hd0
    (fun z _ => (hF z).continuousAt.continuousWithinAt) (fun z _ => hF z)
  obtain ⟨b,hb,he'⟩ := exists_hasDerivAt_eq_slope F _ hd3
    (fun z _ => (hF z).continuousAt.continuousWithinAt) (fun z _ => hF z)
  have hl := neg_of_mul_neg_left
    (he.trans_lt (div_neg_of_neg_of_pos (sub_neg.mpr (hf.trans_le h0)) (sub_pos.mpr hd0)))
    (gaussianOmega_pos a).le
  have hr := pos_of_mul_pos_left
    (lt_of_lt_of_eq (div_pos (sub_pos.mpr (hf.trans_le h3)) (sub_pos.mpr hd3)) he'.symm)
    (gaussianOmega_pos b).le
  exact (sub_pos.mp hr).not_le (curve10_turn ha.1.le (ha.2.trans hb.1).le hb.2.le
    (sub_neg.mp hl).le)

end Selection
