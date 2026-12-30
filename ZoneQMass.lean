import MomentZoneSupport
import LongRatio

/-! Uniform real bounds without estimating Gaussian moments numerically.
On the left of -1 use the normal density, and on the right integrate
one common translate of the reverse hazard. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
namespace Selection

theorem zoneQ_mills_zero : millsL 0 ≤ 1 := by
  have h := millsV_pos 0
  unfold millsV millsL at h
  unfold millsL
  nlinarith

theorem zoneQ_loss_bound : normalLoss (-5) ≤ 19 := by
  let f := fun t : ℝ => normalLoss t + t - t^2/2
  have hd (t : ℝ) : HasDerivAt f (1 - millsL t) t := by
    convert ((normalLoss_deriv t).add (hasDerivAt_id' t)).sub
      (((hasDerivAt_id' t).pow 2).div_const 2) using 1
    unfold millsL
    ring
  have h0 : normalLoss 0 ≤ 1 := by
    rw [normalLoss,long_phi_zero,log_div one_ne_zero (by norm_num),log_one]
    linarith only [log_two_lt_d9]
  have hx : (-5:ℝ) < 0 := by norm_num
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f (fun s => 1-millsL s) hx
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  have h1 := (millsL_strict.monotone ht.2.le).trans zoneQ_mills_zero
  have h2 := (le_div_iff₀ (sub_pos.mpr hx)).mp ((sub_nonneg.mpr h1).trans_eq he)
  unfold f at h2
  linarith only [h2,h0]

theorem zoneQ_mass_majorant {G : ℝ → ℝ} (hg : ∀ t, G t ≤ gaussianPhi t)
    {y : ℝ} (hy : y ≤ 4) (t : ℝ) :
    G t * gaussianOmega (t-y) ≤ 5 * gaussianPDFReal 0 1 t +
      (Ioi (-1:ℝ)).indicator (fun s => gaussianOmega (s-4)) t := by
  have hω := gaussianOmega_strictAnti.antitone (sub_le_sub_left hy t)
  by_cases h : t ∈ Ioi (-1:ℝ)
  · rw [indicator_of_mem h]
    apply le_add_of_nonneg_of_le (mul_nonneg (by norm_num) (gaussianPDFReal_nonneg _ _ _))
    exact (mul_le_of_le_one_left (gaussianOmega_pos _).le
      ((hg t).trans (gaussianPhi_le_one t))).trans hω
  rw [indicator_of_not_mem h,add_zero,← gaussianPhi_mul_omega,mul_left_comm]
  have hl := millsL_strict.monotone (show t-4 ≤ t by linarith)
  have hp := millsL_pos t
  have ht : t ≤ -1 := le_of_not_gt h
  unfold millsL at hl hp
  exact mul_le_mul (hg t) (hω.trans (by linarith only [hl,hp,ht]))
    (gaussianOmega_pos _).le (gaussianPhi_pos t).le

theorem zoneQ_mass {G : ℝ → ℝ} (hk : MomentZoneKernel G) (hg : ∀ t, G t ≤ gaussianPhi t)
    {y : ℝ} (hy : y ≤ 4) : (∫ t, G t * gaussianOmega (t-y)) ≤ 25 := by
  have i₁ := (integrable_gaussianPDFReal 0 1).const_mul (5:ℝ)
  have i₂ := (integrable_indicator_iff measurableSet_Ioi).mpr (mills_tail_integrable (-1) 4)
  have h := integral_mono (hk.2.2 y) (i₁.add i₂) (zoneQ_mass_majorant hg hy)
  simp only [Pi.add_apply] at h
  rw [integral_add i₁ i₂,integral_mul_left,integral_gaussianPDFReal_eq_one 0 one_ne_zero,
    integral_indicator measurableSet_Ioi,mills_tail_integral,show (-1:ℝ)-4 = -5 by norm_num] at h
  linarith only [h,zoneQ_loss_bound]

theorem zoneQ_u {a y : ℝ} (ha : a ≤ 3) (hy : |y| ≤ 3) : millsL (a-y) ≤ 8 := by
  have h := millsL_strict.monotone (show a-y ≤ 6 by linarith only [ha,(abs_le.mp hy).1])
  have h0 := zoneQ_mills_zero
  have h1 := gaussianOmega_strictAnti.antitone (show (0:ℝ) ≤ 6 by norm_num)
  unfold millsL at h0 h
  exact h.trans (by linarith only [h0,h1])

theorem zoneQ_q {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 8) : |momentZoneQ u| ≤ 65 := by
  rcases hu.eq_or_lt with h|h
  · subst u
    norm_num [momentZoneQ]
  rw [momentZoneQ,if_neg h.ne',millsCoordinateQ,abs_of_pos (millsQ_pos _),millsQ,millsL_x h]
  linarith only [millsV_pos (millsX u),pow_le_pow_left₀ hu hu' 2]

end Selection
