import MomentZoneReference

/-! The continuous reference distribution and its exact normalisation
on each flat part of a monotone rate, allowing endpoint jumps. -/
noncomputable section
open Real Set Filter MeasureTheory
namespace Selection

variable {r : ℝ → ℝ}

theorem momentZoneG_log (hr : MomentZoneRate r) (a c : ℝ) :
    log (momentZoneG r a / tiltR c a) =
      ∫ t in Ioi a, c*gaussianOmega t - r t*gaussianOmega t := by
  have hi : IntegrableOn gaussianOmega (Ioi a) := by
    simpa only [sub_zero] using mills_tail_integrable a 0
  have he : (∫ s in Ioi a, gaussianOmega s) = -log (gaussianPhi a) := by
    simpa only [sub_zero] using mills_tail_integral a 0
  rw [log_div (momentZoneG_pos _ _).ne' (tiltR_pos _ _).ne',
    momentZoneG,tiltR,log_exp,log_exp,integral_sub (hi.const_mul c) (momentZoneRate_int hr a),
    integral_mul_left,he]
  ring

theorem momentZoneG_final (hr : MomentZoneRate r) {a c : ℝ}
    (h : ∀ s ∈ Ioi a, r s = c) : momentZoneG r a = tiltR c a := by
  have ht : log (momentZoneG r a / tiltR c a) = 0 := by
    rw [momentZoneG_log hr]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [h s hs,sub_self,Pi.zero_apply]
  rw [log_div (momentZoneG_pos _ _).ne' (tiltR_pos _ _).ne'] at ht
  exact log_injOn_pos (momentZoneG_pos _ _) (tiltR_pos _ _) (sub_eq_zero.mp ht)

theorem momentZoneG_piece (hr : MomentZoneRate r) {a b c : ℝ}
    (hab : a ≤ b) (hc : c ≤ r b) (h : ∀ s ∈ Ioo a b, r s = c) :
    let g := momentZoneG r b / tiltR c b
    0 < g ∧ g ≤ 1 ∧ momentZoneG r a = g * tiltR c a := by
  have ht : log (momentZoneG r a / tiltR c a) = log (momentZoneG r b / tiltR c b) := by
    rw [momentZoneG_log hr,momentZoneG_log hr,← integral_indicator measurableSet_Ioi,
      ← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    have he : ∀ᵐ t : ℝ ∂volume, t ≠ b := by rw [ae_iff];simp
    filter_upwards [he] with t ht
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · rw [indicator_of_not_mem (show t ∉ Ioi b from not_lt.mpr hlt.le)]
      by_cases ha : a < t
      · rw [indicator_of_mem (mem_Ioi.mpr ha),h t ⟨ha,hlt⟩,sub_self]
      exact indicator_of_not_mem (show t ∉ Ioi a from ha) _
    rw [indicator_of_mem (mem_Ioi.mpr (hab.trans_lt hgt)),indicator_of_mem (mem_Ioi.mpr hgt)]
  have hb := div_pos (momentZoneG_pos r b) (tiltR_pos c b)
  refine ⟨hb,?_,?_⟩
  · apply (log_le_log_iff hb zero_lt_one).mp
    rw [momentZoneG_log hr,log_one]
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right (hc.trans (hr.1 (le_of_lt ht)))
      (gaussianOmega_pos _).le)
  exact (div_eq_iff (tiltR_pos c a).ne').mp
    (log_injOn_pos (div_pos (momentZoneG_pos _ _) (tiltR_pos _ _)) hb ht)

theorem momentZoneG_log_bound (hr : MomentZoneRate r) {a b : ℝ} (hab : a ≤ b) :
    log (momentZoneG r b) - log (momentZoneG r a) ≤
      4 * (log (gaussianPhi b) - log (gaussianPhi a)) := by
  have he : log (momentZoneG r b / tiltR 4 b) ≤ log (momentZoneG r a / tiltR 4 a) := by
    rw [momentZoneG_log hr,momentZoneG_log hr]
    have hi : IntegrableOn gaussianOmega (Ioi a) := by
      simpa only [sub_zero] using mills_tail_integrable a 0
    exact setIntegral_mono_set ((hi.const_mul (4:ℝ)).sub (momentZoneRate_int hr a))
      (ae_of_all _ (fun t => sub_nonneg.mpr (mul_le_mul_of_nonneg_right
        ((hr.2.2 t).trans (momentZoneEnv_cap t)) (gaussianOmega_pos t).le)))
      (ae_of_all _ (fun _ h => Ioi_subset_Ioi hab h))
  rw [log_div (momentZoneG_pos _ _).ne' (tiltR_pos _ _).ne',
    log_div (momentZoneG_pos _ _).ne' (tiltR_pos _ _).ne'] at he
  simp only [tiltR,log_exp] at he
  linarith only [he]

theorem momentZoneG_continuous (hr : MomentZoneRate r) : Continuous (momentZoneG r) := by
  have hc : Continuous (fun a => log (momentZoneG r a)) := by
    apply continuous_iff_continuousAt.mpr
    intro a
    have hp : ContinuousAt (fun t => log (gaussianPhi t)) a :=
      (gaussianPhi_deriv a).continuousAt.log (gaussianPhi_pos a).ne'
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ,hδ,hh⟩ := Metric.continuousAt_iff.mp hp (ε/4) (by positivity)
    refine ⟨δ,hδ,?_⟩
    intro b h
    have hd := hh h
    simp only [Real.dist_eq,abs_lt] at hd ⊢
    rcases le_total a b with h|h
    · have h1 := log_le_log (momentZoneG_pos _ _) (momentZoneG_mono hr h)
      constructor <;> linarith only [hd.2,hε,h1,momentZoneG_log_bound hr h]
    have h1 := log_le_log (momentZoneG_pos _ _) (momentZoneG_mono hr h)
    constructor <;> linarith only [hd.1,hε,h1,momentZoneG_log_bound hr h]
  convert Real.continuous_exp.comp hc using 1
  funext a
  exact (Real.exp_log (momentZoneG_pos r a)).symm

end Selection
