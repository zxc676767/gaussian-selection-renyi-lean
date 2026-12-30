import ZoneQEnvelopeMass
import MomentZonePiece

/-! A real integrable envelope with total mass below one million for
the translated complex score kernels. -/
noncomputable section
open MeasureTheory
namespace Selection

def zoneQEnvelope (r : ℝ → ℝ) (t : ℝ) : ℝ :=
  16500 * momentZoneG r t * (gaussianOmega (t-4) * (1+(millsL (t-4))^2))

def zoneQEnvelopeUpper (r : ℝ → ℝ) (t : ℝ) : ℝ :=
  16500 * (2 * (momentZoneG r t * gaussianOmega (t-4)) +
    momentZoneG r t * (gaussianOmega (t-4) * millsQ (t-4)))

theorem zoneQEnvelope_pos (r : ℝ → ℝ) (t : ℝ) : 0 < zoneQEnvelope r t :=
  mul_pos (mul_pos (by norm_num) (momentZoneG_pos r t))
    (mul_pos (gaussianOmega_pos _) (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)))

theorem zoneQEnvelope_le (r : ℝ → ℝ) (t : ℝ) :
    zoneQEnvelope r t ≤ zoneQEnvelopeUpper r t := by
  have h : 1+(millsL (t-4))^2 ≤ 2 + millsQ (t-4) := by
    unfold millsQ
    linarith only [millsV_lt_one (t-4)]
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (gaussianOmega_pos (t-4)).le)
      (mul_pos (by norm_num : (0:ℝ) < 16500) (momentZoneG_pos r t)).le).trans_eq
  unfold zoneQEnvelopeUpper
  ring

variable {r : ℝ → ℝ}

theorem zoneQEnvelopeUpper_int (hr : MomentZoneRate r) :
    Integrable (zoneQEnvelopeUpper r) := by
  have hk := momentZoneG_kernel hr
  exact (((hk.2.2 4).const_mul 2).add (momentZone_second hk 4).1).const_mul 16500

theorem zoneQEnvelope_int (hr : MomentZoneRate r) : Integrable (zoneQEnvelope r) := by
  have hw : Continuous gaussianOmega := continuous_iff_continuousAt.mpr fun x =>
    (gaussianOmega_deriv x).continuousAt
  have hl : Continuous millsL := continuous_iff_continuousAt.mpr fun x =>
    (millsL_deriv x).continuousAt
  have hc : Continuous (zoneQEnvelope r) :=
    (continuous_const.mul (momentZoneG_continuous hr)).mul
      ((hw.mul (continuous_const.add (hl.pow 2))).comp (continuous_id.sub continuous_const))
  apply (zoneQEnvelopeUpper_int hr).mono' hc.aestronglyMeasurable
  refine ae_of_all _ fun t => ?_
  rw [Real.norm_eq_abs,abs_of_pos (zoneQEnvelope_pos r t)]
  exact zoneQEnvelope_le r t

theorem zoneQEnvelope_bound (hr : MomentZoneRate r) :
    (∫ t, zoneQEnvelope r t) ≤ 10^6 := by
  apply (integral_mono (zoneQEnvelope_int hr) (zoneQEnvelopeUpper_int hr)
    (zoneQEnvelope_le r)).trans
  unfold zoneQEnvelopeUpper
  rw [integral_mul_left]
  have h := zoneQ_moment_bound (momentZoneG_kernel hr) (fun t =>
    (momentZoneG_le hr t).trans (tiltR_bound (by norm_num) t)) (le_refl 4)
  linarith only [h]

end Selection
