import Run18ShannonLog
import Run18ShannonEntropy

/-! Leading order and logarithmic correction for the entropy per unit mass. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


theorem shannon18_rate :
    Tendsto (fun x => shannon18S x/x^2) atTop (𝓝 (1/2)) := by
  have h := shannon18_mass.add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop shannon18_square)
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le shannon18_mass h
    (fun x => div_le_div_of_nonneg_right (shannon18_compare x).1 (sq_nonneg x)) (fun x => ?_)
  rw [← add_div]
  exact div_le_div_of_nonneg_right (shannon18_compare x).2 (sq_nonneg x)

theorem shannon18_unbounded : Tendsto shannon18S atTop atTop := by
  have h := shannon18_rate.mul_atTop (by norm_num) shannon18_square
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  exact div_mul_cancel₀ _ (pow_ne_zero 2 hx.ne')

theorem shannon18_slow :
    Tendsto (fun x => log (shannon18S x)/x^2) atTop (𝓝 0) := by
  have h := (shannon18_log.comp shannon18_unbounded).mul shannon18_rate
  rw [zero_mul] at h
  refine h.congr (fun x => ?_)
  change log (shannon18S x)/shannon18S x * (shannon18S x/x^2) = _
  rw [← mul_div_assoc,div_mul_cancel₀ _ (shannon18_spos x).ne']

theorem shannon18_entropy :
    Tendsto (fun x => log (1/bin18H (shannon18P x))/x^2) atTop (𝓝 (1/2)) := by
  have h := shannon18_mass.sub shannon18_slow
  rw [sub_zero] at h
  refine h.congr (fun x => ?_)
  have he : shannon18S x * shannon18P x = bin18H (shannon18P x) :=
    div_mul_cancel₀ _ (shannon18_pos x).ne'
  rw [← sub_div,← he,one_div,log_inv,
    log_mul (shannon18_spos x).ne' (shannon18_pos x).ne',shannon18L]
  ring

end Selection
