import Run18Small
import Run18Middle

/-! Control of the remaining range, with both gaps still coupled. -/
noncomputable section
open Real SharpGap
namespace Selection

variable {b U S V d e w : ℝ}

theorem sharp18_large (hb : 0 < b) (hw : 0 < w) (hw' : 2*b*w^2 = 1)
    (hu : w ≤ U) (ht : S ≤ 3*w) (hd : 0 ≤ d) (he : 0 ≤ e) (hs : S ≤ U+d/2)
    (hl : e*(b*U)*(1+b*U*d/2) < 1) : S+e < sharp18Radius b := by
  have hp := mul_pos hb (hw.trans_le hu)
  apply lt_of_lt_of_le _ (sharp18_scale hb hw')
  rcases le_total (2*w) U with h|h
  · have hv : 1 ≤ w*(b*U) := by
      linarith only [hw',mul_le_mul_of_nonneg_left h (show 0 ≤ b*w by positivity)]
    have hx : e*(b*U) < 1 := by
      linarith only [hl,mul_nonneg (mul_nonneg he hp.le) (mul_nonneg hp.le hd)]
    linarith only [ht,lt_of_mul_lt_mul_right (hx.trans_le hv) hp.le]
  have h1 : 1/2 ≤ w*(b*U) := by
    linarith only [hw',mul_le_mul_of_nonneg_left hu (show 0 ≤ b*w by positivity)]
  have h2 : 2 ≤ 1+b*U*(3*w-U) := by
    linarith only [hw',mul_nonneg hb.le (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h))]
  have hv : 1 ≤ w*(b*U)*(1+b*U*(3*w-U)) := by
    linarith only [mul_le_mul h1 h2 (by norm_num) (by positivity)]
  linarith only [sharp18_transport hd he hp hl hs ht (by linarith only [hw,h]) hv]

theorem sharp18_bound (hd : 0 ≤ d) (he : 0 ≤ e) (hde : 0 < d+e)
    (hs : 0 < S) (hb : 0 < b) (hf : peak18Floor ≤ U)
    (hu : S ≤ U+d/2) (hq : d/4 ≤ U) (hv : V ≤ S+e/2)
    (hl : rise d (b*U) ≤ fall e (b*V)) : S+e < sharp18Radius b := by
  let w := √(1/(2*b))
  have hw : 0 < w := by unfold w; positivity
  have hw' : 2*b*w^2 = 1 := by
    unfold w
    rw [sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity)]
  have hp := sharp18_product hd he (mul_pos hb (peak18_floor_pos.trans_le hf)) hl
  rcases le_total U w with h|h
  · have hh : 2*b*U^2 ≤ 1 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (peak18_floor_pos.le.trans hf) h 2)
        (by positivity : 0 ≤ 2*b)).trans_eq hw'
    exact sharp18_first hb hf hh hd he hu hq hp
  have hh := sharp18_middle hd he hde hs hb hw hw' hu hq hv hl
  exact sharp18_large hb hw hw' h hh.le hd he hu hp

end Selection
