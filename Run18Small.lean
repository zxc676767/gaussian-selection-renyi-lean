import Run18Pair

/-! A one-piece envelope for the total displacement. -/
noncomputable section
open Real
namespace Selection

def sharp18Radius (b : ℝ) := 2*peak18Floor + 1/(b*peak18Floor)

variable {b U S d e w : ℝ}

theorem sharp18_scale (hb : 0 < b) (hw : 2*b*w^2 = 1) :
    4*w ≤ sharp18Radius b := by
  have hf := peak18_floor_pos
  unfold sharp18Radius
  rw [add_comm (2*peak18Floor),← sub_le_iff_le_add,le_div_iff₀ (mul_pos hb hf)]
  linarith only [hw,mul_nonneg hb.le (sq_nonneg (w-peak18Floor))]

theorem sharp18_low (hb : 0 < b) (hu : peak18Floor ≤ U) (hc : 2*b*U^2 ≤ 1) :
    2*U + 1/(b*U) ≤ sharp18Radius b := by
  have hp := peak18_floor_pos
  have ht := hp.trans_le hu
  have hm : 2*b*peak18Floor*U ≤ 1 := by
    linarith only [hc,mul_le_mul_of_nonneg_left hu (show 0 ≤ b*U by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < b*peak18Floor*U by positivity)
  have h1 : (1/(b*U))*(b*peak18Floor*U) = peak18Floor := by field_simp;ring
  have h2 : (1/(b*peak18Floor))*(b*peak18Floor*U) = U := by field_simp
  rw [sharp18Radius,add_mul,add_mul,h1,h2]
  linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hm)]

theorem sharp18_first (hb : 0 < b) (hu : peak18Floor ≤ U) (hc : 2*b*U^2 ≤ 1)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hs : S ≤ U+d/2) (hq : d/4 ≤ U)
    (hl : e*(b*U)*(1+b*U*d/2) < 1) : S+e < sharp18Radius b := by
  have hp := peak18_floor_pos.trans_le hu
  have hz : 1 ≤ (1/(b*U)-U)*(b*U)*(1+b*U*(3*U-U)) := by
    rw [sub_mul,div_mul_cancel₀ _ (mul_pos hb hp).ne']
    linarith only [mul_nonneg (show 0 ≤ b*U^2 by positivity) (sub_nonneg.mpr hc)]
  have ht : S ≤ 3*U := by linarith only [hs,hq]
  have hv := sharp18_transport hd he (mul_pos hb hp) hl hs ht (by linarith only [hp]) hz
  linarith only [hv,sharp18_low hb hu hc]

end Selection
