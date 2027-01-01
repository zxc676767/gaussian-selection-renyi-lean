import Run18FloorArc
import Run18FloorLine

noncomputable section
open Real
namespace Selection

theorem floor18_obstacle {z b S x c : ℝ} (hz : floor18Z < z)
    (hc : c ≤ 1/4) (hg : c*z ≤ floor18G z) (hb : 0 < b) (hs : 0 < S)
    (hx : 0 < x) (hu : x ≤ (1+c)*S) (hv : z ≤ b*S^2) :
    log (1+b*S*x) < b*S*x-b*x^2/2 := by
  have hy := mul_pos (mul_pos hb hs) hx
  rcases le_total (b*S*x) z with hl|hl
  · have hf := floor18_arc hz hy hl
    unfold floor18Arc at hf
    apply lt_of_mul_lt_mul_left _ (floor18_z_pos.trans hz).le
    linarith only [hf,mul_le_mul_of_nonneg_right hv (mul_pos hb (sq_pos_of_pos hx)).le]
  have hf := floor18_line hz hc hg hl
  linarith only [hf,mul_le_mul_of_nonneg_left hu (mul_pos hb hx).le]

end Selection
