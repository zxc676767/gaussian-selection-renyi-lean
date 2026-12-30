import Wr9Ratio
import Wr9Fields
noncomputable section
open Real Set
namespace Selection
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000

theorem wr9_p_diff (x : ℝ) :
    HasDerivAt wr9P (millsV x * wr9F0 x / ((millsL x)^2 * (millsB x)^2)) x := by
  have hl := millsL_pos x
  have hv := millsV_pos x
  have hb := millsB_pos x
  have hd := (wr9_h_deriv x).div ((millsL_deriv x).mul (millsB_diff x).hasDerivAt)
    (mul_pos hl hb).ne'
  have he := (eq_div_iff hl.ne').mpr ((mul_comm (deriv millsB x) _).trans (millsB_scaled x))
  convert hd using 1
  rw [he]
  field_simp
  unfold wr9_h wr9_dh millsB barrierB wr9F0 wr9P00 wr9P01 wr9P02 wr9P03
  norm_num [wr9]
  ring

theorem wr9_p_zero {x : ℝ} (he : deriv wr9P x = 0) : wr9F0 x = 0 := by
  rw [(wr9_p_diff x).deriv,div_eq_zero_iff] at he
  rcases he with h|h
  · exact (mul_eq_zero.mp h).resolve_left (millsV_pos x).ne'
  exact False.elim ((mul_pos (pow_pos (millsL_pos x) 2) (pow_pos (millsB_pos x) 2)).ne' h)

end Selection
