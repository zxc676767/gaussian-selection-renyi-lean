import Wr9Jets
noncomputable section
open Real Set
namespace Selection

def wr9R (t : ℝ) := wr9_r t / millsL t
def wr9U (t : ℝ) := wr9_u t / ((millsL t)^2 * millsV t)
def wr9P (t : ℝ) := wr9_h t / (millsL t * millsB t)

set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

theorem wr9_R_formula (t : ℝ) : wr9R t =
    -(deriv (deriv (deriv gaussianOmega)) t) / gaussianOmega t := by
  rw [wr9R,div_eq_div_iff (millsL_pos t).ne' (gaussianOmega_pos t).ne',
    (gaussianOmega_third t).deriv,(gaussianOmega_second t).deriv]
  unfold wr9_r millsQ millsV
  ring

theorem wr9_R_diff (x : ℝ) : HasDerivAt wr9R (wr9U x * millsV x) x := by
  have hl := millsL_pos x
  have hv := millsV_pos x
  have hd := (wr9_r_deriv x).div (millsL_deriv x) hl.ne'
  convert hd using 1
  unfold wr9U
  field_simp
  unfold wr9_r wr9_u wr9_dr
  ring

theorem wr9_U_diff (x : ℝ) :
    HasDerivAt wr9U (wr9P x * (millsB x/(millsV x)^2)) x := by
  have hl := millsL_pos x
  have hv := millsV_pos x
  have hb := millsB_pos x
  have hd := (wr9_u_deriv x).div (((millsL_deriv x).pow 2).mul (millsV_deriv x))
    (mul_pos (pow_pos hl _) hv).ne'
  convert hd using 1
  unfold wr9P
  field_simp
  unfold wr9_u wr9_h wr9_du millsQ millsV
  ring

end Selection
