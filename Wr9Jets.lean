import MillsConvex
import ShortHazard
noncomputable section
namespace Selection

set_option maxHeartbeats 2400000
set_option maxRecDepth 8000

def wr9_r (x : ℝ) := (millsL x ^ 2)^2 - 4*(millsL x ^ 2)*(millsV x) + (millsL x ^ 2) + (millsV x)^2 - (millsV x)
def wr9_dr (x : ℝ) := 8*(millsL x ^ 2)^2*(millsV x) - 4*(millsL x ^ 2)^2 - 14*(millsL x ^ 2)*(millsV x)^2 + 9*(millsL x ^ 2)*(millsV x) - (millsL x ^ 2) + 2*(millsV x)^3 - 3*(millsV x)^2 + (millsV x)

theorem wr9_r_deriv (x : ℝ) : HasDerivAt wr9_r (wr9_dr x / millsL x) x := by
  have hh := (((((((millsL_deriv x).pow 2).pow 2).add
      ((((millsL_deriv x).pow 2).mul (millsV_deriv x)).const_mul (-4:ℝ))).add
      ((millsL_deriv x).pow 2)).add
      ((millsV_deriv x).pow 2)).add
      ((millsV_deriv x).const_mul (-1:ℝ)))
  have hp := millsL_pos x
  convert hh using 1
  · ext z
    simp only [wr9_r,id_eq]
    ring
  rw [div_eq_iff hp.ne']
  unfold wr9_dr millsQ millsV
  ring

def wr9_u (x : ℝ) := 7*(millsL x ^ 2)^2*(millsV x) - 4*(millsL x ^ 2)^2 - 10*(millsL x ^ 2)*(millsV x)^2 + 8*(millsL x ^ 2)*(millsV x) - (millsL x ^ 2) + (millsV x)^3 - 2*(millsV x)^2 + (millsV x)
def wr9_du (x : ℝ) := -7*(millsL x ^ 2)^3*(millsV x) + 7*(millsL x ^ 2)^3 + 55*(millsL x ^ 2)^2*(millsV x)^2 - 51*(millsL x ^ 2)^2*(millsV x) + 8*(millsL x ^ 2)^2 - 43*(millsL x ^ 2)*(millsV x)^3 + 51*(millsL x ^ 2)*(millsV x)^2 - 15*(millsL x ^ 2)*(millsV x) + (millsL x ^ 2) + 3*(millsV x)^4 - 7*(millsV x)^3 + 5*(millsV x)^2 - (millsV x)

theorem wr9_u_deriv (x : ℝ) : HasDerivAt wr9_u (wr9_du x / millsL x) x := by
  have hh := ((((((((((((millsL_deriv x).pow 2).pow 2).mul (millsV_deriv x)).const_mul (7:ℝ)).add
      ((((millsL_deriv x).pow 2).pow 2).const_mul (-4:ℝ))).add
      ((((millsL_deriv x).pow 2).mul ((millsV_deriv x).pow 2)).const_mul (-10:ℝ))).add
      ((((millsL_deriv x).pow 2).mul (millsV_deriv x)).const_mul (8:ℝ))).add
      (((millsL_deriv x).pow 2).const_mul (-1:ℝ))).add
      ((millsV_deriv x).pow 3)).add
      (((millsV_deriv x).pow 2).const_mul (-2:ℝ))).add
      (millsV_deriv x))
  have hp := millsL_pos x
  convert hh using 1
  · ext z
    simp only [wr9_u,id_eq]
    ring
  rw [div_eq_iff hp.ne']
  unfold wr9_du millsQ millsV
  ring

def wr9_h (x : ℝ) := -4*(millsL x ^ 2)^2*(millsV x) + 4*(millsL x ^ 2)^2 + 24*(millsL x ^ 2)*(millsV x)^3 - 14*(millsL x ^ 2)*(millsV x)^2 - 5*(millsL x ^ 2)*(millsV x) + (millsL x ^ 2) - 12*(millsV x)^4 + 14*(millsV x)^3 - (millsV x)^2 - (millsV x)
def wr9_dh (x : ℝ) := 4*(millsL x ^ 2)^3*(millsV x) - 4*(millsL x ^ 2)^3 - 72*(millsL x ^ 2)^2*(millsV x)^3 + 80*(millsL x ^ 2)^2*(millsV x)^2 - 3*(millsL x ^ 2)^2*(millsV x) - 5*(millsL x ^ 2)^2 + 168*(millsL x ^ 2)*(millsV x)^4 - 218*(millsL x ^ 2)*(millsV x)^3 + 57*(millsL x ^ 2)*(millsV x)^2 + 6*(millsL x ^ 2)*(millsV x) - (millsL x ^ 2) - 48*(millsV x)^5 + 90*(millsV x)^4 - 44*(millsV x)^3 + (millsV x)^2 + (millsV x)

theorem wr9_h_deriv (x : ℝ) : HasDerivAt wr9_h (wr9_dh x / millsL x) x := by
  have hh := ((((((((((((((millsL_deriv x).pow 2).pow 2).mul (millsV_deriv x)).const_mul (-4:ℝ)).add
      ((((millsL_deriv x).pow 2).pow 2).const_mul (4:ℝ))).add
      ((((millsL_deriv x).pow 2).mul ((millsV_deriv x).pow 3)).const_mul (24:ℝ))).add
      ((((millsL_deriv x).pow 2).mul ((millsV_deriv x).pow 2)).const_mul (-14:ℝ))).add
      ((((millsL_deriv x).pow 2).mul (millsV_deriv x)).const_mul (-5:ℝ))).add
      ((millsL_deriv x).pow 2)).add
      (((millsV_deriv x).pow 4).const_mul (-12:ℝ))).add
      (((millsV_deriv x).pow 3).const_mul (14:ℝ))).add
      (((millsV_deriv x).pow 2).const_mul (-1:ℝ))).add
      ((millsV_deriv x).const_mul (-1:ℝ)))
  have hp := millsL_pos x
  convert hh using 1
  · ext z
    simp only [wr9_h,id_eq]
    ring
  rw [div_eq_iff hp.ne']
  unfold wr9_dh millsQ millsV
  ring

end Selection
