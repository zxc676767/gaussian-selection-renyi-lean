import MillsDeterminant
import MillsSqrt

noncomputable section
open Real Filter
open scoped Topology
namespace Selection

def scaleSlack (x : ℝ) := normalLoss x -
  gaussianOmega x * millsL x / (millsV x + (millsL x)^2)

theorem scaleSlack_deriv (x : ℝ) : HasDerivAt scaleSlack
    (-(gaussianOmega x * millsE x) / (millsV x + (millsL x)^2)^2) x := by
  have h : 0 < millsV x + (millsL x)^2 := add_pos (millsV_pos x) (sq_pos_of_pos (millsL_pos x))
  convert (normalLoss_deriv x).sub (((gaussianOmega_deriv x).mul (millsL_deriv x)).div
    ((millsV_deriv x).add ((millsL_deriv x).pow 2)) h.ne') using 1
  symm
  rw [eq_div_iff (pow_ne_zero 2 h.ne'),sub_mul,div_mul_cancel₀ _ (pow_ne_zero _ h.ne')]
  unfold millsE barrierE millsQ millsV millsL
  ring

theorem scaleSlack_pos (x : ℝ) : 0 < scaleSlack x := by
  have ha : StrictAnti scaleSlack := by
    apply strictAnti_of_deriv_neg
    intro y
    rw [(scaleSlack_deriv y).deriv]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (gaussianOmega_pos _) (millsE_pos _)))
      (sq_pos_of_pos (add_pos (millsV_pos _) (sq_pos_of_pos (millsL_pos _))))
  have ht : Tendsto (fun y => -gaussianOmega y) atTop (𝓝 0) := by
    simpa using gaussianOmega_tendsto.neg
  have h : 0 ≤ scaleSlack (x+1) := by
    apply le_of_tendsto ht
    filter_upwards [eventually_ge_atTop (x+1), eventually_ge_atTop (1:ℝ)] with y hy hy'
    refine le_trans ?_ (ha.antitone hy)
    have hl : 1 ≤ millsL y := by unfold millsL; linarith [gaussianOmega_pos y]
    have hb : gaussianOmega y * millsL y / (millsV y + (millsL y)^2) ≤ gaussianOmega y := by
      rw [div_le_iff₀ (add_pos (millsV_pos _) (sq_pos_of_pos (millsL_pos _)))]
      exact mul_le_mul_of_nonneg_left (by nlinarith [millsV_pos y]) (gaussianOmega_pos y).le
    unfold scaleSlack
    linarith [normalLoss_pos y]
  exact h.trans_lt (ha (by linarith))

theorem millsScale_strict : StrictMono (fun t => millsL t * normalLoss t / gaussianOmega t) := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(((millsL_deriv t).mul (normalLoss_deriv t)).div
    (gaussianOmega_deriv t) (gaussianOmega_pos t).ne').deriv]
  apply div_pos _ (sq_pos_of_pos (gaussianOmega_pos _))
  have hb := (div_lt_iff₀ (add_pos (millsV_pos t) (sq_pos_of_pos (millsL_pos t)))).mp
    (sub_pos.mp (scaleSlack_pos t))
  have h := mul_lt_mul_of_pos_right hb (gaussianOmega_pos t)
  unfold millsL at *
  linarith

end Selection
