import Run18SharpCost

/-! Exact expansion and quantitative reduction of the earlier elementary
cutoff, before any integer rounding. -/
noncomputable section
open Real
namespace Selection
variable {b : ℝ}

def sharp18Main (b : ℝ) := π/(8*b^2) + 2/b - log b + (8/π + log (√π*√(2*π)/2))

theorem sharp18_expansion (hb : 0 < b) :
    log (rankElementary (sharp18Radius b)) = sharp18Main b + log (1+8*b/π) := by
  have hp : sharp18Radius b * √(2*π) = (√π*√(2*π)/2)*(1+8*b/π)/b := by
    have he : 4/√π = 4*√π/π := by
      rw [div_eq_div_iff (sqrt_pos.mpr pi_pos).ne' pi_pos.ne',mul_assoc,mul_self_sqrt pi_pos.le]
    rw [sharp18_radius_eq hb,he]
    field_simp
    ring
  have hr : 0 < sharp18Radius b := by rw [sharp18_radius_eq hb];positivity
  rw [rankElementary,log_mul (by positivity : sharp18Radius b * √(2*π) ≠ 0) (exp_pos _).ne',
    log_exp,sharp18_square hb,hp,log_div (by positivity) hb.ne',log_mul (by positivity) (by positivity)]
  unfold sharp18Main
  ring

theorem sharp18_saving (hb : 0 < b) :
    log (rankElementary (sharp18Radius b)) + (1/b+10/π) <
      log (rankElementary (peak18Radius b)) := by
  have hf := peak18_floor_pos
  have hr : 0 < sharp18Radius b := by unfold sharp18Radius;positivity
  have hl : sharp18Radius b + peak18Floor ≤ peak18Radius b := by
    apply le_max_of_le_left
    unfold sharp18Radius
    linarith only []
  have he := lt_of_lt_of_le (lt_add_of_pos_right _ hf) hl
  have hp := hr.trans he
  have hs : (sharp18Radius b)^2/2 + (1/b+10/π) ≤ (peak18Radius b)^2/2 := by
    have hf' : peak18Floor^2 = 4/π := by
      rw [peak18Floor,div_pow,sq_sqrt pi_pos.le]
      norm_num
    have hl' := pow_le_pow_left₀ (by positivity) hl 2
    have ht : peak18Floor * sharp18Radius b = 2*peak18Floor^2+1/b := by
      rw [sharp18Radius,mul_add,show peak18Floor*(1/(b*peak18Floor)) = 1/b by field_simp; ring]
      ring
    have hg : 5/2*peak18Floor^2 = 10/π := by rw [hf']; ring
    linarith only [hl',hg,ht]
  have hh := log_lt_log (by positivity)
    (mul_lt_mul_of_pos_right he (show 0 < √(2*π) by positivity))
  rw [rankElementary,rankElementary,log_mul (by positivity) (exp_pos _).ne',
    log_mul (by positivity) (exp_pos _).ne',log_exp,log_exp,add_assoc]
  exact add_lt_add_of_lt_of_le hh hs

end Selection
