import Run18FloorHalf

/-! A linear-logarithmic comparison from z onward. -/
noncomputable section
open Real
namespace Selection

theorem floor18_line {z y c : ℝ} (hz : floor18Z < z) (hc : c ≤ 1/4)
    (hg : c*z ≤ floor18G z) (hy : z ≤ y) :
    log (1+y) < (1-c)*y/2 := by
  have hz' := floor18_z_two.trans hz
  have hz0 := floor18_z_pos.trans hz
  have hy0 := hz0.trans_le hy
  have ht : log (1+z) < (1-c)*z/2 := by
    have hp := floor18_positive hz
    unfold floor18G at hg hp
    linarith only [hp,hg]
  have hp := log_le_sub_one_of_pos (show 0 < (1+y)/(1+z) by positivity)
  rw [log_div (by positivity) (by positivity)] at hp
  have hm : (1+y)/(1+z)-1 ≤ (1-c)*(y-z)/2 := by
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    have he : 2 ≤ (1-c)*(1+z) := by
      have hh : (3/4:ℝ)*3 ≤ (1-c)*(1+z) :=
        mul_le_mul (by linarith only [hc]) (by linarith only [hz']) (by norm_num)
          (by linarith only [hc])
      linarith only [hh]
    linarith only [mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hy)]
  linarith only [ht,hp,hm]

end Selection
