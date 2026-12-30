import Unif8Gate
import Gap8Point
import LocalCutArea

/-! Bounds at a critical secant from the upper endpoint. -/
noncomputable section
open Real Set
namespace Selection
variable {w z β m U t a r : ℝ}

theorem curve9_log_segment (hs : 0 < z) (hb : z ≤ 2.14) :
    0.53*z < log (1+z) := by
  have hr : 0 < z*50/107 := by positivity
  have ht := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1:ℝ) ∈ Ioi 0 by norm_num) (show (3.14:ℝ) ∈ Ioi 0 by norm_num)
    (show 0 ≤ 1-z*50/107 by linarith) hr.le (sub_add_cancel 1 (z*50/107))
  simp only [smul_eq_mul,log_one,show (1-z*50/107)*1+z*50/107*3.14 = 1+z by ring] at ht
  have hl : (1.14:ℝ) < log 3.14 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3/3.14)
    rw [log_div (by norm_num) (by norm_num)] at h
    linarith only [long_log_three,h]
  linarith only [ht,mul_lt_mul_of_pos_left hl hr,hs]

theorem curve9_gate_left (hw : 0 < w) (ha : 0 < a)
    (hz : a*w ≤ z) (hh : 0.53*(2+a*w) ≤ 2*a) :
    0.53*w < log (1+z) := by
  have h : 0 < a*w := mul_pos ha hw
  have hi : 0.53*w ≤ 2*(a*w)/(2+a*w) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hh hw.le]
  exact lt_of_lt_of_le (hi.trans_lt (localCut_log h))
    (log_le_log (by positivity) (by linarith only [hz]))

theorem curve9_gate_range (hβ : 0 < β) (hU : β*U^2 ≤ 0.04)
    (hm : 0 < m) (hd : m-t ≤ U)
    (hw : 0.25 ≤ β*m^2) (hh : β*m^2 ≤ 1.07) :
    0.53*(β*m^2) < log (1+β*t*m) := by
  have hs {a : ℝ} (ha : 0 ≤ a) (hb : 0.04 ≤ β*m^2*a^2) :
      (1-a)*(β*m^2) ≤ β*t*m := by
    have h : U ≤ m*a := by
      by_contra! hu
      have hf := pow_lt_pow_left₀ hu (mul_nonneg hm.le ha) (by decide : (2:ℕ) ≠ 0)
      linarith only [mul_lt_mul_of_pos_left hf hβ,hU,hb]
    linarith only [mul_le_mul_of_nonneg_right (show m-t ≤ m*a from hd.trans h)
      (mul_pos hβ hm).le]
  rcases le_total (β*m^2) 0.4 with h|h
  · exact curve9_gate_left (by positivity) (by norm_num)
      (hs (a := 0.4) (by norm_num) (by linarith only [hw])) (by linarith only [h])
  rcases le_total (β*m^2) 0.75 with h'|h'
  · exact curve9_gate_left (by positivity) (by norm_num)
      (hs (a := 0.32) (by norm_num) (by linarith only [h])) (by linarith only [h'])
  exact curve9_gate_left (by positivity) (by norm_num)
    (hs (a := 0.24) (by norm_num) (by linarith only [h'])) (by linarith only [hh])

theorem curve9_gate_tilt (hm : 31 ≤ m) (hr : 1 ≤ r) :
    m^2/2 + m*hazardScale (m-t) - (log r-log (1+r)/2) ≤
      0.53*(max m t)*m := by
  have hm0 : 0 < m := by linarith
  have hr0 : 0 < r := by linarith
  have hh := log_le_log (by positivity : 0 < 1+r) (show 1+r ≤ 2*r by linarith)
  rw [log_mul (by norm_num) hr0.ne'] at hh
  have hg : hazardScale (m-t) ≤ (max m t-m)/2 + 7/8 := by
    rcases le_total t m with h|h
    · rw [max_eq_left h]
      linarith only [hazardScale_anti.antitone (sub_nonneg.mpr h),hazardScale_zero]
    rw [max_eq_right h]
    have h' := hazardScale_rise.monotone (sub_nonpos.mpr h)
    linarith only [h',hazardScale_zero]
  have hL : 31 ≤ max m t := hm.trans (le_max_left _ _)
  linarith only [hh,log_nonneg hr,log_two_lt_d9,
    mul_le_mul_of_nonneg_left hL hm0.le,mul_le_mul_of_nonneg_left hg hm0.le,hm]

end Selection
