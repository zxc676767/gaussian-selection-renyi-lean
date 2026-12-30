import TailDelta

noncomputable section
open Real Set
namespace Selection

theorem tail_cell {a b m v L : ℝ}
    (hm : 5 ≤ m) (hv : 0 ≤ v) (ha : a ≤ v) (hb : v/m ≤ b)
    (hL : hazardScale (-a) - a/2 ≤ L) (h0 : 0 ≤ L)
    (he : (L+0.07)/5 + 0.5 + b/2 < log (2+b)) :
    m^2/2 + m*hazardScale (-v) + 0.35 < m^2*log (2+v/m) := by
  have mp : 0 < m := by linarith
  have ht : 0 ≤ v/m := by positivity
  have hb' : 0 ≤ b := ht.trans hb
  have hp : 0 < 2+v/m := by positivity
  have hd := hazardScale_rise.monotone (neg_le_neg ha)
  have hh : hazardScale (-v) - v/2 ≤ L := by linarith
  have hl := log_le_sub_one_of_pos (show 0 < (2+b)/(2+v/m) by positivity)
  rw [log_div (by positivity) hp.ne'] at hl
  have hg : (2+b)/(2+v/m) ≤ 1 + (b-v/m)/2 := by
    rw [div_le_iff₀ hp]
    linarith only [mul_nonneg ht (sub_nonneg.mpr hb)]
  have hr : (L+0.07)/5 + 0.5 + (v/m)/2 < log (2+v/m) := by linarith
  have hw := mul_lt_mul_of_pos_left hr (pow_pos mp 2)
  rw [mul_add,show m^2*((v/m)/2) = m*v/2 by field_simp;ring] at hw
  linarith only [hw,mul_le_mul_of_nonneg_left hh mp.le,
    mul_nonneg (mul_nonneg mp.le (sub_nonneg.mpr hm))
      (show 0 ≤ L+0.07 by linarith),hm]

theorem tail_numeric_left {m v : ℝ} (hm : 5 ≤ m) (hv : 0 ≤ v) (hu : v ≤ m) :
    m^2/2 + m*hazardScale (-v) + 0.35 < m^2*log (2+v/m) := by
  have mp : 0 < m := by linarith
  obtain ⟨ha,hb,hc,hd,he⟩ := tail_delta_checks
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := tail_log_floors
  have h₀ : hazardScale (-0) - 0/2 ≤ 0.875 := by
    rw [neg_zero]
    linarith [hazardScale_zero]
  rcases le_total v 0.85 with hl|hu0
  · apply tail_cell (b := 0.17) hm hv hv ((div_le_iff₀ mp).mpr (by linarith only [hl,hm])) h₀ (by norm_num)
    rw [show (2:ℝ)+0.17=2.17 by norm_num]
    linarith only [h₁]
  rcases le_total v 1.7 with hl|hu1
  · apply tail_cell (b := 0.34) hm hv hu0 ((div_le_iff₀ mp).mpr (by linarith only [hl,hm])) ha (by norm_num)
    rw [show (2:ℝ)+0.34=2.34 by norm_num]
    linarith only [h₂]
  rcases le_total v 3 with hl|hu2
  · apply tail_cell (b := 0.6) hm hv hu1 ((div_le_iff₀ mp).mpr (by linarith only [hl,hm])) hb (by norm_num)
    rw [show (2:ℝ)+0.6=2.6 by norm_num]
    linarith only [h₃]
  rcases le_total v 4 with hl|hu3
  · apply tail_cell (b := 0.8) hm hv hu2 ((div_le_iff₀ mp).mpr (by linarith only [hl,hm])) hc (by norm_num)
    rw [show (2:ℝ)+0.8=2.8 by norm_num]
    linarith only [h₄]
  rcases le_total v 4.75 with hl|hu4
  · apply tail_cell (b := 0.95) hm hv hu3 ((div_le_iff₀ mp).mpr (by linarith only [hl,hm])) hd (by norm_num)
    rw [show (2:ℝ)+0.95=2.95 by norm_num]
    linarith only [h₅]
  apply tail_cell (b := 1) hm hv hu4 ((div_le_iff₀ mp).mpr (by linarith only [hu])) he (by norm_num)
  rw [show (2:ℝ)+1=3 by norm_num]
  linarith only [h₆]

theorem tail_negative {m x r : ℝ} (hm : 5 ≤ m) (hx : m ≤ x) (hu : x/2 ≤ m) (hr : 1 ≤ r) :
    m^2/2 + m*hazardScale (m-x) - (log r - log (1+r)/2) < m^2*log (1+x/m) := by
  have hp : 0 < r := by linarith
  have hh := log_le_log (by positivity : 0 < 1+r) (show 1+r ≤ 2*r by linarith)
  rw [log_mul (by norm_num) hp.ne'] at hh
  have hb : -(log r - log (1+r)/2) ≤ 0.35 := by linarith [log_two_lt_d9,log_nonneg hr]
  have h := tail_numeric_left hm (sub_nonneg.mpr hx) (by linarith)
  rw [neg_sub, show 2+(x-m)/m=1+x/m by
    have mp : 0 < m := by linarith
    field_simp
    ring] at h
  linarith only [h,hb]

end Selection
