import Curve9Gate

/-! Segment bounds for a critical secant, split according to the
relative sizes of the gap and score. -/
noncomputable section
open Real Set
namespace Selection
variable {w z a b d β m t : ℝ}

theorem curve9_segment (hz : 0 < z) (hb : z ≤ b)
    (hh : d*b < 1.098 + (1 - 3/(1+b))) : d*z < log (1+z) := by
  have h : 0 < b := hz.trans_le hb
  have ht : 0 < z/b := div_pos hz h
  have hc := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1:ℝ) ∈ Ioi 0 by norm_num) (show 1+b ∈ Ioi (0:ℝ) by change 0 < 1+b; positivity)
    (sub_nonneg.mpr ((div_le_iff₀ h).mpr (by simpa only [one_mul] using hb)))
    ht.le (sub_add_cancel 1 (z/b))
  have eq : (1-z/b)*1+z/b*(1+b) = 1+z := by
    rw [mul_add,div_mul_cancel₀ _ h.ne']
    ring
  simp only [smul_eq_mul,log_one,eq] at hc
  have hl : d*b < log (1+b) := by
    have hi := log_le_sub_one_of_pos (by positivity : (0:ℝ) < 3/(1+b))
    rw [log_div (by norm_num) (by positivity)] at hi
    linarith only [long_log_three,hi,hh]
  have h1 : z/b*(d*b) < z/b*log (1+b) := mul_lt_mul_of_pos_left hl ht
  rw [mul_comm d b,← mul_assoc,div_mul_cancel₀ _ h.ne'] at h1
  linarith only [hc,h1]

theorem curve9_segment_left (hw : 0 < w) (ha : 0 < a)
    (hz : a*w ≤ z) (hh : d*(2+a*w) ≤ 2*a) :
    d*w < log (1+z) := by
  have h : 0 < a*w := mul_pos ha hw
  have hi : d*w ≤ 2*(a*w)/(2+a*w) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hh hw.le]
  exact lt_of_lt_of_le (hi.trans_lt (localCut_log h))
    (log_le_log (by positivity) (by linarith only [hz]))

theorem curve9_left_bound (hb : 0 < β) (hm : 0 < m)
    (hh : β*m^2 ≤ 1.11)
    (hd : 0.83*m ≤ t) : 0.55*(β*m^2) < log (1+β*t*m) := by
  apply curve9_segment_left (a := 0.83) (by positivity) (by norm_num)
  · linarith only [mul_le_mul_of_nonneg_left hd (mul_pos hb hm).le]
  linarith only [hh]

theorem curve9_right_bound (hb : 0 < β) (hm : 0 < m)
    (hh : β*m^2 ≤ 1.11)
    (hd : 0.7*m ≤ t) : 0.502*(β*m^2) < log (1+β*t*m) := by
  apply curve9_segment_left (a := 0.7) (by positivity) (by norm_num)
  · linarith only [mul_le_mul_of_nonneg_left hd (mul_pos hb hm).le]
  linarith only [hh]

theorem curve9_terminal_bound (hb : 0 < β) (hm : 0 < m)
    (hh : β*m^2 ≤ 1.11)
    (hd : 0.67*m ≤ t) : 0.486*(β*m^2) < log (1+β*t*m) := by
  apply curve9_segment_left (a := 0.67) (by positivity) (by norm_num)
  · linarith only [mul_le_mul_of_nonneg_left hd (mul_pos hb hm).le]
  linarith only [hh]

end Selection
