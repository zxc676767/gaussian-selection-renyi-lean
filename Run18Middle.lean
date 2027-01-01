import Run18Rise

/-! Control the middle logarithmic slope before estimating the total gap. -/
noncomputable section
open Real SharpGap
namespace Selection

variable {b d e S U V w : ℝ}

theorem sharp18_middle (hd : 0 ≤ d) (he : 0 ≤ e) (hde : 0 < d+e)
    (hs : 0 < S) (hb : 0 < b) (hw : 0 < w) (hw' : 2*b*w^2 = 1)
    (hu : S ≤ U+d/2) (hq : d/4 ≤ U) (hv : V ≤ S+e/2)
    (hl : rise d (b*U) ≤ fall e (b*V)) : S < 3*w := by
  by_contra! h
  have hc : 9/2 ≤ b*S^2 := by
    linarith only [hw',mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2) hb.le]
  have h1 : b*S ≤ rise d (b*U) := by
    rcases hd.eq_or_lt with hz|hz
    · exact (mul_le_mul_of_nonneg_left (by linarith only [hu,hz] : S ≤ U) hb.le).trans
        (rank_rise_basic hd _)
    exact (sharp18_rise hz hs hb hc hu hq).le
  rcases he.eq_or_lt with hz|hz
  · have hh := sharp18_rise (show 0 < d by linarith only [hde,hz]) hs hb hc hu hq
    rw [←hz,fall,if_pos rfl] at hl
    exact hh.not_le (hl.trans (mul_le_mul_of_nonneg_left (by linarith only [hv,hz]) hb.le))
  exact (sharp18_fall hz hs hb hc hv).not_le (h1.trans hl)

end Selection
