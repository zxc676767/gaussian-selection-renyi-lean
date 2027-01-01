import Run18CrestJoint
import Run18DaggerBounds

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {a b d e u v : ℝ}

theorem crest18_below (hd : 0 ≤ d) (hu : d ≤ u) (hx : 0 < d+u) (hz : d+u < floor18Z) :
    crest18I d u < 0 := by
  have hh : exp ((d+u)/2) < 1+(d+u) :=
    (lt_log_iff_exp_lt (by positivity)).mp (sub_neg.mp (floor18_negative hx hz))
  have he := mul_le_mul_of_nonneg_left (sqrt_le_sqrt hu) (sqrt_nonneg d)
  rw [← sq,sq_sqrt hd] at he
  unfold crest18I
  linarith only [hh,he]

theorem crest18_diagonal (hd : 0 ≤ d) (hz : d ≤ floor18Z/2) : crest18I d d ≤ 0 := by
  rcases hd.eq_or_lt with h|h
  · subst d
    simp [crest18I]
  rcases hz.eq_or_lt with h'|h'
  · have hs : d+d = floor18Z := by linarith only [h']
    rw [crest18I,hs,(floor18_unique floor18_z_pos).mpr rfl,←sq,sq_sqrt hd]
    linarith only [hs]
  exact (crest18_below hd le_rfl (by positivity) (by linarith only [h'])).le

theorem crest18_above (hd : floor18Z/2 ≤ d) (hu : d < u) : 0 < crest18I d u := by
  have hz := floor18_z_two
  have hp : 0 < d := by linarith only [hd,hz]
  have hx := hp.trans hu
  have he : 1+2*d ≤ exp d := by
    rcases hd.eq_or_lt with h|h
    · have hh := (floor18_unique floor18_z_pos).mpr rfl
      rw [h] at hh
      linarith only [h,hh]
    have hl := floor18_positive (by linarith only [h] : floor18Z < 2*d)
    apply le_of_lt
    apply (log_lt_iff_lt_exp (by positivity)).mp
    unfold floor18G at hl
    linarith only [hl]
  have ha : 1+2*d+3*((u-d)/2) < exp ((d+u)/2) := by
    rw [show (d+u)/2 = d+(u-d)/2 by ring,exp_add]
    have h₁ : 3 < exp d := by linarith only [he,hz,hd]
    have h₂ := mul_lt_mul_of_pos_right h₁ (half_pos (sub_pos.mpr hu))
    have h₃ := mul_le_mul_of_nonneg_left (add_one_le_exp ((u-d)/2)) (exp_pos d).le
    linarith only [he,h₂,h₃]
  unfold crest18I
  linarith only [ha,sq_nonneg (√u-√d),sq_sqrt hp.le,sq_sqrt hx.le]

end Selection
