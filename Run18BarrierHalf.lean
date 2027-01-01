import Run18BarrierRoot

/-! An explicit strict estimate for the reciprocal of the missing
mass. Retaining the half term matters at the constant scale. -/
noncomputable section
open Real Set
namespace Selection

theorem barrier18_half {x : ℝ} (hx : 0 < x) :
    (1+x/2)*(1-exp (-x)) < x := by
  let f := fun y : ℝ => (y-2)*exp y + (y+2)
  have hd (y : ℝ) : HasDerivAt f ((y-1)*exp y+1) y := by
    convert (((hasDerivAt_id' y).sub_const 2).mul (Real.hasDerivAt_exp y)).add
      ((hasDerivAt_id' y).add_const 2) using 1
    ring
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun y => (hd y).continuousAt
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope f _ hx hc.continuousOn (fun t _ => hd t)
  have hl := mul_lt_mul_of_pos_right (Real.add_one_lt_exp (neg_ne_zero.mpr hy.1.ne'))
    (exp_pos y)
  rw [exp_neg,inv_mul_cancel₀ (exp_pos y).ne'] at hl
  have hg : 0 < (y-1)*exp y+1 := by linarith only [hl]
  have ht := (div_pos_iff_of_pos_right (sub_pos.mpr hx)).mp (hg.trans_eq he)
  have hz : f 0 = 0 := by simp [f]
  rw [hz,sub_zero] at ht
  change 0 < (x-2)*exp x + (x+2) at ht
  rw [exp_neg]
  apply lt_of_mul_lt_mul_right _ (exp_pos x).le
  rw [mul_assoc,sub_mul,inv_mul_cancel₀ (exp_pos x).ne']
  linarith only [ht]

theorem barrier18_half_mass {a : ℝ} (ha : 1 < a) :
    (1/(a-1) + 1 + log 2/2)*(1-barrier18R a) < log 2 := by
  have hg := sub_pos.mpr ha
  have ht := log_pos (by norm_num : (1:ℝ) < 2)
  have hp := zero_lt_one.trans ha
  let x := (a-1)*log 2/a
  have hx : 0 < x := div_pos (mul_pos hg ht) hp
  have he : barrier18R a = exp (-x) := by rw [barrier18R,neg_div]
  have hh : (1/(a-1)+1+log 2/2)*x = (1+x/2)*log 2 := by
    unfold x
    field_simp
    ring
  rw [he]
  apply lt_of_mul_lt_mul_right _ hx.le
  rw [mul_right_comm,hh,mul_right_comm]
  exact mul_lt_mul_of_pos_right (barrier18_half hx) ht |>.trans_eq (mul_comm _ _)

end Selection
