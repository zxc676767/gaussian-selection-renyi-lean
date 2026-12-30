import Tri8Outer

/-! Separate endpoint bounds on the two sides of the triangle.
They also hold when the other interval has collapsed. -/
noncomputable section
open Real SharpGap
namespace Selection
variable {d e s T : ℝ}

theorem tri8_odds_coarse (hd : 0 ≤ d) (hd' : d ≤ 9/2) (hs : gaussianOddsRate d ≤ s) :
    (23/100)*(2000/1773)*(1+11*d^2/600) ≤ 23/100*s := by
  have h : (2/√π)*(1+11*d^2/600) ≤ s := by
    rcases hd.eq_or_lt with hz|hp
    · subst d
      simpa [gaussianOddsRate] using hs
    rw [gaussianOddsRate,if_neg hp.ne'] at hs
    apply le_trans _ hs
    rw [le_div_iff₀ hp]
    have hc := gaussian_odds_cubic hd hd'
    unfold cubic at hc
    linarith only [hc]
  have hb : √π ≤ (1773:ℝ)/1000 := by
    apply Real.sqrt_le_iff.mpr ⟨by norm_num,?_⟩
    linarith only [pi_lt_d4]
  have hr : (2000:ℝ)/1773 ≤ 2/√π := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr pi_pos)]
    linarith only [hb]
  linarith only [(mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ 1+11*d^2/600)).trans h]

theorem tri8_tip_poly {z : ℝ} (hz : 0.8308664 ≤ z) (hu : z ≤ 1) :
    0.67261*den z < 30-2*z := by
  unfold den
  linarith only [hz,mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hu)]

theorem tri8_long_left (hd : 2.8 ≤ d) (hd' : d ≤ 16/5) (he : 0 ≤ e)
    (ht : 0.296738 ≤ T) :
    fall e (T+0.059225*d+23/300*e) < rise d T := by
  have hd0 : 0 < d := by linarith only [hd]
  have hF := fall_extend (a := 0) le_rfl he
    (show 0 ≤ T+0.059225*d by linarith only [ht,hd])
    (show (0:ℝ) ≤ 23/300 by norm_num)
    (by nlinarith only [ht,hd,sq_nonneg (T+0.059225*d-0.45)])
  rw [sub_zero,show fall 0 (T+0.059225*d)=T+0.059225*d by simp [fall]] at hF
  apply lt_of_le_of_lt hF
  let z := d*0.296738
  have hp := tri8_tip_poly (show 0.8308664 ≤ z by unfold z;linarith only [hd])
    (show z ≤ 1 by unfold z;linarith only [hd'])
  have hh : 0.296738+0.059225*d < rise d 0.296738 := by
    apply lt_of_lt_of_le _ (rise_bound hd0.le _)
    rw [lt_div_iff₀ (den_pos _)]
    have hden := den_pos z
    have heq : 60+6*z+z^2-den z = z*(30-2*z) := by unfold den;ring
    change (0.296738+0.059225*d)*den z < 0.296738*(60+6*z+z^2)
    have h1 := mul_lt_mul_of_pos_left hp (show 0 < z by unfold z;positivity)
    have h2 : 0.059225*d*den z < 0.296738*(z*(30-2*z)) := by
      have ha : 0.059225*d*den z < 0.296738*(z*(0.67261*den z)) := by
        unfold z
        unfold z at hden
        linarith only [mul_pos hd0 hden]
      linarith only [ha,h1]
    linarith only [heq,h2]
  linarith only [hh,rise_increment hd0.le (show (0:ℝ) ≤ 0.296738 by norm_num) ht]

theorem tri8_fall_discount {U t : ℝ} (he : 0 < e) (hu : 1 ≤ e*U) (ht : 0 ≤ t) :
    fall e (U+t)-fall e U ≤ t/2 := by
  have hh : exp (-(e*U)) ≤ 1/2 := by
    rw [exp_neg,inv_eq_one_div,div_le_div_iff₀ (exp_pos _) (by norm_num)]
    linarith only [hu,add_one_le_exp (e*U)]
  have h0 := mul_le_mul_of_nonneg_left (add_one_le_exp (-(e*t))) (exp_pos (-(e*U))).le
  rw [← exp_add,show -(e*U)+ -(e*t) = -(e*(U+t)) by ring] at h0
  rw [fall,fall,if_neg he.ne',if_neg he.ne',← sub_div,div_le_iff₀ he]
  linarith only [h0,mul_le_mul_of_nonneg_right hh (mul_nonneg he.le ht)]

theorem tri8_long_right (hd : 0 ≤ d) (he : 2.91 ≤ e)
    (ht : 0.25944 ≤ T) :
    fall e (T+0.059225*d+23/300*e) < rise d T := by
  have he0 : 0 < e := by linarith only [he]
  have hT : 0 < T := by linarith only [ht]
  let U := T+23/300*e
  have h1 : 1 ≤ e*U := by
    unfold U
    linarith only [mul_le_mul he ht (by norm_num) he0.le,
      pow_le_pow_left₀ (by norm_num) he 2]
  have h2 := tri8_fall_discount he0 h1 (show 0 ≤ 0.059225*d by positivity)
  have h3 : fall e U < T := by
    let A : ℝ := 0.25944+23/300*2.91
    have ha : 0 ≤ A := by unfold A;norm_num
    have hf : fall 2.91 A < 0.25944 := by
      apply lt_of_le_of_lt (fall_bound (by norm_num) _)
      norm_num [A,den]
    have hext := fall_extend (by norm_num : (0:ℝ) ≤ 2.91) he ha
      (by norm_num : (0:ℝ) ≤ 23/300) (by norm_num [A])
    rw [show A+23/300*(e-2.91)=0.25944+23/300*e by unfold A;ring] at hext
    have hinc := fall_increment he0.le
      (show 0 ≤ 0.25944+23/300*e by positivity) (add_le_add_right ht (23/300*e))
    unfold U
    linarith only [hf,hext,hinc]
  have h4 : T+0.03*d ≤ rise d T := by
    rcases hd.eq_or_lt with h|h
    · rw [← h];simp [rise]
    rw [rise,if_neg h.ne',le_div_iff₀ h]
    linarith only [quadratic_le_exp_of_nonneg (mul_pos h hT).le,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) ht 2) (sq_nonneg d),sq_nonneg d]
  rw [show T+0.059225*d+23/300*e=U+0.059225*d by unfold U;ring]
  linarith only [h2,h3,h4,hd]

end Selection

