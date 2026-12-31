import Inter11Curve15

noncomputable section
open Real Set Profiles
namespace Selection

variable {w β : ℝ}

set_option maxHeartbeats 600000 in
theorem inter11_cubic14 {x : ℝ} (hx : 0 < x) :
    2*x/(2+x)+2/3*(x/(2+x))^3 < log (1+x) := by
  let f := fun u : ℝ => log (1+u) - (2*u/(2+u)+2/3*(u/(2+u))^3)
  have hd (u : ℝ) (hu : 0 ≤ u) := (((hasDerivAt_id' u).const_add 1).log
    (show (1:ℝ)+u ≠ 0 by positivity)).sub
      ((((hasDerivAt_id' u).const_mul 2).div ((hasDerivAt_id' u).const_add 2)
        (show (2:ℝ)+u ≠ 0 by positivity)).add
        ((((hasDerivAt_id' u).div ((hasDerivAt_id' u).const_add 2)
          (show (2:ℝ)+u ≠ 0 by positivity)).pow 3).const_mul (2/3)))
  have hm : StrictMonoOn f (Icc 0 x) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s hs => (hd s hs.1).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro s hs
    have hp := hs.1
    rw [(hd s hp.le).deriv]
    field_simp
    linarith only [mul_pos (pow_pos hp 4) (sq_pos_of_pos (show 0 < 2+s by positivity))]
  have h := hm (left_mem_Icc.mpr hx.le) (right_mem_Icc.mpr hx.le) hx
  simpa [f,sub_pos] using h

theorem inter11_log14 (hb : 0 < β) (hu : β ≤ 1/14) (hw : 0 < w) :
    28*w/(28+w)+28/3*(w/(28+w))^3 < log (1+β*w)/β := by
  have ht := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1:ℝ) ∈ Ioi 0 by norm_num) (show 1+w/14 ∈ Ioi (0:ℝ) by change 0 < 1+w/14;positivity)
    (show 0 ≤ 1-14*β by linarith only [hu]) (show 0 ≤ 14*β by positivity) (sub_add_cancel _ _)
  simp only [smul_eq_mul,log_one,show (1-14*β)*1+14*β*(1+w/14) = 1+β*w by ring] at ht
  have h := inter11_cubic14 (show 0 < w/14 by positivity)
  rw [show 2+w/14=(28+w)/14 by ring, show 2*(w/14)=2*w/14 by ring,
      div_div_div_cancel_right₀ (by norm_num : (14:ℝ) ≠ 0),
      div_div_div_cancel_right₀ (by norm_num : (14:ℝ) ≠ 0)] at h
  rw [lt_div_iff₀ hb]
  rw [show 2*w/(28+w) = (28*w/(28+w))/14 by ring] at h
  linarith only [ht,mul_lt_mul_of_pos_left h hb]

theorem inter11_log14_far (hb : 0 < β) (hu : β ≤ 1/14) (hw : 0 < w) (h7 : 7.2 ≤ w) :
    inter11Curve w < log (1+β*w)/β := by
  refine lt_of_le_of_lt ?_ (inter11_log14 hb hu hw)
  unfold inter11Curve
  field_simp
  have hh : 0 ≤ 28*w*(30+w)-6*(28+w)^2 := by linarith only [h7,sq_nonneg (w-7.2)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (show 0 ≤ (28+w)*w^2 by positivity) hh]

def inter11Curve14 (w : ℝ) := 29*w/(29+w)

theorem inter11_log14_mid (hb : 0 < β) (hu : β ≤ 1/14) (hw : 0 < w) (h7 : 3.5 ≤ w) :
    inter11Curve14 w < log (1+β*w)/β := by
  refine lt_of_le_of_lt ?_ (inter11_log14 hb hu hw)
  unfold inter11Curve14
  field_simp
  have hh : 0 ≤ 28*w*(29+w)-3*(28+w)^2 := by linarith only [h7,sq_nonneg (w-3.5)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (show 0 ≤ (28+w)*w^2 by positivity) hh]

end Selection
