import StrongShortDensity
import ShortHazard
import MillsBarrier
import MillsDeterminant

/-! Rational Gaussian estimates for five cuts in the third moment. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

theorem moment_short_zero : gaussianOmega 0 / 2 < 39895/100000 := by
  have h := gaussianPhi_mul_omega 0
  rw [short_phi_zero] at h
  have h' := congrArg (fun x : ℝ => x^2) h
  simp only [triad_pdf_sq, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, exp_zero,
    mul_one, inv_pow, sq_sqrt (by positivity : 0 ≤ 2*π), mul_pow] at h'
  have he : (gaussianOmega 0 / 2)^2 = 1/(2*π) := by rw [one_div]; linarith
  have hl : (gaussianOmega 0 / 2)^2 < (39895/100000 : ℝ)^2 := by
    rw [he,div_lt_iff₀ (by positivity : 0 < 2*π)]
    linarith [pi_gt_d4]
  nlinarith

theorem moment_short_exp : exp (-1/8) < 8825/10000 := by
  have he : (1:ℝ) < exp 1 * (8825/10000)^8 := by
    linarith [exp_one_gt_d9]
  have hu : exp (-1/8)^8 < (8825/10000 : ℝ)^8 := by
    rw [← exp_nat_mul, show (↑(8:ℕ) : ℝ)*(-1/8) = -1 by norm_num,exp_neg,inv_lt_iff_one_lt_mul₀
      (exp_pos _)]
    simpa only [mul_comm] using he
  by_contra! h
  exact not_le.mpr hu (pow_le_pow_left₀ (by norm_num) h 8)

theorem moment_short_omega {x a : ℝ} {k : ℕ} (hx : 0 < x) (ha : 0 < a)
    (hk : -(x^2)/2 = k*(-1/8)) (hf : 0 < strongPrimitive x)
    (hb : (39895/100000:ℝ)*(8825/10000)^k <
      a * ((3989/10000)*strongPrimitive x + 1/2)) :
    gaussianOmega x < a := by
  have hw := gaussianPhi_mul_omega x
  rw [strong_pdf_id,hk, exp_nat_mul] at hw
  have hd := mul_le_mul moment_short_zero.le
    (pow_le_pow_left₀ (exp_pos _).le moment_short_exp.le k) (by positivity) (by norm_num)
  have hL : (3989/10000)*strongPrimitive x + 1/2 ≤ gaussianPhi x :=
    (add_le_add_right (mul_le_mul_of_nonneg_right strong_omega_zero.1.le hf.le) _).trans
      (strong_CDF_floor hx)
  apply lt_of_mul_lt_mul_left _ (gaussianPhi_pos x).le
  rw [hw,mul_comm (gaussianPhi x)]
  exact hd.trans_lt (hb.trans_le (mul_le_mul_of_nonneg_left hL ha.le))

theorem moment_short_half : gaussianOmega (1/2) < 51/100 :=
  moment_short_omega (k := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [strongPrimitive]) (by norm_num [strongPrimitive])

theorem moment_short_one : gaussianOmega 1 < 2877/10000 :=
  moment_short_omega (k := 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [strongPrimitive]) (by norm_num [strongPrimitive])

theorem moment_short_three_halves : gaussianOmega (3/2) < 14/100 :=
  moment_short_omega (k := 9) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [strongPrimitive]) (by norm_num [strongPrimitive])

theorem moment_short_far {x a : ℝ} {k : ℕ} (hx : 0 < x) (ha : 0 < a)
    (hk : -(x^2)/2 = k*(-1/8))
    (hb : (x+a)*((39895/100000:ℝ)*(8825/10000)^k) < a*x) :
    gaussianOmega x < a := by
  have hw := gaussianPhi_mul_omega x
  have hw' := gaussianPhi_mul_omega (-x)
  rw [strong_pdf_id,hk,exp_nat_mul] at hw
  rw [strong_pdf_id,neg_sq,hk,exp_nat_mul] at hw'
  have hd := mul_le_mul moment_short_zero.le
    (pow_le_pow_left₀ (exp_pos _).le moment_short_exp.le k) (by positivity) (by norm_num)
  have hm := millsL_pos (-x)
  unfold millsL at hm
  have ht : x*gaussianPhi (-x) < gaussianPhi x * gaussianOmega x := by
    linarith [mul_pos hm (gaussianPhi_pos (-x))]
  apply lt_of_mul_lt_mul_left _ (gaussianPhi_pos x).le
  apply lt_of_mul_lt_mul_left _ hx.le
  have h : (x+a)*(gaussianPhi x * gaussianOmega x) < a*x := by
    rw [hw]
    exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans_lt hb
  linarith only [h, mul_lt_mul_of_pos_left ht ha,
    congrArg (fun y => x*a*y) (triad_phi_add_neg x)]

theorem moment_short_two : gaussianOmega 2 < 56/1000 :=
  moment_short_far (k := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem moment_short_five_halves : gaussianOmega (5/2) < 18/1000 :=
  moment_short_far (k := 25) (by norm_num) (by norm_num) (by norm_num) (by norm_num)



def momentPeak (t : ℝ) := deriv (deriv (deriv gaussianOmega)) t
def momentWeight (t : ℝ) := gaussianPhi t / gaussianOmega t

theorem moment_weight_pos (t : ℝ) : 0 < momentWeight t :=
  div_pos (gaussianPhi_pos _) (gaussianOmega_pos _)

theorem moment_weight_deriv (t : ℝ) :
    HasDerivAt momentWeight ((millsL t + gaussianOmega t)*momentWeight t) t := by
  have hp : HasDerivAt gaussianPhi (gaussianPhi t * gaussianOmega t) t := by
    rw [gaussianPhi_mul_omega]
    exact gaussianPhi_deriv t
  convert hp.div (gaussianOmega_deriv t) (gaussianOmega_pos t).ne' using 1
  unfold millsL momentWeight
  field_simp [(gaussianOmega_pos t).ne']
  ring

theorem moment_peak_id (t : ℝ) :
    momentPeak t = 2*millsV t*(1-millsV t) -
      (millsL t+gaussianOmega t) * deriv (deriv gaussianOmega) t :=
  (gaussianOmega_third t).deriv

theorem moment_peak_deriv (t : ℝ) :
    HasDerivAt momentPeak (3*(1-2*millsV t)*deriv (deriv gaussianOmega) t -
      (millsL t + gaussianOmega t) * momentPeak t) t := by
  have hv : HasDerivAt millsV (deriv (deriv gaussianOmega) t) t := by
    rw [(gaussianOmega_second t).deriv]
    exact millsV_deriv t
  have hw : HasDerivAt gaussianOmega (millsV t - 1) t := by
    convert gaussianOmega_deriv t using 1
    unfold millsV millsL
    ring
  have hd : HasDerivAt (deriv (deriv gaussianOmega)) (momentPeak t) t :=
    (gaussianOmega_third t).differentiableAt.hasDerivAt
  have h := (((hv.const_mul 2).mul (hv.const_sub 1))).sub
    (((millsL_deriv t).add hw).mul hd)
  rw [show momentPeak = fun t => 2*millsV t*(1-millsV t) -
      (millsL t+gaussianOmega t) * deriv (deriv gaussianOmega) t from funext moment_peak_id] at *
  convert h using 1
  ring

theorem moment_rise_deriv (t : ℝ) :
    HasDerivAt (fun t => momentWeight t * momentPeak t)
      (momentWeight t * 3 * (1-2*millsV t)*deriv (deriv gaussianOmega) t) t := by
  convert (moment_weight_deriv t).mul (moment_peak_deriv t) using 1
  ring

theorem moment_v_mono : Monotone millsV := by
  apply monotone_of_deriv_nonneg (fun t => (millsV_deriv t).differentiableAt)
  intro t
  rw [(millsV_deriv t).deriv]
  exact (mul_pos (gaussianOmega_pos _) (millsQ_pos _)).le

theorem moment_early_pos (x : ℝ) (hx : millsV x ≤ 1/2) : 0 < momentPeak x := by
  have hm : MonotoneOn (fun t => momentWeight t * momentPeak t) (Iic x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iic x)
      (fun t _ => (moment_rise_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (moment_rise_deriv t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(moment_rise_deriv t).deriv]
    have hv : millsV t ≤ 1/2 := (moment_v_mono (mem_Iic.mp (interior_subset ht))).trans hx
    exact mul_nonneg (mul_nonneg (mul_nonneg (moment_weight_pos _).le (by norm_num))
      (by linarith)) (gaussianOmega_second_pos t).le
  obtain ⟨a,ha,ha'⟩ := ((eventually_lt_atBot x).and
    (millsL_left_limit.eventually (gt_mem_nhds (gaussianOmega_second_pos x)))).exists
  have h1 := (gaussianOmega_second_lt_millsL a).trans ha'
  obtain ⟨t,ht,hs⟩ := exists_hasDerivAt_eq_slope (deriv (deriv gaussianOmega)) momentPeak ha
    (fun y _ => (gaussianOmega_third y).continuousAt.continuousWithinAt)
    (fun y _ => (gaussianOmega_third y).differentiableAt.hasDerivAt)
  have ht' : 0 < momentPeak t := hs.symm ▸ div_pos (sub_pos.mpr h1) (sub_pos.mpr ha)
  have hp := (mul_pos (moment_weight_pos _) ht').trans_le
    (hm (show t ∈ Iic x from ht.2.le) (mem_Iic.mpr le_rfl) ht.2.le)
  exact pos_of_mul_pos_right hp (moment_weight_pos _).le

theorem moment_pos_before {x y : ℝ} (hxy : x ≤ y) (hy : 0 < momentPeak y) :
    0 < momentPeak x := by
  rcases le_total (millsV x) (1/2) with hm|hm
  · exact moment_early_pos x hm
  have hs : AntitoneOn (fun t => momentWeight t * momentPeak t) (Ici x) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici x)
      (fun t _ => (moment_rise_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (moment_rise_deriv t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(moment_rise_deriv t).deriv]
    have hv : 1/2 ≤ millsV t := hm.trans (moment_v_mono (mem_Ici.mp (interior_subset ht)))
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (moment_weight_pos _).le (by norm_num))
      (by linarith)) (gaussianOmega_second_pos t).le
  have hp := (mul_pos (moment_weight_pos _) hy).trans_le
    (hs (mem_Ici.mpr le_rfl) (mem_Ici.mpr hxy) hxy)
  exact pos_of_mul_pos_right hp (moment_weight_pos _).le



theorem moment_peak_one : 0 < momentPeak 1 := by
  have hp := gaussianOmega_pos 1
  have hu := moment_short_one
  rw [moment_peak_id, (gaussianOmega_second 1).deriv]
  unfold millsQ millsV millsL
  have he : 0 < 2 - 3*gaussianOmega 1 - 12*(gaussianOmega 1)^2 -
      6*(gaussianOmega 1)^3 := by
    linarith only [hu,pow_le_pow_left₀ hp.le hu.le 2,pow_le_pow_left₀ hp.le hu.le 3]
  linarith only [mul_pos hp he]

theorem moment_left : MonotoneOn (deriv (deriv gaussianOmega)) (Iic 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Iic _)
    (fun t _ => (gaussianOmega_third t).continuousAt.continuousWithinAt)
    (fun t _ => (gaussianOmega_third t).differentiableAt.differentiableWithinAt)
  intro t ht
  exact (moment_pos_before (show t ≤ 1 from mem_Iic.mp (interior_subset ht)) moment_peak_one).le

theorem moment_value_bound {t a b : ℝ} (ht : 0 ≤ t) (ha : gaussianOmega t < a)
    (hb : a*(t^2 - 1 + 3*t*a + 2*a^2) ≤ b) :
    deriv (deriv gaussianOmega) t < b := by
  rw [(gaussianOmega_second t).deriv]
  have hp := gaussianOmega_pos t
  have hq : millsQ t ≤ t^2 - 1 + 3*t*a + 2*a^2 := by
    unfold millsQ millsV millsL
    linarith only [mul_le_mul_of_nonneg_left ha.le ht,pow_le_pow_left₀ hp.le ha.le 2]
  exact (mul_lt_mul_of_pos_right ha (millsQ_pos t)).trans_le
    ((mul_le_mul_of_nonneg_left hq (hp.trans ha).le).trans hb)


theorem moment_short_minus_one : gaussianOmega (-1) < 153/100 := by
  by_contra! hw
  have hl : 53/100 ≤ millsL (-1) := by unfold millsL; linarith
  have hv : millsV (-1) ≤ 1891/10000 := by
    have hh := mul_le_mul hl hw (by norm_num) (millsL_pos _).le
    unfold millsV
    linarith
  have he := millsE_pos (-1)
  unfold millsE barrierE at he
  linarith only [he,hv,pow_le_pow_left₀ (millsV_pos _).le hv 2,
    mul_le_mul (show 8109/10000 ≤ 1-millsV (-1) by linarith)
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 53/100) hl 2)
      (by norm_num) (sub_nonneg.mpr (millsV_lt_one _).le)]

theorem moment_value_minus_one {t : ℝ} (ht : t ≤ -1) :
    deriv (deriv gaussianOmega) t < 141/1000 := by
  refine (moment_left (show t ∈ Iic 1 by change t ≤ 1; linarith)
    (show (-1:ℝ) ∈ Iic 1 by norm_num) ht).trans_lt ?_
  have hw := moment_short_minus_one
  have hp := gaussianOmega_pos (-1)
  rw [(gaussianOmega_second (-1)).deriv]
  have he : millsQ (-1) = (2*gaussianOmega (-1)-3)*gaussianOmega (-1) := by
    unfold millsQ millsV millsL
    ring
  have hq : millsQ (-1) ≤ (6/100)*(153/100) := by
    rw [he]
    exact (mul_le_mul_of_nonneg_right (by linarith : 2*gaussianOmega (-1)-3 ≤ 6/100)
      hp.le).trans (mul_le_mul_of_nonneg_left hw.le (by norm_num))
  exact (mul_le_mul hw.le hq (millsQ_pos _).le (by norm_num)).trans_lt (by norm_num)

theorem moment_value_zero {t : ℝ} (ht : t ≤ 0) :
    deriv (deriv gaussianOmega) t < 219/1000 := by
  refine (moment_left (show t ∈ Iic 1 from ht.trans zero_le_one)
    (show (0:ℝ) ∈ Iic 1 by norm_num) ht).trans_lt ?_
  exact moment_value_bound le_rfl (show gaussianOmega 0 < 798/1000 by
    linarith [moment_short_zero]) (by norm_num)

theorem moment_value_half {t : ℝ} (ht : t ≤ 1/2) :
    deriv (deriv gaussianOmega) t < 273/1000 := by
  refine (moment_left (show t ∈ Iic 1 by change t ≤ 1; linarith)
    (show (1/2:ℝ) ∈ Iic 1 by norm_num) ht).trans_lt ?_
  exact moment_value_bound (by norm_num) moment_short_half (by norm_num)

theorem moment_cap {a x C : ℝ}
    (ha : a ≤ x) (hf : deriv (deriv gaussianOmega) a < C)
    (hs : ∀ t, a ≤ t → C ≤ deriv (deriv gaussianOmega) t → momentPeak t < 0) :
    deriv (deriv gaussianOmega) x < C := by
  let f := deriv (deriv gaussianOmega)
  have hd : Differentiable ℝ f := fun t => (gaussianOmega_third t).differentiableAt
  change f x < C
  by_contra! hx
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ha)
    hd.continuous.continuousOn
  have hxt : f x ≤ f t := hm (right_mem_Icc.mpr ha)
  have hat : a < t := lt_of_le_of_ne ht.1 (by
    intro he
    rw [← he] at hxt
    exact (not_lt_of_ge (hx.trans hxt)) hf)
  have hne : deriv f t < 0 := hs t ht.1 (hx.trans hxt)
  apply (not_le_of_gt hne)
  apply ge_of_tendsto (hd t).hasDerivAt.tendsto_slope_zero_left
  have hn : a-t < 0 := sub_neg.mpr hat
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hn)]
    with u hu htu
  have hu' : u < 0 := hu
  have htu' : a-t < u := htu
  rw [smul_eq_mul]
  exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hu'.le)
    (sub_nonpos.mpr (hm (show t+u ∈ Icc a x from ⟨by linarith,by linarith [ht.2]⟩)))

theorem moment_v_upper {a z t : ℝ} (ha : 0 ≤ a) (ht : a ≤ t)
    (hz : gaussianOmega a < z) :
    1-millsV t ≤ (a+z)*z := by
  apply le_trans (sub_le_sub_left (moment_v_mono ht) 1)
  have hp := gaussianOmega_pos a
  unfold millsV millsL
  linarith only [pow_le_pow_left₀ hp.le hz.le 2, mul_le_mul_of_nonneg_left hz.le ha]

theorem moment_value_cap (x : ℝ) :
    deriv (deriv gaussianOmega) x < 297/1000 := by
  have h1 : deriv (deriv gaussianOmega) 1 < 297/1000 :=
    moment_value_bound (by norm_num) moment_short_one (by norm_num)
  rcases le_total x 1 with hx|hx
  · exact (moment_left (show x ∈ Iic 1 from hx) (mem_Iic.mpr le_rfl) hx).trans_lt h1
  apply moment_cap hx h1
  intro t ht h
  rw [moment_peak_id]
  have hp := gaussianOmega_pos t
  have hw := (gaussianOmega_strictAnti.antitone ht).trans moment_short_one.le
  have hv : 1-millsV t ≤ 371/1000 :=
    (moment_v_upper (by norm_num) ht moment_short_one).trans (by norm_num)
  have hs : 1 + 155/100*(1-millsV t) ≤ millsL t + gaussianOmega t := by
    have hr : 0 ≤ 45/100 - 155/100*gaussianOmega t := by linarith
    have hr' : 0 ≤ 1-155/100*gaussianOmega t := by linarith
    unfold millsV millsL
    linarith only [mul_nonneg hr hp.le, mul_nonneg hr' (sub_nonneg.mpr ht)]
  have hl := mul_le_mul hs h (by norm_num)
    (add_pos (millsL_pos _) hp).le
  linarith only [hv,hl,sq_nonneg (1-millsV t-371/1000)]

theorem moment_value_tail {a z b C x : ℝ} (hx : a ≤ x) (ha : 0 < a)
    (hz : gaussianOmega a < z) (hC : 0 < C)
    (hb : z*(a^2 - 1 + 3*a*z + 2*z^2) ≤ C)
    (hv : (a+z)*z ≤ b) (hu : b ≤ 1/2) (h : 2*b*(1-b) < a*C) :
    deriv (deriv gaussianOmega) x < C := by
  apply moment_cap hx (moment_value_bound ha.le hz hb)
  intro t ht hg
  have hm : 1-millsV t ≤ b := (moment_v_upper ha.le ht hz).trans hv
  have hs : a ≤ millsL t + gaussianOmega t := by
    unfold millsL
    linarith [gaussianOmega_pos t]
  rw [moment_peak_id]
  have hl := mul_le_mul hs hg hC.le (ha.le.trans hs)
  linarith only [h,hl,sq_nonneg (1-millsV t-b),
    mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ 1-2*b by linarith)]

theorem moment_value_three_halves {t : ℝ} (ht : 3/2 ≤ t) :
    deriv (deriv gaussianOmega) t < 269/1000 :=
  moment_value_tail (b := 23/100) ht (by norm_num) moment_short_three_halves (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem moment_value_two {t : ℝ} (ht : 2 ≤ t) :
    deriv (deriv gaussianOmega) t < 188/1000 :=
  moment_value_tail (b := 12/100) ht (by norm_num) moment_short_two (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem moment_value_five_halves {t : ℝ} (ht : 5/2 ≤ t) :
    deriv (deriv gaussianOmega) t < 98/1000 :=
  moment_value_tail (b := 5/100) ht (by norm_num) moment_short_five_halves (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Selection
