import Inter11Regular

noncomputable section
open Real Set Profiles
namespace Selection

open MeasureTheory

theorem inter11_correction {m : ℝ} (hm : 4.7 ≤ m) (t : ℝ) :
    gaussianOmega t*millsQ t + 3*(millsL t-m)*(1-millsV t) ≤ 1/3 := by
  rcases le_total (millsL t) m with h|h
  · have hv := gaussianOmega_second_lt_third t
    rw [(gaussianOmega_second t).deriv] at hv
    linarith only [hv,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
      (sub_nonneg.mpr (millsV_lt_one t).le)]
  have ht : 3.8 ≤ t := by
    by_contra! hbad
    have hh := millsL_strict hbad
    unfold millsL at hh h
    linarith only [h,hh,hm,gaussianOmega_strictAnti.antitone (by norm_num : (0:ℝ) ≤ 3.8),
      strong_omega_zero.2]
  have he := mul_le_mul_of_nonneg_right (hm.trans h)
    (mul_nonneg (gaussianOmega_pos t).le (sq_nonneg (millsL t)))
  have hq : gaussianOmega t*millsQ t ≤ gaussianOmega t*(millsL t)^2 := by
    unfold millsQ
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (millsV_pos t).le) (gaussianOmega_pos _).le
  have hr : (millsL t-m)*(1-millsV t) ≤ gaussianOmega t*(millsL t)^2 := by
    unfold millsV
    linarith only [mul_nonneg (show 0 ≤ m by linarith only [hm])
      (mul_pos (gaussianOmega_pos t) (millsL_pos t)).le]
  rcases le_total 5 t with h5 | h5
  · linarith only [he,hq,hr,gap8_mid_omega h5]
  have ht0 : 0 < t := by linarith only [ht]
  have hphi : 1/2 ≤ gaussianPhi t := by
    rw [← short_phi_zero]
    exact gaussianPhi_mono ht0.le
  have hh := gaussianPhi_mul_omega t
  rw [strong_pdf_id] at hh
  have hw : gaussianOmega t ≤ exp (-(t^2)/2) := by
    linarith only [hh,mul_le_mul_of_nonneg_right hphi (gaussianOmega_pos t).le,
      mul_lt_mul_of_pos_right strong_omega_zero.2 (exp_pos (-(t^2)/2)),exp_pos (-(t^2)/2)]
  have h7 : 900 ≤ exp 7 := by
    rw [show (7:ℝ) = (↑(7:ℕ):ℝ)*1 by norm_num,exp_nat_mul]
    exact (show (900:ℝ) ≤ (8/3)^7 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) 7)
  have ht2 : 7 ≤ t^2/2 := by
    linarith only [pow_le_pow_left₀ (by norm_num) ht 2]
  have hl : millsL t ≤ 6 := by
    unfold millsL
    linarith only [strong_omega_zero.2,gaussianOmega_strictAnti.antitone ht0.le,h5]
  have hw' : gaussianOmega t ≤ 1/900 := by
    rw [neg_div,exp_neg] at hw
    exact hw.trans (by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) (h7.trans (exp_le_exp.mpr ht2)))
  have hv := mul_le_mul hw' (pow_le_pow_left₀ (millsL_pos t).le hl 2)
    (sq_nonneg _) (by norm_num)
  linarith only [hq,hr,hv]

theorem inter11_point {m : ℝ} (hm : 4.7 ≤ m) (t : ℝ) :
    gaussianOmega t * (reg8R t-3*m*millsQ t+(3*m^2+26/5)*millsL t-m^3) ≤
      (11/5)*exp (1/2-m) * gaussianOmega (t-1) + (26/5*m-28/15)*gaussianOmega t := by
  have he := curve10_remainder (millsL t-m)
  have hv := inter11_correction hm t
  have hp := mul_le_mul_of_nonneg_left (reg8_translate t) (exp_pos (1/2-m)).le
  rw [← mul_assoc,← exp_add,show 1/2-m+(millsL t-1/2) = millsL t-m by ring] at hp
  have h0 : reg8R t-3*m*millsQ t+(3*m^2+26/5)*millsL t-m^3 ≤
      (11/5)*exp (millsL t-m)+(26/5*m-28/15) := by
    unfold reg8R millsQ
    unfold millsQ at hv
    linarith only [he,hv]
  linarith only [hp, mul_le_mul_of_nonneg_left h0 (gaussianOmega_pos t).le]

set_option maxHeartbeats 600000 in
theorem inter11_integrated {K : ℝ → ℝ} (hk : MomentZoneKernel K) (y m : ℝ) (hm : 4.7 ≤ m) :
    deriv (deriv (deriv (momentZoneJ K))) y -
      3*m*deriv (deriv (momentZoneJ K)) y + (3*m^2+26/5)*deriv (momentZoneJ K) y -
      m^3*momentZoneJ K y ≤
      11/5*exp (1/2-m)*momentZoneJ K (y+1)+(26/5*m-28/15)*momentZoneJ K y := by
  obtain ⟨h1,e1⟩ := momentZone_first hk y
  obtain ⟨h2,e2⟩ := momentZone_second hk y
  obtain ⟨h3,e3⟩ := reg8_third hk y
  have hg := (hk.2.2 (y+1)).const_mul (11/5*exp (1/2-m))
  have hj := (hk.2.2 y).const_mul (26/5*m-28/15:ℝ)
  have hh := (h3.sub' (h2.const_mul (3*m))).add'' (h1.const_mul (3*m^2+26/5))
  have hi := (hk.2.2 y).const_mul (m^3)
  rw [e3.deriv,e2.deriv,e1.deriv,momentZoneJ,momentZoneJ]
  rw [← integral_mul_left,← integral_mul_left,← integral_mul_left,← integral_mul_left,
    ← integral_mul_left,← integral_sub h3 (h2.const_mul (3*m)),
    ← integral_add (h3.sub' (h2.const_mul (3*m))) (h1.const_mul (3*m^2+26/5)),
    ← integral_sub hh hi,← integral_add hg hj]
  refine integral_mono (hh.sub' hi) (hg.add'' hj) ?_
  intro t
  dsimp only
  rw [show t-(y+1) = t-y-1 by ring]
  linarith only [mul_le_mul_of_nonneg_left (inter11_point hm (t-y)) (hk.2.1 t).le]

variable {n : ℕ} {p : Fin n → ℝ}

set_option maxHeartbeats 600000 in
theorem gaussianM_second_inter11 (hp : Law p) (v : Fin n → ℝ) (x : ℝ)
    (h6 : 4.7 ≤ gaussianM p v x) :
    deriv (deriv (gaussianM p v)) x ≤ 1.8 := by
  let m := gaussianM p v x
  let J := gaussianJ p v
  have hj : 0 < J (-x) := gaussianJ_pos hp v _
  have hu : deriv (deriv (deriv J)) (-x) - 3*m*deriv (deriv J) (-x) +
      (3*m^2+26/5)*deriv J (-x) - m^3*J (-x) ≤
      11/5*exp (1/2-m)*J (-x+1)+(26/5*m-28/15)*J (-x) :=
    inter11_integrated (nearKernel hp v) (-x) m h6
  have ht := mul_le_mul_of_nonneg_left (reg8_tangent hp v x) (exp_pos (1/2-m)).le
  change exp (1/2-m)*J (-x+1) ≤ exp (1/2-m)*(exp m*J (-x)) at ht
  rw [← mul_assoc,← exp_add,show 1/2-m+m=1/2 by ring] at ht
  have hhalf : exp (1/2) ≤ 5/3 := by
    have he : exp (1/2)*exp (1/2) = exp 1 := by rw [← exp_add];norm_num
    nlinarith only [he,exp_one_lt_d9,sq_nonneg (exp (1/2)-5/3)]
  have hm : m*J (-x)=deriv J (-x) := div_mul_cancel₀ _ hj.ne'
  have he := (gaussianM_hasDerivAt hp (gaussianJ_twice hp v) x).deriv
  rw [gaussianM_second_formula hp,he]
  change 3*m*(m^2 - deriv (deriv J) (-x)/J (-x)) - m^3 +
    deriv (deriv (deriv J)) (-x) / J (-x) ≤ 1.8
  apply le_of_mul_le_mul_right _ hj
  rw [add_mul,sub_mul,div_mul_cancel₀ _ hj.ne',mul_assoc (3*m),sub_mul,
    div_mul_cancel₀ _ hj.ne']
  linarith only [hu,ht,mul_le_mul_of_nonneg_right hhalf hj.le,
    congrArg (fun z => m^2*z) hm,hm]

end Selection
