import Gap8Obstruction

/-! Refined Gaussian bounds for the asymmetric mode test. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection


theorem gap8_positive_floor : 1 ≤ millsL 0.54 := by
  have hh := gaussianPhi_mul_omega 0.54
  rw [strong_pdf_id] at hh
  have hu := mul_le_mul_of_nonneg_right (strong_CDF_ceil (show (0:ℝ) < 0.54 by norm_num)).le
    (gaussianOmega_pos 0.54).le
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (-((0.54)^2)/2))
    (show 0 ≤ gaussianOmega 0/2 by linarith only [strong_omega_zero.1])
  unfold millsL
  linarith only [hh,he,hu,strong_omega_zero.1]

theorem gap8_cube_decreasing :
    AntitoneOn (fun t => gaussianOmega t*(millsL t)^3) (Ici 2) := by
  have hd (t) : HasDerivAt (fun t => gaussianOmega t*(millsL t)^3)
      (gaussianOmega t*(millsL t)^2*(3*millsV t-(millsL t)^2)) t := by
    convert (gaussianOmega_deriv t).mul ((millsL_deriv t).pow 3) using 1
    unfold millsL
    norm_num
    ring
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
  intro t ht
  rw [(hd t).deriv]
  apply mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (gaussianOmega_pos _).le (sq_nonneg _))
  have h : 2 ≤ millsL t :=
    (mem_Ici.mp (interior_subset ht)).trans (le_add_of_nonneg_right (gaussianOmega_pos t).le)
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h 2,millsV_lt_one t]

theorem gap8_cut_omega {t a : ℝ} {k : ℕ} (ht : 0 ≤ t) (ha : 0 < a)
    (hh : (0.8:ℝ) ≤ a * ((2.71:ℝ)^k * (t^2/2-k+1))) : gaussianOmega t ≤ a := by
  have hphi : 1/2 ≤ gaussianPhi t := by
    rw [← short_phi_zero]
    exact gaussianPhi_mono ht
  have h := gaussianPhi_mul_omega t
  rw [strong_pdf_id] at h
  have hw : gaussianOmega t ≤ 0.8*exp (-(t^2)/2) := by
    linarith only [h,mul_le_mul_of_nonneg_right hphi (gaussianOmega_pos t).le,
      mul_lt_mul_of_pos_right strong_omega_zero.2 (exp_pos (-(t^2)/2))]
  apply hw.trans
  rw [neg_div,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ ha.le
  have h1 : (2.71:ℝ)^k ≤ exp k := by
    simpa only [← exp_nat_mul,mul_one] using pow_le_pow_left₀
      (by norm_num : (0:ℝ) ≤ 2.71) (show 2.71 ≤ exp 1 by linarith only [exp_one_gt_d9]) k
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (t^2/2-k))
    (show 0 ≤ (2.71:ℝ)^k by positivity)
  refine he.trans ((mul_le_mul_of_nonneg_right h1 (exp_pos _).le).trans ?_)
  rw [← exp_add,show (k:ℝ)+(t^2/2-k)=t^2/2 by ring]

theorem gap8_cube_cut {u a t : ℝ} (hu : 2 ≤ u) (ha : 0 < a)
    (h : gaussianOmega u ≤ a) (ht : u+0.056 ≤ millsL t) :
    gaussianOmega t*(millsL t)^3 ≤ a*(u+0.056)^3 := by
  have hl : millsL u ≤ u+0.056 := by
    unfold millsL
    linarith only [gaussianOmega_strictAnti.antitone hu,moment_short_two]
  have he := millsL_strict.le_iff_le.mp (hl.trans ht)
  exact (gap8_cube_decreasing (mem_Ici.mpr hu) (mem_Ici.mpr (hu.trans he)) he).trans
    (mul_le_mul h (pow_le_pow_left₀ (millsL_pos u).le hl 3)
      (pow_nonneg (millsL_pos _).le _) ha.le)

end Selection

