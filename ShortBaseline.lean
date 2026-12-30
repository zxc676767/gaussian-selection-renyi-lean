import TriadMoments
import GaussianCurvature
import TriadThreshold
import ShortPower
import ShortHazard
import Mathlib.Data.Real.Pi.Bounds

noncomputable section
open Real ProbabilityTheory Set Filter MeasureTheory
open scoped Topology
namespace Selection

theorem short_phi_zero : gaussianPhi 0 = 1/2 := by
  have he := triad_phi_add_neg 0
  rw [neg_zero] at he
  linarith

theorem short_omega_zero :
    79/100 < gaussianOmega 0 ∧ (gaussianOmega 0)^2 < 16/25 := by
  have h := gaussianPhi_mul_omega 0
  rw [short_phi_zero] at h
  have h' := congrArg (fun x : ℝ => x^2) h
  simp only [triad_pdf_sq, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, exp_zero,
    mul_one, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ 2*π), mul_pow] at h'
  have hp : 0 < 2*π := by positivity
  have he : gaussianOmega 0 ^ 2 = 4/(2*π) := by rw [div_eq_mul_inv]; linarith
  have hi : gaussianOmega 0 ^ 2 < 16/25 := by
    rw [he,div_lt_iff₀ hp]
    linarith [pi_gt_d2]
  have hl : (79/100 : ℝ)^2 < gaussianOmega 0 ^ 2 := by
    rw [he,lt_div_iff₀ hp]
    linarith [pi_lt_d2]
  exact ⟨by nlinarith [gaussianOmega_pos 0],hi⟩

theorem short_phi_half : 2/3 < gaussianPhi (1/2) := by
  have hpdf : 1/3 < gaussianPDFReal 0 1 (1/2) := by
    have h := gaussianPhi_mul_omega 0
    rw [short_phi_zero] at h
    have hi : 79/200 < gaussianPDFReal 0 1 0 := by linarith [short_omega_zero.1]
    have he : gaussianPDFReal 0 1 (1/2) = gaussianPDFReal 0 1 0 * exp (-1/8) := by
      norm_num [gaussianPDFReal]
    rw [he]
    have hl : (7:ℝ)/8 ≤ exp (-1/8) := by linarith [add_one_le_exp (-1/8)]
    linarith [mul_le_mul hi.le hl (by norm_num) (gaussianPDFReal_nonneg _ _ _)]
  let f := fun x : ℝ => gaussianPhi x - x/3
  have hd (x : ℝ) : HasDerivAt f (gaussianPDFReal 0 1 x - 1/3) x :=
    (gaussianPhi_deriv x).sub ((hasDerivAt_id' x).div_const 3)
  have hm : StrictMonoOn f (Icc 0 (1/2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
    intro x hx
    rw [interior_Icc,mem_Ioo] at hx
    rw [(hd x).deriv]
    apply sub_pos.mpr
    apply hpdf.trans_le
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith [hx.1,hx.2])) (by positivity)
  have h := hm (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num)) (by norm_num)
  unfold f at h
  rw [short_phi_zero] at h
  linarith

theorem short_w_half {t : ℝ} (_ht : 0 ≤ t) (hh : t ≤ 1/2) :
    2/5 < -deriv gaussianOmega t := by
  have hl : 0 < millsL 0 := millsL_pos _
  have h0 := short_omega_zero
  have hv : 9/25 < millsV 0 := by
    unfold millsV millsL
    nlinarith [h0.2]
  have hvm : StrictMono millsV := strictMono_of_deriv_pos fun x => by
    rw [(millsV_deriv x).deriv]
    exact mul_pos (gaussianOmega_pos _) (millsQ_pos _)
  have hanti : StrictAnti (fun x => -deriv gaussianOmega x) := strictAnti_of_deriv_neg fun x => by
    rw [((gaussianOmega_second x).neg).deriv]
    exact neg_neg_of_pos (mul_pos (gaussianOmega_pos _) (millsQ_pos _))
  apply lt_of_lt_of_le _ (hanti.antitone hh)
  have hd (x : ℝ) : HasDerivAt (fun t => millsL t - (9/25)*t) (millsV x - 9/25) x := by
    simpa using (millsL_deriv x).sub ((hasDerivAt_id' x).const_mul (9/25))
  have hm : StrictMonoOn (fun t => millsL t - (9/25)*t) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
    intro x hx
    rw [interior_Ici,mem_Ioi] at hx
    rw [(hd x).deriv]
    exact sub_pos.mpr (hv.trans (hvm hx))
  have h := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by norm_num : (0:ℝ) ≤ 1/2)) (by norm_num)
  unfold millsL at h
  rw [(gaussianOmega_deriv _).deriv]
  have hb : 47/100 < gaussianOmega (1/2) := by linarith [h0.1]
  nlinarith


theorem short_lsq {x : ℝ} (hx : 0 ≤ x) : 3/2*millsV x < millsL x ^ 2 := by
  let f := fun t => gaussianPhi t ^ 2 * (millsL t ^ 2 - 3/2 * millsV t)
  have hd (t : ℝ) : HasDerivAt f
      (gaussianPhi t ^ 2 * ((2*millsL t-3/2*gaussianOmega t)*millsV t +
        gaussianOmega t * millsL t ^ 2 / 2)) t := by
    convert ((gaussianPhi_deriv t).pow 2).mul
      (((millsL_deriv t).pow 2).sub ((millsV_deriv t).const_mul (3/2))) using 1
    rw [← gaussianPhi_mul_omega]
    unfold millsQ
    norm_num
    ring
  have hm : StrictMonoOn f (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
    intro t ht
    rw [interior_Ici,mem_Ioi] at ht
    rw [(hd t).deriv]
    have h := gaussianOmega_pos t
    have hl : 0 < 2*millsL t-3/2*gaussianOmega t := by unfold millsL; linarith
    have hp := gaussianPhi_pos t
    have hv := millsV_pos t
    positivity
  have h0 : 0 < f 0 := by
    apply mul_pos (pow_pos (gaussianPhi_pos _) _)
    unfold millsV millsL
    nlinarith [short_omega_zero.1]
  exact sub_pos.mp (pos_of_mul_pos_right
    (h0.trans_le (hm.monotoneOn (mem_Ici.mpr le_rfl) hx hx)) (sq_nonneg (gaussianPhi x)))

theorem short_loss_pos {x : ℝ} (hx : 0 ≤ x) :
    3/5 * gaussianOmega x < millsL x * normalLoss x := by
  let f := fun t => normalLoss t - (3/5) * gaussianOmega t / millsL t
  have hd (t : ℝ) : HasDerivAt f
      (gaussianOmega t * (3 * millsV t - 2 * millsL t ^ 2) / (5 * millsL t ^ 2)) t := by
    convert (normalLoss_deriv t).sub (((gaussianOmega_deriv t).const_mul (3/5)).div
      (millsL_deriv t) (millsL_pos t).ne') using 1
    symm
    change -gaussianOmega t - (3/5*(-millsL t * gaussianOmega t)*millsL t -
      (3/5*gaussianOmega t)*millsV t) / millsL t ^ 2 = _ 
    have h := millsL_pos t
    field_simp
    ring
  have ha : StrictAntiOn f (Ici 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
    intro t ht
    rw [interior_Ici,mem_Ioi] at ht
    rw [(hd t).deriv]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (gaussianOmega_pos _)
      (by linarith [short_lsq ht.le])) (by have h := millsL_pos t; positivity)
  have hl : Tendsto (fun t => -gaussianOmega t) atTop (𝓝 0) := by
    simpa using gaussianOmega_tendsto.neg
  have hb : 0 ≤ f (x+1) := by
    apply le_of_tendsto hl
    filter_upwards [eventually_ge_atTop (x+1)] with t ht
    refine le_trans ?_ (ha.antitoneOn (show 0 ≤ x+1 by linarith) (show 0 ≤ t by linarith) ht)
    have h : 3/5 * gaussianOmega t / millsL t ≤ gaussianOmega t := by
      rw [div_le_iff₀ (millsL_pos t)]
      exact mul_le_mul_of_nonneg_right (show 3/5 ≤ millsL t by
        unfold millsL; linarith [gaussianOmega_pos t]) (gaussianOmega_pos t).le |>.trans_eq (mul_comm _ _)
    unfold f
    linarith [normalLoss_pos t]
  have hh := hb.trans_lt (ha hx (show 0 ≤ x+1 by linarith) (by linarith))
  rw [mul_comm (millsL x)]
  exact (div_lt_iff₀ (millsL_pos x)).mp (sub_pos.mp hh)

variable {n : ℕ} {p v : Fin n → ℝ} {i : Fin n}

theorem short_phi_shift {t : ℝ} (ht : t ≤ 0) :
    4/3 * gaussianPhi t ≤ gaussianPhi (t+1/2) := by
  let f := fun t => log (gaussianPhi (t+1/2)) - log (gaussianPhi t)
  have hd (x : ℝ) : HasDerivAt f (gaussianOmega (x+1/2) - gaussianOmega x) x := by
    have h (y : ℝ) := (gaussianPhi_deriv y).log (gaussianPhi_pos y).ne'
    simpa only [f, gaussianOmega, Function.comp_def, mul_one] using
      ((h (x+1/2)).comp x ((hasDerivAt_id' x).add_const (1/2))).sub (h x)
  have ha : StrictAnti f := strictAnti_of_deriv_neg fun x => by
    rw [(hd x).deriv]
    exact sub_neg.mpr (gaussianOmega_strictAnti (by linarith))
  have hm := ha.antitone ht
  unfold f at hm
  rw [zero_add,← log_div (gaussianPhi_pos _).ne' (gaussianPhi_pos _).ne',
    ← log_div (gaussianPhi_pos _).ne' (gaussianPhi_pos _).ne',
    log_le_log_iff (div_pos (gaussianPhi_pos _) (gaussianPhi_pos _))
      (div_pos (gaussianPhi_pos _) (gaussianPhi_pos _)), short_phi_zero] at hm
  rw [← le_div_iff₀ (gaussianPhi_pos t)]
  linarith [short_phi_half]

theorem short_K_shift (hi : 0 < p i) {y : ℝ} (hy : y ≤ v i) :
    4/3 * gaussianK p v y ≤ gaussianK p v (y+1/2) := by
  have hm := mem_positiveSupport.mpr hi
  unfold gaussianK
  rw [← Finset.mul_prod_erase _ (fun j => gaussianPhi (y-v j)) hm,
    ← Finset.mul_prod_erase _ (fun j => gaussianPhi (y+1/2-v j)) hm, ← mul_assoc,
    show y+1/2-v i = y-v i+1/2 by ring]
  refine mul_le_mul (short_phi_shift (sub_nonpos.mpr hy)) ?_
    (Finset.prod_nonneg fun _ _ => (gaussianPhi_pos _).le) (gaussianPhi_pos _).le
  exact Finset.prod_le_prod (fun _ _ => (gaussianPhi_pos _).le)
    (fun _ _ => gaussianPhi_mono (by linarith))

theorem short_quad (t k : ℝ) :
    (if t < 1/2 then 1/10 else 0) - (if t < 0 then 2/15 else 0) <
    k^2 * normalLoss t + 59/30 * (-deriv gaussianOmega t) - 2*k*gaussianOmega t := by
  let w := -deriv gaussianOmega t
  have hw : 0 < w := neg_pos.mpr (gaussianOmega_deriv_range _).2
  have hs := sq_nonneg (k * normalLoss t - gaussianOmega t)
  have hp := normalLoss_pos t
  by_cases ht : t < 0
  · rw [if_pos ht, if_pos (show t < 1/2 by linarith)]
    have hl := lossCurvature_pos t
    unfold lossCurvature at hl
    have ha : 0 < k^2 * normalLoss t + 2 * (-deriv gaussianOmega t) -
        2*k*gaussianOmega t := by
      apply pos_of_mul_pos_right _ hp.le
      linarith
    linarith [(gaussianOmega_deriv_range t).1]
  have hn := le_of_not_gt ht
  have hm := mul_lt_mul_of_pos_right (short_loss_pos hn) (gaussianOmega_pos t)
  have ha : 0 < k^2 * normalLoss t + 5/3 * (-deriv gaussianOmega t) -
      2*k*gaussianOmega t := by
    rw [(gaussianOmega_deriv t).deriv]
    unfold millsL at hm
    apply pos_of_mul_pos_right _ hp.le
    linarith
  rw [if_neg ht]
  by_cases hu : t < 1/2
  · rw [if_pos hu]
    linarith [short_w_half hn hu.le]
  rw [if_neg hu]
  linarith [(gaussianOmega_deriv_range t).2]


theorem short_quad_integral (hp : Law p) (hi : 0 < p i) {y : ℝ}
    (hy : y ≤ v i) (k : ℝ) :
    0 < k^2 * gaussianJ p v y + 59/30 * deriv (deriv (gaussianJ p v)) y -
      2*k*deriv (gaussianJ p v) y := by
  let μ := gaussianSpace n
  let M := supportMax hp v
  let I := fun (b r : ℝ) => ({x | M x < b} : Set (Fin n → ℝ)).indicator (fun _ => r)
  have hI (b r : ℝ) : Integrable (I b r) μ :=
    (integrable_const r).indicator (measurableSet_lt (supportMax_meas hp v) measurable_const)
  have hJ (b r : ℝ) : (∫ x, I b r x ∂μ) = gaussianK p v b * r := by
    unfold I M μ
    rw [integral_indicator (measurableSet_lt (supportMax_meas hp v) measurable_const),
      setIntegral_const,smul_eq_mul,← supportMax_cdf hp]
  let f := fun x => I (y+1/2) (1/10) x - I y (2/15) x
  have hf : Integrable f μ := (hI _ _).sub (hI _ _)
  have hf₀ : 0 ≤ ∫ x, f x ∂μ := by
    unfold f
    rw [integral_sub (hI _ _) (hI _ _), hJ,hJ]
    linarith [short_K_shift hi hy]
  obtain ⟨hi₁, hd₁⟩ := mixtureLoss_first (supportMax_meas hp v) (supportMax_integrable hp v)
    (maxLoss_integrable hp v) gaussianOmega_affine_bound y
  obtain ⟨hi₂, hd₂⟩ := mixtureLoss_second (supportMax_meas hp v) (supportMax_integrable hp v)
    (maxLoss_integrable hp v) gaussianOmega_affine_bound y
  let g := fun x => k^2 * normalLoss (M x-y) + 59/30 * (-deriv gaussianOmega (M x-y)) -
    2*k*gaussianOmega (M x-y)
  have hg' : Integrable (fun x => k^2 * normalLoss (M x-y) +
      59/30 * (-deriv gaussianOmega (M x-y))) μ :=
    ((maxLoss_integrable hp v y).const_mul (k^2)).add (hi₂.const_mul (59/30))
  have hg : Integrable g μ := hg'.sub (hi₁.const_mul (2*k))
  have hfg (x) : f x < g x := by
    simp only [f, I, g, indicator, mem_setOf_eq]
    simpa only [sub_lt_iff_lt_add, add_comm (1/2:ℝ), zero_add] using short_quad (M x-y) k
  have hgt : (∫ x, f x ∂μ) < ∫ x, g x ∂μ := by
    apply lt_of_le_of_ne (integral_mono hf hg fun x => (hfg x).le)
    intro he
    have hz : (∫ x, g x - f x ∂μ) = 0 := by rw [integral_sub hg hf, he, sub_self]
    obtain ⟨x,hx⟩ := ((integral_eq_zero_iff_of_nonneg
      (fun x => (sub_pos.mpr (hfg x)).le) (hg.sub hf)).mp hz).exists
    exact (hfg x).ne' (sub_eq_zero.mp hx)
  have ht := hf₀.trans_lt hgt
  unfold g M μ at ht
  rw [integral_sub hg' (hi₁.const_mul (2*k)), integral_add
      ((maxLoss_integrable hp v y).const_mul (k^2)) (hi₂.const_mul (59/30)),
    integral_mul_left, integral_mul_left, integral_mul_left] at ht
  rw [gaussianJ_loss hp,hd₂.deriv,hd₁.deriv]
  exact ht


theorem gaussianJ_short_convex (hp : Law p) (hi : 0 < p i) (v : Fin n → ℝ) :
    StrictConvexOn ℝ (Iic (v i)) (fun x => gaussianJ p v x ^ (29/59 : ℝ)) :=
  short_power_convex (gaussianJ_pos hp v) (gaussianJ_differentiable hp v)
    (gaussianJ_twice hp v) (by norm_num : (0:ℝ)<59/30)
    (fun _ hx => short_quad_integral hp hi hx.le) (by norm_num) (by norm_num)

theorem PriceSolution.two_short {α h : ℝ} (hs : PriceSolution α h p v)
    (ha : 88/59 ≤ α) : (positiveMasses p).card ≤ 2 := by
  obtain ⟨j,hj,he⟩ := hs.top
  have hc := gaussianJ_short_convex hs.law hj v
  rw [he] at hc
  exact hs.two_of_power_strictConvex (by norm_num : (0:ℝ)<29/59) (by linarith) hc

theorem gaussian_short_min_two [NeZero n] {α h : ℝ} (ha : 88/59 ≤ α)
    (hp : Law p) (he : entropy α p = h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    (positiveMasses p).card ≤ 2 := by
  obtain ⟨v,hs⟩ := min_solution (by linarith : 1 < α) hp he hm
  exact hs.two_short ha

theorem gaussian_short_max_two [NeZero n] {α h : ℝ} (ha : 88/59 ≤ α)
    (hh : 0 < h) (hu : h < Real.log n) (hp : Law p) (he : entropy α p = h)
    (hm : IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    (positiveMasses p).card ≤ 2 := by
  obtain ⟨v,hs,_⟩ := max_solution (by linarith : 1 < α) hh hu hp he hm
  exact hs.two_short ha

end Selection
