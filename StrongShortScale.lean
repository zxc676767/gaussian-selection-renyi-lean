import StrongShortDensity
import MillsScale

noncomputable section
open Real Set MeasureTheory
namespace Selection
variable {n : ℕ} {p v : Fin n → ℝ} {i : Fin n}

theorem strong_K_step (hi : 0 < p i) {a y b r : ℝ} (hy : y-v i ≤ a) (hb : 0 < b)
    (hr : r*gaussianPhi a ≤ gaussianPhi (a+b)) :
    r * gaussianK p v y ≤ gaussianK p v (y+b) := by
  let f := fun t => log (gaussianPhi (t+b)) - log (gaussianPhi t)
  have hd (x : ℝ) : HasDerivAt f (gaussianOmega (x+b) - gaussianOmega x) x := by
    have h (z : ℝ) := (gaussianPhi_deriv z).log (gaussianPhi_pos z).ne'
    simpa only [f, gaussianOmega, Function.comp_def, mul_one] using
      ((h (x+b)).comp x ((hasDerivAt_id' x).add_const b)).sub (h x)
  have ha : StrictAnti f := strictAnti_of_deriv_neg fun x => by
    rw [(hd x).deriv]
    exact sub_neg.mpr (gaussianOmega_strictAnti (by linarith))
  have hm := ha.antitone hy
  unfold f at hm
  rw [← log_div (gaussianPhi_pos _).ne' (gaussianPhi_pos _).ne',
    ← log_div (gaussianPhi_pos _).ne' (gaussianPhi_pos _).ne',
    log_le_log_iff (div_pos (gaussianPhi_pos _) (gaussianPhi_pos _))
      (div_pos (gaussianPhi_pos _) (gaussianPhi_pos _))] at hm
  have ht := (le_div_iff₀ (gaussianPhi_pos _)).mp
    (((le_div_iff₀ (gaussianPhi_pos a)).mpr hr).trans hm)
  have hs := mem_positiveSupport.mpr hi
  unfold gaussianK
  rw [← Finset.mul_prod_erase _ (fun j => gaussianPhi (y-v j)) hs,
    ← Finset.mul_prod_erase _ (fun j => gaussianPhi (y+b-v j)) hs, ← mul_assoc,
    show y+b-v i = y-v i+b by ring]
  refine mul_le_mul ht ?_ (Finset.prod_nonneg fun _ _ => (gaussianPhi_pos _).le)
    (gaussianPhi_pos _).le
  exact Finset.prod_le_prod (fun _ _ => (gaussianPhi_pos _).le)
    (fun _ _ => gaussianPhi_mono (by linarith))

theorem strong_K_head (hi : 0 < p i) {y : ℝ} (hy : y ≤ v i) :
    0 ≤ gaussianK p v (y+1/2) * (123/1000) - gaussianK p v y * (1/20) -
      gaussianK p v (y + -1) * (373/1000) := by
  have hl := strong_K_step hi (show y - v i ≤ 0 by linarith)
    (show (0:ℝ)<1/2 by norm_num) (r := 138/100)
    (by rw [zero_add,short_phi_zero]; linarith [strong_phi_half.1])
  have hr := strong_K_step hi (show y + -1 - v i ≤ -1 by linarith)
    (show (0:ℝ)<1 by norm_num) (r := 1250/397)
    (by rw [neg_add_cancel,short_phi_zero]; linarith [strong_phi_neg_one])
  rw [show y + -1 + 1 = y by ring] at hr
  have hp : 0 ≤ gaussianK p v y := Finset.prod_nonneg fun _ _ => (gaussianPhi_pos _).le
  linarith

theorem strong_scale_neg_one :
    631/1000 < millsL (-1) * normalLoss (-1) / gaussianOmega (-1) := by
  rw [lt_div_iff₀ (gaussianOmega_pos _)]
  have h := mul_lt_mul_of_pos_left strong_loss_neg_one (millsL_pos (-1))
  unfold millsL at *
  linarith [strong_omega_neg_one]

theorem strong_scale_zero :
    693/1000 < millsL 0 * normalLoss 0 / gaussianOmega 0 := by
  rw [millsL,zero_add,mul_div_cancel_left₀ _ (gaussianOmega_pos 0).ne',
    normalLoss, short_phi_zero,one_div,log_inv]
  linarith [log_two_gt_d9]

theorem strong_dominates (k t C : ℝ) (hC : 0 < C)
    (hs : 1/C < millsL t * normalLoss t / gaussianOmega t) :
    0 < k^2 * normalLoss t + C * (-deriv gaussianOmega t) - 2*k*gaussianOmega t := by
  have he := (div_lt_div_iff₀ hC (gaussianOmega_pos t)).mp hs
  have h := mul_lt_mul_of_pos_right he (gaussianOmega_pos t)
  unfold millsL at h
  rw [(gaussianOmega_deriv t).deriv]
  apply pos_of_mul_pos_right _ (normalLoss_pos t).le
  linarith [sq_nonneg (k * normalLoss t - gaussianOmega t)]

theorem strong_w_strict : StrictAnti (fun t => -deriv gaussianOmega t) :=
  strictAnti_of_deriv_neg fun x => by
    rw [((gaussianOmega_second x).neg).deriv]
    exact neg_neg_of_pos (mul_pos (gaussianOmega_pos _) (millsQ_pos _))

theorem strong_quad (t k : ℝ) :
    (if t < 1/2 then 123/1000 else 0) - (if t < 0 then 1/20 else 0) -
      (if t < -1 then 373/1000 else 0) <
    k^2 * normalLoss t + 17/10 * (-deriv gaussianOmega t) - 2*k*gaussianOmega t := by
  by_cases ht : t < -1
  · rw [if_pos ht, if_pos (show t < 1/2 by linarith),if_pos (show t < 0 by linarith)]
    have hl := lossCurvature_pos t
    unfold lossCurvature at hl
    have ha : 0 < k^2 * normalLoss t + 2 * (-deriv gaussianOmega t) -
        2*k*gaussianOmega t := by
      apply pos_of_mul_pos_right _ (normalLoss_pos t).le
      linarith [sq_nonneg (k * normalLoss t - gaussianOmega t)]
    linarith [(gaussianOmega_deriv_range t).1]
  rw [if_neg ht]
  by_cases hn : t < 0
  · rw [if_pos hn,if_pos (show t < 1/2 by linarith)]
    have hs := strong_scale_neg_one.trans_le (millsScale_strict.monotone (le_of_not_gt ht))
    have hd := strong_dominates k t (1000/631) (by norm_num) (by linarith)
    have hw : 636/1000 < -deriv gaussianOmega t := by
      apply lt_trans _ (strong_w_strict hn)
      dsimp only
      rw [(gaussianOmega_deriv 0).deriv]
      nlinarith [strong_omega_zero.1]
    linarith
  rw [if_neg hn]
  have hs := strong_scale_zero.trans_le (millsScale_strict.monotone (le_of_not_gt hn))
  have hd := strong_dominates k t (1000/693) (by norm_num) (by linarith)
  by_cases hu : t < 1/2
  · rw [if_pos hu]
    have hw : 49/100 < -deriv gaussianOmega t := by
      apply lt_trans _ (strong_w_strict hu)
      dsimp only
      rw [(gaussianOmega_deriv (1/2)).deriv]
      nlinarith [strong_omega_half]
    linarith
  rw [if_neg hu]
  linarith [(gaussianOmega_deriv_range t).2]


theorem strong_quad_integral (hp : Law p) (hi : 0 < p i) {y : ℝ}
    (hy : y ≤ v i) (k : ℝ) :
    0 < k^2 * gaussianJ p v y + 17/10 * deriv (deriv (gaussianJ p v)) y -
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
  let f := fun x => I (y+1/2) (123/1000) x - I y (1/20) x - I (y + -1) (373/1000) x
  have ha : Integrable (fun x => I (y+1/2) (123/1000) x - I y (1/20) x) μ :=
    (hI _ _).sub (hI _ _)
  have hf : Integrable f μ := ha.sub (hI _ _)
  have hf₀ : 0 ≤ ∫ x, f x ∂μ := by
    unfold f
    rw [integral_sub ha (hI _ _), integral_sub (hI _ _) (hI _ _), hJ,hJ,hJ]
    exact strong_K_head hi hy
  obtain ⟨hi₁, hd₁⟩ := mixtureLoss_first (supportMax_meas hp v) (supportMax_integrable hp v)
    (maxLoss_integrable hp v) gaussianOmega_affine_bound y
  obtain ⟨hi₂, hd₂⟩ := mixtureLoss_second (supportMax_meas hp v) (supportMax_integrable hp v)
    (maxLoss_integrable hp v) gaussianOmega_affine_bound y
  let g := fun x => k^2 * normalLoss (M x-y) + 17/10 * (-deriv gaussianOmega (M x-y)) -
    2*k*gaussianOmega (M x-y)
  have hg' : Integrable (fun x => k^2 * normalLoss (M x-y) +
      17/10 * (-deriv gaussianOmega (M x-y))) μ :=
    ((maxLoss_integrable hp v y).const_mul (k^2)).add (hi₂.const_mul (17/10))
  have hg : Integrable g μ := hg'.sub (hi₁.const_mul (2*k))
  have hfg (x) : f x < g x := by
    simp only [f, I, g, indicator, mem_setOf_eq]
    simpa only [sub_lt_iff_lt_add, add_comm (1/2:ℝ), add_comm (-1:ℝ), zero_add] using strong_quad (M x-y) k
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
      ((maxLoss_integrable hp v y).const_mul (k^2)) (hi₂.const_mul (17/10)),
    integral_mul_left, integral_mul_left, integral_mul_left] at ht
  rw [gaussianJ_loss hp,hd₂.deriv,hd₁.deriv]
  exact ht


theorem gaussianJ_strong_convex (hp : Law p) (hi : 0 < p i) (v : Fin n → ℝ) :
    StrictConvexOn ℝ (Iic (v i)) (fun x => gaussianJ p v x ^ (7/17 : ℝ)) :=
  short_power_convex (gaussianJ_pos hp v) (gaussianJ_differentiable hp v)
    (gaussianJ_twice hp v) (by norm_num : (0:ℝ)<17/10)
    (fun _ hx => strong_quad_integral hp hi hx.le) (by norm_num) (by norm_num)

theorem PriceSolution.two_strong {α h : ℝ} (hs : PriceSolution α h p v)
    (ha : 24/17 ≤ α) : (positiveMasses p).card ≤ 2 := by
  obtain ⟨j,hj,he⟩ := hs.top
  have hc := gaussianJ_strong_convex hs.law hj v
  rw [he] at hc
  exact hs.two_of_power_strictConvex (by norm_num : (0:ℝ)<7/17) (by linarith) hc

theorem gaussian_strong_min_two [NeZero n] {α h : ℝ} (ha : 24/17 ≤ α)
    (hp : Law p) (he : entropy α p = h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    (positiveMasses p).card ≤ 2 := by
  obtain ⟨v,hs⟩ := min_solution (by linarith : 1 < α) hp he hm
  exact hs.two_strong ha

theorem gaussian_strong_max_two [NeZero n] {α h : ℝ} (ha : 24/17 ≤ α)
    (hh : 0 < h) (hu : h < Real.log n) (hp : Law p) (he : entropy α p = h)
    (hm : IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    (positiveMasses p).card ≤ 2 := by
  obtain ⟨v,hs,_⟩ := max_solution (by linarith : 1 < α) hh hu hp he hm
  exact hs.two_strong ha

end Selection
