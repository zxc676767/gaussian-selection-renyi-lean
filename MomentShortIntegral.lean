import MomentShortNumeric
import LongWindow

/-! Integrate the six cuts against the actual law of the shifted maximum.
The resulting bound uses the Gaussian CDF product at six explicit arguments. -/
noncomputable section
open Real MeasureTheory Set
namespace Selection
variable {n : ℕ} {p : Fin n → ℝ}

set_option maxHeartbeats 500000 in
theorem moment_cuts (t y : ℝ) :
    deriv (deriv gaussianOmega) (t-y) < 98/1000 +
      (if t < y+5/2 then 90/1000 else 0) +
      (if t < y+2 then 81/1000 else 0) +
      (if t < y+3/2 then 28/1000 else 0) -
      (if t < y+1/2 then 24/1000 else 0) -
      (if t < y then 54/1000 else 0) -
      (if t < y-1 then 78/1000 else 0) := by
  rcases lt_or_ge t (y+5/2) with h5|h5
  case inr =>
    rw [if_neg (not_lt.mpr h5),if_neg (show ¬t < y+2 by linarith),
      if_neg (show ¬t < y+3/2 by linarith),if_neg (show ¬t < y+1/2 by linarith),
      if_neg (show ¬t < y by linarith),if_neg (show ¬t < y-1 by linarith)]
    linarith [moment_value_five_halves (show 5/2 ≤ t-y by linarith)]
  rw [if_pos h5]
  rcases lt_or_ge t (y+2) with h4|h4
  case inr =>
    rw [if_neg (not_lt.mpr h4),if_neg (show ¬t < y+3/2 by linarith),
      if_neg (show ¬t < y+1/2 by linarith),if_neg (show ¬t < y by linarith),
      if_neg (show ¬t < y-1 by linarith)]
    linarith [moment_value_two (show 2 ≤ t-y by linarith)]
  rw [if_pos h4]
  rcases lt_or_ge t (y+3/2) with h3|h3
  case inr =>
    rw [if_neg (not_lt.mpr h3),if_neg (show ¬t < y+1/2 by linarith),
      if_neg (show ¬t < y by linarith),if_neg (show ¬t < y-1 by linarith)]
    linarith [moment_value_three_halves (show 3/2 ≤ t-y by linarith)]
  rw [if_pos h3]
  rcases lt_or_ge t (y+1/2) with h1|h1
  case inr =>
    rw [if_neg (not_lt.mpr h1),if_neg (show ¬t < y by linarith),
      if_neg (show ¬t < y-1 by linarith)]
    linarith [moment_value_cap (t-y)]
  rw [if_pos h1]
  rcases lt_or_ge t y with h0|h0
  case inr =>
    rw [if_neg (not_lt.mpr h0),if_neg (show ¬t < y-1 by linarith)]
    linarith [moment_value_half (show t-y ≤ 1/2 by linarith)]
  rw [if_pos h0]
  rcases lt_or_ge t (y-1) with hn|hn
  · rw [if_pos hn]
    linarith [moment_value_minus_one (show t-y ≤ -1 by linarith)]
  rw [if_neg (not_lt.mpr hn)]
  linarith [moment_value_zero (show t-y ≤ 0 by linarith)]

def shortThirdCap (p v : Fin n → ℝ) (y : ℝ) :=
  98/1000 + gaussianK p v (y+5/2)*(90/1000) +
    gaussianK p v (y+2)*(81/1000) +
    gaussianK p v (y+3/2)*(28/1000) -
    gaussianK p v (y+1/2)*(24/1000) -
    gaussianK p v y*(54/1000) -
    gaussianK p v (y-1)*(78/1000)

theorem short_third_cap_le (p v : Fin n → ℝ) (y : ℝ) :
    shortThirdCap p v y ≤ 297/1000 := by
  have hp (t : ℝ) : 0 ≤ gaussianK p v t := Finset.prod_nonneg fun _ _ => (gaussianPhi_pos _).le
  have hu (t : ℝ) : gaussianK p v t ≤ 1 :=
    Finset.prod_le_one (fun _ _ => (gaussianPhi_pos _).le)
      (fun _ _ => gaussianPhi_le_one _)
  unfold shortThirdCap
  linarith only [hu (y+5/2),hu (y+2),hu (y+3/2),hp (y+1/2),hp y,hp (y-1)]

set_option maxHeartbeats 800000 in
theorem gaussianJ_third_cuts (hp : Law p) (v : Fin n → ℝ) (y : ℝ) :
    deriv (deriv (deriv (gaussianJ p v))) y < shortThirdCap p v y := by
  let μ := gaussianSpace n
  let M := supportMax hp v
  let I := fun (b r : ℝ) => ({x | M x < b} : Set (Fin n → ℝ)).indicator (fun _ => r)
  have hI (b r : ℝ) : Integrable (I b r) μ :=
    (integrable_const r).indicator (measurableSet_lt (supportMax_meas hp v) measurable_const)
  have hJ (b r : ℝ) : (∫ x, I b r x ∂μ) = gaussianK p v b * r := by
    unfold I M μ
    rw [integral_indicator (measurableSet_lt (supportMax_meas hp v) measurable_const),
      setIntegral_const,smul_eq_mul,← supportMax_cdf hp]
  let f := fun x => 98/1000 + I (y+5/2) (90/1000) x + I (y+2) (81/1000) x +
    I (y+3/2) (28/1000) x - I (y+1/2) (24/1000) x - I y (54/1000) x - I (y-1) (78/1000) x
  have h0 : Integrable (fun _ : Fin n → ℝ => (98/1000:ℝ)) μ := integrable_const _
  have h1 := h0.add'' (hI (y+5/2) (90/1000))
  have h2 := h1.add'' (hI (y+2) (81/1000))
  have h3 := h2.add'' (hI (y+3/2) (28/1000))
  have h4 := h3.sub' (hI (y+1/2) (24/1000))
  have h5 := h4.sub' (hI y (54/1000))
  have hf : Integrable f μ := h5.sub' (hI (y-1) (78/1000))
  have he : (∫ x, f x ∂μ) = shortThirdCap p v y := by
    have hc : (∫ _x, (98/1000:ℝ) ∂μ) = 98/1000 := by simp [μ]
    unfold f shortThirdCap
    rw [integral_sub h5 (hI (y-1) (78/1000)),integral_sub h4 (hI y (54/1000)),integral_sub h3 (hI (y+1/2) (24/1000)),
      integral_add h2 (hI (y+3/2) (28/1000)),integral_add h1 (hI (y+2) (81/1000)),integral_add h0 (hI (y+5/2) (90/1000)),
      hc,hJ,hJ,hJ,hJ,hJ,hJ]
  obtain ⟨hi,hd⟩ := mixtureLoss_third (supportMax_meas hp v) (supportMax_integrable hp v)
    (maxLoss_integrable hp v) gaussianOmega_affine_bound y
  rw [gaussianJ_loss hp,hd.deriv,← he]
  let g := fun x => deriv (deriv gaussianOmega) (M x-y)
  have hfg (x) : g x < f x := by
    simp only [f,I,g,indicator,mem_setOf_eq]
    exact moment_cuts (M x) y
  change (∫ x, g x ∂μ) < ∫ x, f x ∂μ
  apply lt_of_le_of_ne (integral_mono hi hf (fun x => (hfg x).le))
  intro heq
  have hz : (∫ x, f x - g x ∂μ) = 0 := by rw [integral_sub hf hi,heq,sub_self]
  obtain ⟨x,hx⟩ := ((integral_eq_zero_iff_of_nonneg
    (fun x => (sub_pos.mpr (hfg x)).le) (hf.sub hi)).mp hz).exists
  exact (hfg x).ne' (sub_eq_zero.mp hx)

theorem short_cut_region (hp : Law p) (v : Fin n → ℝ) (x : ℝ)
    (hr : gaussianM p v x * shortThirdCap p v (-x) ≤ gaussianJ p v (-x) *
      ((gaussianM p v x)^2 - deriv (gaussianM p v) x) *
      ((gaussianM p v x)^2 - 2 * deriv (gaussianM p v) x)) :
    gaussianM p v x * deriv (deriv (gaussianM p v)) x <
      2 * (deriv (gaussianM p v) x)^2 :=
  (short_moment_iff hp v x).mpr
    ((mul_lt_mul_of_pos_left (gaussianJ_third_cuts hp v (-x))
      (gaussianM_pos hp v x)).trans_le hr)

theorem short_cut_contact (hp : Law p) (v : Fin n → ℝ) (x β : ℝ)
    (hc : deriv (gaussianM p v) x = β * (gaussianM p v x)^2)
    (hr : shortThirdCap p v (-x) ≤ gaussianJ p v (-x) *
      (gaussianM p v x)^3 * (1-β) * (1-2*β)) :
    gaussianM p v x * deriv (deriv (gaussianM p v)) x <
      2 * (deriv (gaussianM p v) x)^2 :=
  (short_contact_iff hp v x β hc).mpr
    ((gaussianJ_third_cuts hp v (-x)).trans_le hr)

theorem PriceSolution.three_of_cut_tests {v : Fin n → ℝ} {α h : ℝ}
    (hs : PriceSolution α h p v) (ha : 1 < α)
    (hshort : ∀ t : ℝ, 0 < t → gaussianM p v t ≤ 5 ∨ 5/4 ≤ gaussianM p v t - t →
      gaussianJ p v (-t) *
        ((gaussianM p v t)^2 - deriv (gaussianM p v) t) *
        ((gaussianM p v t)^2 - 2 * deriv (gaussianM p v) t) <
          gaussianM p v t * shortThirdCap p v (-t) →
      gaussianM p v t * deriv (deriv (gaussianM p v)) t < 2 * (deriv (gaussianM p v) t)^2)
    (hlong : ∀ t : ℝ, 0 < t → t < 24 → 5 ≤ gaussianM p v t → gaussianM p v t < 12 →
      gaussianM p v t - t ≤ 5/4 →
      logGap (gaussianJ p v) t < (gaussianM p v t)^2 * log (1+t/gaussianM p v t)) :
    (positiveMasses p).card ≤ 3 := by
  apply hs.three_of_residual_tests ha _ hlong
  intro t ht hr _
  rcases lt_or_ge (gaussianJ p v (-t) *
      ((gaussianM p v t)^2 - deriv (gaussianM p v) t) *
      ((gaussianM p v t)^2 - 2 * deriv (gaussianM p v) t))
      (gaussianM p v t * shortThirdCap p v (-t)) with hq|hq
  · exact hshort t ht hr hq
  exact short_cut_region hs.law v t hq

end Selection
