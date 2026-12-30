import TiltPower

/-! Matching the logarithmic derivative of the cdf at the cut instead
of solving a second moment equation gives a strict first moment bound. -/
noncomputable section
open Real MeasureTheory Set Filter
namespace Selection

theorem tiltR_mean {r x m : ℝ} (hr : 1 ≤ r) (hx : 1 ≤ x)
    (he : r*gaussianOmega (m-x) = m) :
    m*(∫ t, tiltD (tiltR r) x t) < ∫ t, tiltD (tiltR r) x t * millsL (t+x) := by
  let B := r * (-deriv gaussianOmega (m-x))
  let f := tiltD (tiltR r) x
  let u := fun t => f t * (r*gaussianOmega t)
  let v := fun t => f t * millsL (t+x)
  have hb : 0 < B := mul_pos (by linarith) (neg_pos.mpr (gaussianOmega_deriv_range _).2)
  have hz : 0 ≤ x := by linarith
  have h₁ : Integrable f := tiltD_int (tiltR_cont r) (tiltR_pos r) (tiltR_bound hr) hz
  have h₂ : Integrable u := tiltR_int hr hz
  have h₃ : Integrable v := tiltD_moment (tiltR_cont r) (tiltR_pos r) (tiltR_bound hr) hx
  have hi : (∫ t, v t) = ∫ t, u t :=
    tiltD_parts (G := fun t => r * gaussianOmega t) (tiltR_deriv r) (tiltR_pos r)
      (tiltR_bound hr) hx h₂
  let H := fun t => u t + B*v t - (1+B)*m*f t
  have hh (t : ℝ) : 0 < H t := by
    have ht := mul_le_mul_of_nonneg_left (long_omega_tangent (m-x) t)
      (by linarith : 0 ≤ r)
    have hs : m ≤ r*gaussianOmega t + B*(t-(m-x)) := by
      unfold B
      linarith only [ht,he]
    have ha : (1+B)*m < r*gaussianOmega t + B*millsL (t+x) := by
      unfold millsL
      linarith only [hs,mul_pos hb (gaussianOmega_pos (t+x))]
    have hf : 0 < f t := mul_pos (tiltR_pos _ _) (gaussianOmega_pos _)
    unfold H u v
    linarith only [mul_lt_mul_of_pos_right ha hf]
  have hc : Continuous f := tiltD_cont (tiltR_cont r) _
  have co : Continuous gaussianOmega :=
    continuous_iff_continuousAt.mpr fun t => (gaussianOmega_deriv t).continuousAt
  have cl : Continuous millsL :=
    continuous_iff_continuousAt.mpr fun t => (millsL_deriv t).continuousAt
  have hcont : Continuous H :=
    ((hc.mul (continuous_const.mul co)).add (continuous_const.mul
      (hc.mul (cl.comp (continuous_id.add continuous_const))))).sub (continuous_const.mul hc)
  have hs : 0 < ∫ t, H t := integral_pos_of_integrable_nonneg_nonzero hcont
    ((h₂.add (h₃.const_mul B)).sub (h₁.const_mul ((1+B)*m))) (fun t => (hh t).le) (hh 0).ne'
  unfold H at hs
  have hsum : Integrable (fun t => u t+B*v t) := h₂.add (h₃.const_mul B)
  rw [integral_sub hsum (h₁.const_mul ((1+B)*m)),
    integral_add h₂ (h₃.const_mul B),integral_mul_left, integral_mul_left,← hi] at hs
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1+B by linarith)
  change (1+B)*(m*(∫ t, f t)) < (1+B)*(∫ t, v t)
  linarith only [hs]

variable {n : ℕ} {p v : Fin n → ℝ}

theorem tiltK_mean (hp : Law p) (ht : ∃ i, 0 < p i ∧ v i = 0)
    {x : ℝ} (hx : 1 ≤ x) :
    gaussianM p v x * gaussianJ p v (-x) =
      ∫ t, tiltD (gaussianK p v) x t * millsL (t+x) := by
  have he : deriv (gaussianJ p v) (-x) =
      ∫ t, tiltD (gaussianK p v) x t * gaussianReverseSum p v t := by
    simp only [gaussianJ_deriv_sum hp,tiltD,sub_neg_eq_add]
  have h := Integrable.of_integral_ne_zero
    (he.symm.trans_ne (gaussianJ_deriv_pos hp v (-x)).ne')
  obtain ⟨i,hi,hi'⟩ := ht
  have hu (t : ℝ) : gaussianK p v t ≤ gaussianPhi t := by
    simpa only [hi',sub_zero] using gaussianK_le hi v t
  rw [tiltD_parts (fisher_K_deriv p v) (long_K_pos p v) hu hx h,← he,gaussianM,
    div_mul_cancel₀ _ (gaussianJ_pos hp v _).ne']

end Selection
