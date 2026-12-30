import MaxMixture
import LongScore

/-! Lower bound from a single cut of the distribution of the maximum. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Set
namespace Selection
variable {n : ℕ} {p : Fin n → ℝ}

theorem long_K_pos (p v : Fin n → ℝ) (z : ℝ) : 0 < gaussianK p v z :=
  Finset.prod_pos fun _ _ => gaussianPhi_pos _

theorem long_K_mono (p v : Fin n → ℝ) : Monotone (gaussianK p v) := by
  intro a b hab
  unfold gaussianK
  apply Finset.prod_le_prod (fun _ _ => (gaussianPhi_pos _).le)
  exact fun _ _ => gaussianPhi_mono (sub_le_sub_right hab _)

theorem long_cut (hp : Law p) (v : Fin n → ℝ) (x y : ℝ) :
    gaussianK p v y * normalLoss (y+x) ≤ gaussianJ p v (-x) := by
  have hi := gaussianJ_kernel_integrable hp v (-x)
  have hh := (mills_tail_integrable y (-x)).const_mul (gaussianK p v y)
  rw [← sub_neg_eq_add y x, ← mills_tail_integral, ← integral_mul_left]
  apply le_trans (setIntegral_mono_on hh hi.integrableOn measurableSet_Ioi ?_)
  · exact setIntegral_le_integral hi (Filter.Eventually.of_forall fun t =>
      (gaussianJ_kernel_pos p v (-x) t).le)
  intro t ht
  exact mul_le_mul_of_nonneg_right (long_K_mono p v (le_of_lt ht)) (gaussianOmega_pos _).le

theorem long_J_top (hp : Law p) (v : Fin n → ℝ)
    (h : ∃ i, 0 < p i ∧ v i = 0) : gaussianJ p v 0 ≤ 1 := by
  obtain ⟨i,hi,he⟩ := h
  have hh : (∫ t, gaussianPDFReal 0 1 t) = 1 := by
    simpa using (integral_stdGaussian_density (fun _ => 1)).symm
  rw [← hh]
  apply integral_mono (gaussianJ_kernel_integrable hp v 0) (integrable_gaussianPDFReal _ _)
  intro t
  have hK := gaussianK_le hi v t
  rw [he,sub_zero] at hK
  change gaussianK p v t * gaussianOmega (t-0) ≤ _
  rw [sub_zero, ← gaussianPhi_mul_omega]
  exact mul_le_mul_of_nonneg_right hK (gaussianOmega_pos _).le

theorem long_log_gap_cut (hp : Law p) (v : Fin n → ℝ)
    (h : ∃ i, 0 < p i ∧ v i = 0) (x m : ℝ) :
    logGap (gaussianJ p v) x ≤ -log (gaussianK p v (m-x)) - log (normalLoss m) := by
  have hi := long_cut hp v x (m-x)
  rw [sub_add_cancel] at hi
  have hk := long_K_pos p v (m-x)
  have hl := normalLoss_pos m
  have hj := gaussianJ_pos hp v
  have ht := log_le_log (mul_pos hk hl) hi
  rw [log_mul hk.ne' hl.ne'] at ht
  rw [logGap, log_div (hj 0).ne' (hj (-x)).ne']
  linarith [log_nonpos (hj 0).le (long_J_top hp v h)]

end Selection
