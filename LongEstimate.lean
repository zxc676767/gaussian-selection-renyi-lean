import LongCDF
import LongRatio
import LongNumeric
import ThresholdTail
import ContactRegion

/-! A uniform long-gap bound for m ≥ 12 obtained directly from
a single cut at m-x. No replacement-law or quadrature input. -/
noncomputable section
open Real MeasureTheory Set
namespace Selection
variable {n : ℕ} {p v : Fin n → ℝ} {α h : ℝ}

theorem long_normal_tail {m : ℝ} (hm : 12 ≤ m) :
    -log (normalLoss m) ≤ m^2/2 + 3*m/10 := by
  have hp : 0 < m := by linarith
  have h₁ : gaussianPhi (-m) ≤ normalLoss m := by
    unfold normalLoss
    linarith [log_le_sub_one_of_pos (gaussianPhi_pos m), triad_phi_add_neg m]
  have h₂ : gaussianOmega (-m) ≤ m+1 := by
    have h := millsL_strict (neg_neg_of_pos hp)
    unfold millsL at h
    have h0 : gaussianOmega 0 ≤ 1 := by
      rw [long_omega_zero, div_le_iff₀ (by positivity)]
      rw [one_mul]
      exact le_sqrt_of_sq_le (by linarith [pi_gt_d4])
    linarith
  have he := gaussianPhi_mul_omega (-m)
  rw [SharpGap.pdf_eq,SharpGap.ga,SharpGap.wo,neg_sq] at he
  have hs : 0 < √(2*π) := by positivity
  have he' := congrArg Real.log he
  rw [log_mul (gaussianPhi_pos _).ne' (gaussianOmega_pos _).ne',
      log_mul (inv_ne_zero hs.ne') (exp_pos _).ne',log_inv,log_exp] at he'
  have hb : log (√(2*π)) ≤ 1 := (log_le_iff_le_exp hs).mpr
    (by linarith [long_sqrt_bound,exp_one_gt_d9])
  linarith only [he',hb,log_le_log (gaussianOmega_pos _) h₂,
    log_le_log (gaussianPhi_pos _) h₁,long_log_size hm]

theorem long_cost_product (hv : ∀ i, 0 < p i → v i ≤ 0) (y : ℝ) :
    -log (gaussianK p v y) ≤ hazardScale y * gaussianReverseSum p v y := by
  rw [gaussianK, Real.log_prod (positiveSupport p) (fun j => gaussianPhi (y-v j)) (fun j _ => (gaussianPhi_pos _).ne'),
    ← Finset.sum_neg_distrib, gaussianReverseSum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have h := hazardScale_anti.antitone (show y ≤ y-v i from
    by linarith [hv i (mem_positiveSupport.mp hi)])
  have hh := mul_le_mul_of_nonneg_right h (gaussianOmega_pos (y-v i)).le
  unfold hazardScale at hh
  rw [div_mul_cancel₀ _ (gaussianOmega_pos _).ne'] at hh
  exact hh

theorem long_cost_score (hp : Law p) (hv : ∀ i, 0 < p i → v i ≤ 0) (x : ℝ) :
    let m := gaussianM p v x
    (-log (gaussianK p v (m-x)) ≤ (7/8 + max (-(m-x)) 0 / 2)*m) := by
  dsimp only
  have hm : 0 ≤ hazardScale (gaussianM p v x-x) :=
    (div_pos (normalLoss_pos _) (gaussianOmega_pos _)).le
  refine (long_cost_product hv _).trans ?_
  exact (mul_le_mul_of_nonneg_left (long_reverse_bound hp v x) hm).trans
    (mul_le_mul_of_nonneg_right (hazardScale_bound _) (gaussianM_pos hp v _).le)

theorem gaussian_long_large (hp : Law p) (hv : ∀ i, 0 < p i → v i ≤ 0)
    (ht : ∃ i, 0 < p i ∧ v i = 0) (x : ℝ)
    (hm : 12 ≤ gaussianM p v x) (hy : gaussianM p v x - x ≤ 5/4) :
    logGap (gaussianJ p v) x < (gaussianM p v x)^2 * log (1+x/gaussianM p v x) := by
  obtain ⟨i,hi,he⟩ := ht
  have hl : x/2 ≤ gaussianM p v x := by
    simpa [he,gaussianM] using gaussianJ_slope hp hi v (-x)
  have hc := long_cost_score hp hv x
  dsimp only at hc
  refine lt_of_le_of_lt ?_ (long_numeric hm hy hl)
  linarith only [hc,long_log_gap_cut hp v ⟨i,hi,he⟩ x (gaussianM p v x),long_normal_tail hm]

end Selection
