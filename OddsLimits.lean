import OddsDefs

/-! Symmetry, normalization and both comparison inequalities in log coordinates. -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace BinaryTest
variable {A : ℝ → ℝ} {p : ℝ}

theorem regular.pos (h : regular A) {t : ℝ} (ht : 0 < t) : 0 < A t :=
  (h t ht).2.1.trans (h t ht).2.2

theorem exponent_pos (h : regular A) (h0 : A 0 = 1) (hc : ContinuousAt A 0) :
    0 < exponent A := by
  have hm : StrictMonoOn A (Icc 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · intro t ht
      rcases ht.1.eq_or_lt with ht' | ht'
      · rw [← ht']
        exact hc.continuousWithinAt
      exact (h t ht').1.continuousAt.continuousWithinAt
    rw [interior_Icc]
    intro t ht
    exact pos_of_mul_pos_right (h t ht.1).2.1 ht.1.le
  have h1 := hm (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
  rw [h0] at h1
  exact div_pos (log_pos (by norm_num)) (log_pos h1)

theorem gap_zero (A : ℝ → ℝ) : gap A (exponent A) 0 = 0 := by
  simp only [gap, exp_zero, mul_zero, one_add_one_eq_two, exponent]
  rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ (ne_of_gt (log_pos (by norm_num : (1:ℝ)<2)))]
  exact sub_self _

theorem gap_continuous (h : regular A) (p : ℝ) : Continuous (gap A p) := by
  have he : Continuous (fun s => A (exp s)) :=
    continuous_iff_continuousAt.mpr fun s =>
      (h _ (exp_pos s)).1.continuousAt.comp continuous_exp.continuousAt
  exact (he.log fun s => (h.pos (exp_pos s)).ne').sub
    (((continuous_const.add (continuous_exp.comp (continuous_const.mul continuous_id))).log
      fun _ => (add_pos zero_lt_one (exp_pos _)).ne').div_const _)


theorem gap_even (h : regular A) (hsym : ∀ t : ℝ, 0 < t → A t = t * A t⁻¹)
    (hp : 0 < p) (s : ℝ) : gap A p s = gap A p (-s) := by
  have ha : log (A (exp s)) = s + log (A (exp (-s))) := by
    rw [hsym _ (exp_pos _), ← exp_neg,
      log_mul (exp_pos _).ne' (h.pos (exp_pos _)).ne', log_exp]
  have hb : log (1 + exp (p*s)) = p*s + log (1 + exp (p * -s)) := by
    have he : 1 + exp (p*s) = exp (p*s) * (1 + exp (p * -s)) := by
      rw [mul_add, mul_one, ← exp_add, mul_neg, add_neg_cancel, exp_zero, add_comm]
    rw [he, log_mul (exp_pos _).ne' (add_pos zero_lt_one (exp_pos _)).ne', log_exp]
  unfold gap
  rw [ha, hb, add_div, mul_div_cancel_left₀ _ hp.ne']
  ring

theorem gap_negative_iff (h : regular A) (s : ℝ) :
    gap A p s < 0 ↔ A (exp s) < (1 + (exp s)^p)^(1/p) := by
  have hb : 0 < 1 + (exp s)^p := add_pos zero_lt_one (rpow_pos_of_pos (exp_pos s) _)
  rw [← log_lt_log_iff (h.pos (exp_pos s)) (rpow_pos_of_pos hb _), log_rpow hb,
    rpow_def_of_pos (exp_pos s), log_exp, mul_comm s p, one_div, inv_mul_eq_div]
  exact sub_neg

theorem gap_positive_iff (h : regular A) (s : ℝ) :
    0 < gap A p s ↔ (1 + (exp s)^p)^(1/p) < A (exp s) := by
  have hb : 0 < 1 + (exp s)^p := add_pos zero_lt_one (rpow_pos_of_pos (exp_pos s) _)
  rw [← log_lt_log_iff (rpow_pos_of_pos hb _) (h.pos (exp_pos s)), log_rpow hb,
    rpow_def_of_pos (exp_pos s), log_exp, mul_comm s p, one_div, inv_mul_eq_div]
  exact sub_pos


theorem gap_tendsto (h : regular A) (h0 : A 0 = 1) (hc : ContinuousAt A 0)
    (hsym : ∀ t : ℝ, 0 < t → A t = t * A t⁻¹) (hp : 0 < p) :
    Tendsto (gap A p) atTop (𝓝 0) := by
  have ha : Tendsto (fun s : ℝ => A (exp (-s))) atTop (𝓝 1) := by
    rw [← h0]
    exact hc.tendsto.comp tendsto_exp_neg_atTop_nhds_zero
  have hb : Tendsto (fun s : ℝ => 1 + exp (p * -s)) atTop (𝓝 1) := by
    have hl : Tendsto (fun s : ℝ => p * s) atTop atTop :=
      Tendsto.const_mul_atTop hp tendsto_id
    simpa only [mul_neg, add_zero, Function.comp_def] using
      (tendsto_exp_neg_atTop_nhds_zero.comp hl).const_add 1
  have he : Tendsto (fun s => gap A p (-s)) atTop (𝓝 0) := by
    simpa only [gap, log_one, zero_div, sub_zero] using
      (ha.log one_ne_zero).sub ((hb.log one_ne_zero).div_const p)
  exact he.congr' (Eventually.of_forall fun s => (gap_even h hsym hp s).symm)


theorem ratio_derivative_lt {R : ℝ → ℝ} (h0 : R 0 = 0)
    (hd : DifferentiableAt ℝ R 0) (hm : StrictMonoOn (fun s => R s / s) (Ioi 0))
    (hex : ∃ s, 0 < s ∧ R s / s < p) : deriv R 0 < p := by
  obtain ⟨s, hs, hs'⟩ := hex
  have hl : Tendsto (fun t => R t / t) (𝓝[>] (0 : ℝ)) (𝓝 (deriv R 0)) := by
    simpa only [zero_add, h0, sub_zero, smul_eq_mul, inv_mul_eq_div] using
      hd.hasDerivAt.tendsto_slope_zero_right
  refine lt_of_le_of_lt (le_of_tendsto hl ?_) hs'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hs)]
    with t ht hlt
  exact (hm ht hs hlt).le

end BinaryTest
