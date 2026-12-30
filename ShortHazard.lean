import LossDerivatives

/-! A global rational bound on the second derivative of the inverse Mills
ratio. A polynomial barrier controls its derivative at a possible peak. -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace Selection

theorem gaussianOmega_second_id (t : ℝ) :
    deriv (deriv gaussianOmega) t = millsL t - (millsL t + gaussianOmega t)*millsV t := by
  rw [(gaussianOmega_second t).deriv]
  unfold millsQ millsV
  ring

theorem gaussianOmega_third (t : ℝ) :
    HasDerivAt (deriv (deriv gaussianOmega))
      (2 * millsV t * (1 - millsV t) -
        (millsL t + gaussianOmega t) * deriv (deriv gaussianOmega) t) t := by
  have he := funext gaussianOmega_second_id
  rw [he]
  convert (millsL_deriv t).sub
    (((millsL_deriv t).add (gaussianOmega_deriv t)).mul (millsV_deriv t)) using 1
  unfold millsQ millsV millsL
  ring

theorem short_barrier_sum {t : ℝ} (h : 1/3 ≤ deriv (deriv gaussianOmega) t) :
    3/2 < millsL t + gaussianOmega t := by
  by_contra! hs
  have hq : millsQ t ≤ 5/4 - 3/2 * gaussianOmega t := by
    unfold millsQ millsV
    linarith [mul_le_mul_of_nonneg_left hs (millsL_pos t).le]
  rw [(gaussianOmega_second t).deriv] at h
  linarith [mul_le_mul_of_nonneg_left hq (gaussianOmega_pos t).le,
    sq_nonneg (12 * gaussianOmega t - 5)]

theorem short_barrier_descent {t : ℝ} (h : 1/3 ≤ deriv (deriv gaussianOmega) t) :
    deriv (deriv (deriv gaussianOmega)) t < 0 := by
  rw [(gaussianOmega_third t).deriv]
  have hs := short_barrier_sum h
  have hp := mul_lt_mul_of_pos_right hs (gaussianOmega_second_pos t)
  linarith [sq_nonneg (2*millsV t - 1)]

theorem short_barrier {f : ℝ → ℝ} (hd : Differentiable ℝ f) {a x C : ℝ}
    (ha : a < x) (hf : f a < C) (hs : ∀ t, C ≤ f t → deriv f t < 0) : f x < C := by
  by_contra! hx
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ha.le)
    hd.continuous.continuousOn
  have hxt : f x ≤ f t := hm (right_mem_Icc.mpr ha.le)
  have hat : a < t := lt_of_le_of_ne ht.1 (by
    intro he
    rw [← he] at hxt
    linarith)
  have hne := hs t (hx.trans hxt)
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

theorem gaussianOmega_second_lt_third (x : ℝ) :
    deriv (deriv gaussianOmega) x < 1/3 := by
  let a := min x (-3) - 1
  have ha : a < x := by unfold a; linarith [min_le_left x (-3)]
  apply short_barrier (f := deriv (deriv gaussianOmega))
    (fun t => (gaussianOmega_third t).differentiableAt) ha _
    (fun _ h => short_barrier_descent h)
  apply (gaussianOmega_second_lt_millsL a).trans
  have hω : 3 < gaussianOmega a := by
    have hl := millsL_pos a
    unfold millsL at hl
    have he : a < -3 := by unfold a; linarith [min_le_right x (-3)]
    linarith
  linarith [sub_pos.mp (millsV_pos a), mul_lt_mul_of_pos_left hω (millsL_pos a)]

end Selection
