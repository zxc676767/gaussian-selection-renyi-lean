import Gap8Universal

/-! A quantitative lower barrier over an interval proportional to
the initial score. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection


theorem gap8_fade {m l : ℝ} (hm : 64 ≤ m) (hl : m-l ≤ 1) (t : ℝ) :
    m*(1-millsV t) ≤ 1 + m*(millsL t-l)^2 := by
  have hm0 : 0 ≤ m := by linarith only [hm]
  rcases le_total (millsL t) (m/2) with h|h
  · have hs : 1 ≤ (millsL t-l)^2 := by
      linarith only [sq_nonneg (millsL t-l+1),h,hl,hm]
    linarith only [mul_le_mul_of_nonneg_left hs hm0,mul_nonneg hm0 (millsV_pos t).le]
  have ht : 5 ≤ t := by
    by_contra! hbad
    have hh := millsL_strict hbad
    unfold millsL at hh h
    linarith only [h,hh,hm,gaussianOmega_strictAnti.antitone (by norm_num : (0:ℝ) ≤ 5),
      strong_omega_zero.2]
  have hq : m ≤ (millsL t)^2 := by
    linarith only [h,hm,sq_nonneg (millsL t-2)]
  have hh := mul_le_mul_of_nonneg_right hq (mul_pos (gaussianOmega_pos t) (millsL_pos t)).le
  unfold millsV
  linarith only [hh,gap8_mid_omega ht,mul_nonneg hm0 (sq_nonneg (millsL t-l))]

variable {n : ℕ} {p v : Fin n → ℝ} {α h : ℝ} {x : ℝ}

theorem gap8_flat (hp : Law p) (hv : ∀ i, 0 < p i → v i ≤ 0)
    (ht : ∃ i, 0 < p i ∧ v i = 0) (hx : 0 ≤ x)
    (hm : 64 ≤ gaussianM p v x) (hy : 5/4 ≤ gaussianM p v x-x) :
    gaussianM p v x*(1-deriv (gaussianM p v) x) ≤ 9 := by
  let m := gaussianM p v x
  have hm0 : 0 ≤ m := by unfold m; linarith only [hm]
  obtain ⟨z,hz0,hz⟩ := gap8_mode ht hx
  have hd := gap8_distance_one hp ht hx hz
  have hle := gap8_mode_value hz0 hm hy hd
  have hs := gap8_square hv hz hle hm hd
  have hb := hs.scale (show (0:ℝ) ≤ 8 by norm_num)
  have he := (((gap8_value_quad hp v x).scale m).add ((gap8_value_ell hp v x).scale (-2*m*millsL z))).add
    (gap8_value hp v x (m*((millsL z)^2+1)-9))
  have hval := fun hc => Gap8Bound.value hc hp ht hx he
  have h := hval (hb.mono (by
    intro t
    dsimp only [millsQ,m]
    linear_combination gap8_fade hm hd t))
  unfold m at h hm0
  linear_combination h + mul_nonneg hm0 (sq_nonneg (gaussianM p v x-millsL z))

theorem gap8_barrier (hp : Law p) (hv : ∀ i, 0 < p i → v i ≤ 0)
    (ht : ∃ i, 0 < p i ∧ v i = 0) (hu : 10^18 ≤ gaussianM p v 0)
    {s : ℝ} (hs : 0 ≤ s) (ha : s ≤ 10^15 * gaussianM p v 0) :
    5/4 ≤ gaussianM p v s-s := by
  by_contra! hbad
  have hc := (gaussianM_smooth hp v).1
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc hs (continuous_id.sub hc.continuous).continuousOn
    (show -(5/4) ∈ Icc (0-gaussianM p v 0) (s-gaussianM p v s) from
      ⟨by linarith only [hu],by linarith only [hbad]⟩)
  change y-gaussianM p v y = -(5/4) at he
  have hy0 : 0 < y := by
    rcases hy.1.eq_or_lt with h|h
    · rw [← h] at he
      linarith only [hu,he]
    exact h
  obtain ⟨z,hz,hd⟩ := exists_hasDerivAt_eq_slope (gaussianM p v) (deriv (gaussianM p v))
    hy0 hc.continuous.continuousOn (fun t _ => (hc t).hasDerivAt)
  rw [sub_zero,eq_div_iff hy0.ne'] at hd
  have hz0 := (gaussianM_increasing hp v hz.1).le
  have hz1 : 5/4 ≤ gaussianM p v z-z := by
    have h : gaussianM p v y-y < gaussianM p v z-z := gaussianM_difference hp v hz.2
    linarith only [he,h]
  have hk := gap8_flat hp hv ht hz.1.le (by linarith only [hu,hz0]) hz1
  have hb := (mul_le_mul_of_nonneg_right hz0 (sub_nonneg.mpr
    (gaussianM_deriv_lt_one hp v z).le)).trans hk
  have hm : 0 < gaussianM p v 0 := gaussianM_pos hp v _
  linarith only [mul_le_mul_of_nonneg_right hb hy0.le,mul_le_mul_of_nonneg_right hu hm.le,
    mul_pos (show (0:ℝ) < 1 by norm_num) hm,congrArg (fun w => gaussianM p v 0*w) hd,
    congrArg (fun w => gaussianM p v 0*w) he,hy.2,ha]

theorem PriceSolution.gap8_barrier (hs : PriceSolution α h p v) (hu : 10^18 ≤ gaussianM p v 0)
    {s : ℝ} (ht : 0 ≤ s) (ha : s ≤ 10^15 * gaussianM p v 0) :
    5/4 ≤ gaussianM p v s-s := by
  obtain ⟨_,_,_,hv⟩ := hs.price
  exact Selection.gap8_barrier hs.law (fun i hi => (hv i hi).1) hs.top hu ht ha

end Selection

