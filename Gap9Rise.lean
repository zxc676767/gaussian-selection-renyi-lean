import Gap9Correction

/-! A curvature floor inside the short interval, and an invariant
inequality up to the first score five. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection


theorem gap9_v_lower {t u b : ℝ} (hu : u ≤ t) (hw : gaussianOmega u ≤ b) :
    1-(u+b)*b ≤ millsV t := by
  apply le_trans _ (moment_v_mono hu)
  have hl : millsL u ≤ u+b := add_le_add le_rfl hw
  have hh := mul_le_mul hl hw (gaussianOmega_pos _).le ((millsL_pos u).le.trans hl)
  unfold millsV
  linarith only [hh]

theorem gap9_v_floor {l : ℝ} (hl : 3.3 ≤ l) (t : ℝ) :
    0.95 - millsV t ≤ (millsL t-l)^2/4 := by
  rcases le_total (5/2) t with ht|ht
  · linarith only [gap9_v_lower ht moment_short_five_halves.le,sq_nonneg (millsL t-l)]
  rcases le_total 2 t with hu|hu
  · have h : millsL t ≤ 2.518 :=
      (millsL_strict.monotone ht).trans (by unfold millsL; linarith only [moment_short_five_halves])
    have he := pow_le_pow_left₀ (show (0:ℝ) ≤ 0.78 by norm_num)
      (show 0.78 ≤ l-millsL t by linarith only [h,hl]) 2
    linarith only [he,gap9_v_lower hu moment_short_two.le]
  rcases le_total 1 t with hv|hv
  · have h : millsL t ≤ 2.056 :=
      (millsL_strict.monotone hu).trans (by unfold millsL; linarith only [moment_short_two])
    have he := pow_le_pow_left₀ (show (0:ℝ) ≤ 1.24 by norm_num)
      (show 1.24 ≤ l-millsL t by linarith only [h,hl]) 2
    linarith only [he,gap9_v_lower hv moment_short_one.le]
  have h : millsL t ≤ 1.3 :=
    (millsL_strict.monotone hv).trans (by unfold millsL; linarith only [moment_short_one])
  have he := pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num)
    (show 2 ≤ l-millsL t by linarith only [h,hl]) 2
  linarith only [he,millsV_pos t]

variable {n : ℕ} {p v : Fin n → ℝ} {x z : ℝ}

theorem gap9_mode (hp : Law p) (hv : ∀ i, 0 < p i → v i ≤ 0)
    (ht : ∃ i, 0 < p i ∧ v i = 0) (hx : 0 ≤ x) (hm : 4 ≤ gaussianM p v x)
    (hy : 5/2 ≤ gaussianM p v x-x) (hz0 : 0 ≤ z)
    (hz : gaussianReverseSum p v (z-x) = millsL z) :
    1.7 ≤ millsL (z-x) ∧ gaussianM p v x-millsL z ≤ 0.7 := by
  have hd := gap8_distance_one hp ht hx hz
  have hl : 3 ≤ millsL z := by linarith only [hd,hm]
  have hz2 : 2 ≤ z := by
    unfold millsL at hl
    linarith only [hl,gaussianOmega_strictAnti.antitone hz0,strong_omega_zero.2]
  have hw := (gaussianOmega_strictAnti.antitone hz2).trans_lt moment_short_two
  have hle : 1.4 ≤ millsL (z-x) := by
    unfold millsL at hd ⊢
    linarith only [hy,hd,hw,gaussianOmega_pos (z-x)]
  have hs := gap8_mid_square (d := 0.85) (k := 2.05) (by norm_num) (by norm_num)
    hv hz hle (by linarith only [hl])
  have hh := gap8_distance hp ht hx (by norm_num) hs
  have hd' : gaussianM p v x-millsL z ≤ 0.7 := by
    linarith only [hh,sq_nonneg (gaussianM p v x-millsL z-0.7)]
  refine ⟨?_,hd'⟩
  unfold millsL at hd' ⊢
  linarith only [hy,hd',hw,gaussianOmega_pos (z-x)]

theorem gap9_rise (hp : Law p) (hv : ∀ i, 0 < p i → v i ≤ 0)
    (ht : ∃ i, 0 < p i ∧ v i = 0) (hx : 0 ≤ x)
    (hm : 4 ≤ gaussianM p v x) (hy : 5/2 ≤ gaussianM p v x-x) :
    0.45 ≤ deriv (gaussianM p v) x := by
  obtain ⟨z,hz0,hz⟩ := gap8_mode ht hx
  obtain ⟨hle,hd⟩ := gap9_mode hp hv ht hx hm hy hz0 hz
  have hl : 3.3 ≤ millsL z := by linarith only [hm,hd]
  have hs := gap8_mid_square (d := 0.92) (k := 2.5) (by norm_num) (by norm_num)
    hv hz hle (by linarith only [hl])
  have hb := hs.scale (show (0:ℝ) ≤ 1/2 by norm_num)
  have he := ((gap8_value_quad hp v x).add ((gap8_value_ell hp v x).scale (-2*millsL z))).add
    (gap8_value hp v x ((millsL z)^2+0.45))
  have hval := fun hc => Gap8Bound.value hc hp ht hx he
  have h := hval (hb.mono (by
    intro t
    dsimp only [millsQ]
    linear_combination gap9_v_floor hl t))
  linear_combination h + sq_nonneg (gaussianM p v x-millsL z)

theorem gap9_barrier (hp : Law p) (hv : ∀ i, 0 < p i → v i ≤ 0)
    (ht : ∃ i, 0 < p i ∧ v i = 0) (hu : 4 ≤ gaussianM p v 0)
    {s : ℝ} (hs : 0 ≤ s) (ha : gaussianM p v s ≤ 5) :
    5/2 ≤ gaussianM p v s-s := by
  by_contra! hbad
  have hc := (gaussianM_smooth hp v).1
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc hs (continuous_id.sub hc.continuous).continuousOn
    (show -(5/2) ∈ Icc (0-gaussianM p v 0) (s-gaussianM p v s) from
      ⟨by linarith only [hu],by linarith only [hbad]⟩)
  change y-gaussianM p v y = -(5/2) at he
  have hy0 : 0 < y := by
    rcases hy.1.eq_or_lt with h|h
    · rw [← h] at he
      linarith only [hu,he]
    exact h
  obtain ⟨z,hz,hd⟩ := exists_hasDerivAt_eq_slope (gaussianM p v) (deriv (gaussianM p v))
    hy0 hc.continuous.continuousOn (fun t _ => (hc t).hasDerivAt)
  rw [sub_zero,eq_div_iff hy0.ne'] at hd
  have hz0 := hu.trans (gaussianM_increasing hp v hz.1).le
  have hz1 : 5/2 ≤ gaussianM p v z-z := by
    have h : gaussianM p v y-y < gaussianM p v z-z := gaussianM_difference hp v hz.2
    linarith only [he,h]
  have hk := gap9_rise hp hv ht hz.1.le hz0 hz1
  have hh := ((gaussianM_increasing hp v).monotone hy.2).trans ha
  linarith only [hh,he,hu,hd,mul_le_mul_of_nonneg_right hk hy0.le]

end Selection

