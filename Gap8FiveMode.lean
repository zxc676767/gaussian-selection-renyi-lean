import Gap8Cut

/-! The mode lies in a region with reverse hazard elasticity at least one. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection


theorem gap8_five_correction {m : ℝ} (hm : 5 ≤ m) (t : ℝ) :
    m*(gaussianOmega t * millsQ t) + (3*m*(millsL t-m)+4)*(1-millsV t) ≤ 1/8 := by
  have hm0 : 0 < m := by linarith
  have h0 := millsL_pos t
  have hw := gaussianOmega_pos t
  have h : m*(gaussianOmega t * millsQ t) + (3*m*(millsL t-m)+4)*(1-millsV t)
      ≤ (m*(4*millsL t-3*m)+4)*(millsL t*gaussianOmega t) := by
    have hh := mul_nonneg (mul_pos hm0 hw).le (millsV_pos t).le
    unfold millsQ
    unfold millsV at hh ⊢
    linarith only [hh]
  refine h.trans ?_
  rcases le_total (millsL t) (7/2) with he|he
  · have hu : m*(4*millsL t-3*m)+4 ≤ 0 := by
      linarith only [mul_le_mul_of_nonneg_left he hm0.le,hm,
        mul_le_mul_of_nonneg_left hm hm0.le]
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg hu (mul_pos h0 hw).le) (by norm_num)
  rcases le_total (millsL t) 4 with hc|hc
  · have hu : m*(4*millsL t-3*m)+4 ≤ (millsL t)^2 := by
      have ha := mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hm)
      linarith only [mul_le_mul_of_nonneg_left hc hm0.le,ha,hm,
        pow_le_pow_left₀ (show (0:ℝ) ≤ 7/2 by norm_num) he 2]
    have hcut := gap8_cube_cut (u := 3.444) (a := 0.0029)
      (by norm_num) (by norm_num) (gap8_cut_omega (k := 5) (by norm_num)
        (by norm_num) (by norm_num)) (show 3.444+0.056 ≤ millsL t by linarith)
    linarith only [mul_le_mul_of_nonneg_right hu (mul_pos h0 hw).le,hcut]
  have hu : m*(4*millsL t-3*m)+4 ≤ 2*(millsL t)^2 := by
    linarith only [sq_nonneg (3*m-2*millsL t),
      pow_le_pow_left₀ (show (0:ℝ) ≤ 4 by norm_num) hc 2]
  have hcut := gap8_cube_cut (u := 3.944) (a := 0.0009)
    (by norm_num) (by norm_num) (gap8_cut_omega (k := 7) (by norm_num)
      (by norm_num) (by norm_num)) (show 3.944+0.056 ≤ millsL t by linarith)
  linarith only [mul_le_mul_of_nonneg_right hu (mul_pos h0 hw).le,hcut]

variable {n : ℕ} {p v : Fin n → ℝ} {x z : ℝ}

theorem gap8_five_mode (hp : Law p) (hv : ∀ i, 0 < p i → v i ≤ 0)
    (ht : ∃ i, 0 < p i ∧ v i = 0) (hx : 0 ≤ x) (hm : 5 ≤ gaussianM p v x)
    (hy : 5/4 ≤ gaussianM p v x-x) (hz0 : 0 ≤ z)
    (hz : gaussianReverseSum p v (z-x) = millsL z) :
    1 ≤ millsL (z-x) ∧ gaussianM p v x-millsL z ≤ 0.7 := by
  have hd := gap8_distance_one hp ht hx hz
  have hl : 4 ≤ millsL z := by linarith only [hd,hm]
  have hz2 : 2 ≤ z := by
    unfold millsL at hl
    linarith only [hl,gaussianOmega_strictAnti.antitone hz0,strong_omega_zero.2]
  have hw := (gaussianOmega_strictAnti.antitone hz2).trans_lt moment_short_two
  have hle : 3/4 ≤ millsL (z-x) := by
    apply le_trans _ (millsL_strict.monotone (show 0 ≤ z-x by unfold millsL at hd; linarith only [hy,hd,hw]))
    rw [millsL,zero_add]
    linarith only [strong_omega_zero.1]
  have hs := gap8_mid_square (d := 3/5) (k := 1.9) (by norm_num) (by norm_num)
    hv hz hle (by linarith only [hl])
  have hh := gap8_distance hp ht hx (by norm_num) hs
  have hd' : gaussianM p v x-millsL z ≤ 0.75 := by
    linarith only [hh,sq_nonneg (gaussianM p v x-millsL z-0.75)]
  have hs' := gap8_mid_square (d := 3/5) (k := 2.05) (by norm_num) (by norm_num)
    hv hz hle (by linarith only [hm,hd'])
  have hh' := gap8_distance hp ht hx (by norm_num) hs'
  have hd'' : gaussianM p v x-millsL z ≤ 0.7 := by
    linarith only [hh',sq_nonneg (gaussianM p v x-millsL z-0.7)]
  have hz4 : 4 ≤ z := by
    unfold millsL at hd'
    linarith only [hd',hm,hw]
  have hw' := (gaussianOmega_strictAnti.antitone hz4).trans (gap8_cut_omega (k := 7)
    (a := 0.01) (by norm_num) (by norm_num) (by norm_num))
  refine ⟨gap8_positive_floor.trans (millsL_strict.monotone ?_),hd''⟩
  unfold millsL at hd''
  linarith only [hy,hd'',hw']

end Selection

