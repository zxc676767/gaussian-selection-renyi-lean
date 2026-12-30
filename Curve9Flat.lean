import Gap8Five
import Gap8Barrier

noncomputable section
open Real Set
namespace Selection

theorem curve9_fade {m l : ℝ} (hm : 10 ≤ m) (hl : m-l ≤ 0.7) (t : ℝ) :
    m*(1-millsV t) ≤ 1/32 + m/8*(millsL t-l)^2 := by
  have hm0 : 0 ≤ m := by linarith only [hm]
  rcases le_total (millsL t) (m-4) with h|h
  · have hs : 8 ≤ (millsL t-l)^2 := by
      linarith only [sq_nonneg (millsL t-l+3),h,hl]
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

theorem curve9_flat (hp : Law p) (hv : ∀ i, 0 < p i → v i ≤ 0)
    (ht : ∃ i, 0 < p i ∧ v i = 0) (hx : 0 ≤ x)
    (hm : 10 ≤ gaussianM p v x) (hy : 5/4 ≤ gaussianM p v x-x) :
    gaussianM p v x*(1-deriv (gaussianM p v) x) ≤ 2 := by
  let m := gaussianM p v x
  have hm0 : 0 ≤ m := by unfold m; linarith only [hm]
  obtain ⟨z,hz0,hz⟩ := gap8_mode ht hx
  obtain ⟨hle,hd⟩ := gap8_five_mode hp hv ht hx (by linarith only [hm]) hy hz0 hz
  have hs := gap8_mid_square (r:=1) (d:=0.73) (k:=0.6*m) (by norm_num) (by norm_num)
    hv hz hle (by unfold m;linarith only [hm,hd])
  have hb := hs.scale (show (0:ℝ) ≤ 1.875 by norm_num)
  have he := (((gap8_value_quad hp v x).scale m).add ((gap8_value_ell hp v x).scale (-2*m*millsL z))).add
    (gap8_value hp v x (m*((millsL z)^2+1)-2))
  have hval := fun hc => Gap8Bound.value hc hp ht hx he
  have h := hval (hb.mono (by
    intro t
    dsimp only [millsQ,m]
    linarith only [curve9_fade hm hd t]))
  unfold m at h hm0
  linear_combination h + mul_nonneg hm0 (sq_nonneg (gaussianM p v x-millsL z))

end Selection
