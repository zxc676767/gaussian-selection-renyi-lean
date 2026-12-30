import Gap8Iteration

/-! At scores between five and twelve the first derivative already
rules out contact at every order up to 1 + 1/250. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection


theorem gap8_variance_floor {l : ℝ} (hl : 4 ≤ l) (t : ℝ) :
    4/5 - millsV t ≤ (millsL t-l)^2/4 := by
  rcases le_total t 2 with ht|ht
  · have hu := millsL_strict.monotone ht
    have he : millsL t ≤ 21/10 := by
      change millsL t ≤ 2+gaussianOmega 2 at hu
      linarith only [hu,moment_short_two]
    have hsq := pow_le_pow_left₀ (show (0:ℝ) ≤ 19/10 by norm_num)
      (show 19/10 ≤ l-millsL t by linarith only [he,hl]) 2
    linarith only [hsq,millsV_pos t]
  have hmo : StrictMono millsV := by
    apply strictMono_of_deriv_pos
    intro x
    rw [(millsV_deriv x).deriv]
    exact mul_pos (gaussianOmega_pos _) (millsQ_pos _)
  have hh : 4/5 ≤ millsV 2 := by
    have hw := moment_short_two
    have h := mul_le_mul (show millsL 2 ≤ 21/10 by unfold millsL;linarith only [hw])
      hw.le (gaussianOmega_pos 2).le (by norm_num)
    unfold millsV
    linarith only [h]
  linarith only [hh,hmo.monotone ht,sq_nonneg (millsL t-l)]

theorem gap8_segment {m : ℝ} (hm : 5 ≤ m) (hu : m ≤ 12) :
    5/4 < (3*m/5-11/10)*(4/5-m^2/250) := by
  apply sub_pos.mp
  rw [show (3*m/5-11/10)*(4/5-m^2/250)-5/4 =
    ((12-m)*(m-5))*(0.0024*m+0.0364)+0.0052*m+0.054 by ring]
  have h0 : 0 ≤ m := by linarith
  have h1 := sub_nonneg.mpr hm
  have h2 := sub_nonneg.mpr hu
  positivity

variable {n : ℕ} {p v : Fin n → ℝ} {x : ℝ}

theorem gap8_middle (hp : Law p) (hv : ∀ i, 0 < p i → v i ≤ 0)
    (ht : ∃ i, 0 < p i ∧ v i = 0) (hx : 0 ≤ x) (hm : 5 ≤ gaussianM p v x)
    (hu : gaussianM p v x ≤ 12) (hy : 5/4 ≤ gaussianM p v x-x) :
    (gaussianM p v x)^2/250 < deriv (gaussianM p v) x := by
  let m := gaussianM p v x
  let k := 3*m/5-11/10
  have hk : 0 < k := by unfold k m; linarith only [hm]
  obtain ⟨z,hz0,hz⟩ := gap8_mode ht hx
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
  have hs := gap8_mid_square (d := 3/5) (k := k) (by norm_num) (by norm_num)
    hv hz hle (by unfold k m;linarith only [hd])
  have hb := hs.scale (show (0:ℝ) ≤ 5/4 by norm_num)
  have he := (((gap8_value_quad hp v x).scale k).add ((gap8_value_ell hp v x).scale (-2*k*millsL z))).add
    (gap8_value hp v x (k*((millsL z)^2+4/5)-5/4))
  have hval := fun hb => Gap8Bound.value hb hp ht hx he
  have h := hval (hb.mono (by
    intro t
    dsimp only [millsQ]
    linarith only [mul_le_mul_of_nonneg_left (gap8_variance_floor hl t) hk.le]))
  apply lt_of_mul_lt_mul_left _ hk.le
  have hseg : 5/4 < k*(4/5-m^2/250) := gap8_segment hm hu
  unfold m at hseg
  linear_combination h + hseg + mul_nonneg hk.le (sq_nonneg (gaussianM p v x-millsL z))

end Selection

