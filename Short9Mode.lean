import Gap9Floor

noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection

variable {n : ℕ} {p v : Fin n → ℝ} {x z : ℝ}

theorem short9_elasticity : 1.2 ≤ millsL 0.96 := by
  have hh := gaussianPhi_mul_omega 0.96
  rw [strong_pdf_id] at hh
  have hu := mul_le_mul_of_nonneg_right (strong_CDF_ceil (show (0:ℝ) < 0.96 by norm_num)).le
    (gaussianOmega_pos 0.96).le
  have he : 0.58 ≤ exp (-((0.96:ℝ)^2)/2) := by
    rw [show -((0.96:ℝ)^2)/2 = -0.2304 + -0.2304 by norm_num,exp_add,← sq]
    have h := add_one_le_exp (-0.2304)
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ -0.2304+1) h 2]
  unfold millsL
  linarith only [hh,hu,mul_le_mul (strong_omega_zero.1.le) he (by norm_num)
    (show 0 ≤ gaussianOmega 0/2 by linarith only [strong_omega_zero.1])]

theorem short9_mode (hp : Law p) (hv : ∀ i, 0 < p i → v i ≤ 0)
    (ht : ∃ i, 0 < p i ∧ v i = 0) (hx : 0 ≤ x) (hm : 4 ≤ gaussianM p v x)
    (hy : 1.75 ≤ gaussianM p v x-x) (hz0 : 0 ≤ z)
    (hz : gaussianReverseSum p v (z-x) = millsL z) :
    1.2 ≤ millsL (z-x) ∧ gaussianM p v x-millsL z ≤ 0.7 := by
  have hd := gap8_distance_one hp ht hx hz
  have hl : 3 ≤ millsL z := by linarith only [hd,hm]
  have hz2 : 2 ≤ z := by
    unfold millsL at hl
    linarith only [hl,gaussianOmega_strictAnti.antitone hz0,strong_omega_zero.2]
  have hz25 : 5/2 ≤ z := by
    unfold millsL at hl
    linarith only [hl,gaussianOmega_strictAnti.antitone hz2,moment_short_two]
  have hw := (gaussianOmega_strictAnti.antitone hz25).trans_lt moment_short_five_halves
  have hle : 1 ≤ millsL (z-x) := by
    apply gap8_positive_floor.trans (millsL_strict.monotone ?_)
    unfold millsL at hd
    linarith only [hy,hd,hw]
  have hs := gap8_mid_square (d := 0.731) (k := 1.69) (by norm_num) (by norm_num)
    hv hz hle (by linarith only [hl])
  have hh := gap8_distance hp ht hx (by norm_num) hs
  have hd' : gaussianM p v x-millsL z ≤ 0.77 := by
    linarith only [hh,sq_nonneg (gaussianM p v x-millsL z-0.77)]
  have hk : 1.2 ≤ millsL (z-x) := by
    apply short9_elasticity.trans (millsL_strict.monotone ?_)
    unfold millsL at hd'
    linarith only [hy,hd',hw]
  refine ⟨hk,?_⟩
  have hs' := gap8_mid_square (d := 0.8) (k := 2.05) (by norm_num) (by norm_num)
    hv hz hk (by linarith only [hm,hd'])
  have hh' := gap8_distance hp ht hx (by norm_num) hs'
  linarith only [hh',sq_nonneg (gaussianM p v x-millsL z-0.7)]

end Selection
