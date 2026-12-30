import Gap8Iteration
import Gap8Close

/-! The short-gap differential inequality for all scores from 12 onwards. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection


theorem gap8_mid_cube {a d : ℝ} (hd : 0 ≤ d) :
    (a-d)^3 ≤ a^2/3+3/4*a^4 := by
  rcases le_total a d with h|h
  · have hn := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sq_nonneg (a-d))
    linarith only [hn,sq_nonneg a,sq_nonneg (a^2)]
  have h3 := pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_self a hd) 3
  linarith only [h3,sq_nonneg (3*a^2-2*a)]

theorem gap8_mid_scalar {m l : ℝ} (hm : 12 ≤ m) (hl : l ≤ m) (t : ℝ) :
    let a := millsL t-l
    let s := millsL t-m
    m*s^3 + 4*s^2 + m*(gaussianOmega t * millsQ t) + (3*m*s+4)*(1-millsV t) - 7/4 +
      (8*(m-l)*millsL t+(-(8*(m-l))*m)) ≤
      5/3*(5*m/8*a^2-1) + 3/2*(m/2*a^4-3*a^2) := by
  dsimp only
  have hc := gap8_mid_cube (a := millsL t-l) (sub_nonneg.mpr hl)
  rw [show millsL t-l-(m-l) = millsL t-m by ring] at hc
  linarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ m by linarith only [hm]),sq_nonneg (m-l),
    gap8_mid_correction hm t,mul_le_mul_of_nonneg_right hm (sq_nonneg (millsL t-l))]

variable {n : ℕ} {p v : Fin n → ℝ} {x : ℝ}

theorem gap8_twelve (hp : Law p) (hv : ∀ i, 0 < p i → v i ≤ 0)
    (ht : ∃ i, 0 < p i ∧ v i = 0) (hx : 0 ≤ x)
    (hm : 12 ≤ gaussianM p v x) (hy : 5/4 ≤ gaussianM p v x-x) :
    gaussianM p v x * deriv (deriv (gaussianM p v)) x + 1/4 ≤ 2*(deriv (gaussianM p v) x)^2 := by
  let m := gaussianM p v x
  have hm0 : 0 ≤ m := by unfold m;linarith only [hm]
  obtain ⟨z,hz0,hz⟩ := gap8_mode ht hx
  obtain ⟨hle,hd⟩ := gap8_mid_mode hp hv ht hx rfl hm hy hz0 hz
  have hl := localCut_mode_bound hp v x z hz.symm.le
  have hs := gap8_mid_square (d := 18/25) (k := 5*m/8) zero_lt_one (by norm_num)
    hv hz hle (by unfold m;linarith only [hd,hm])
  have hq := gap8_mid_fourth hv hz hle hm hd
  have hb := ((gap8_q_bound p v x).scale hm0).add
    ((hs.scale (show (0:ℝ) ≤ 5/3 by norm_num)).add (hq.scale (show (0:ℝ) ≤ 3/2 by norm_num)))
  have he := (gap8_objective_value hp v x).add
    (((gap8_value_ell hp v x).scale (8*(m-millsL z))).add (gap8_value hp v x (-(8*(m-millsL z))*m)))
  have hval := fun hb => Gap8Bound.value hb hp ht hx he
  have h := hval (hb.mono (by
    intro t
    dsimp only [m,gap8Objective,gap8Third,millsQ]
    rw [gap8_sharp_algebra,add_assoc]
    exact add_le_add le_rfl (gap8_mid_scalar hm hl t)))
  unfold m at h
  linarith only [h,sq_nonneg (deriv (gaussianM p v) x-1)]

end Selection

