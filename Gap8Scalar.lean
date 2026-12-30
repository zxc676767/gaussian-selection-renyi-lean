import Gap8Correction

/-! Tangent at curvature one. -/
noncomputable section
open Real
namespace Selection

theorem gap8_cube {m a d : ℝ} (hm : 16384 ≤ m) :
    m*(a-d)^3 + 4*(a-d)^2 ≤ m/16*(a^2+d^2)+128*m*(a^4+d^4) := by
  have h0 : 0 ≤ m := by linarith
  have h2 : (a-d)^2 ≤ 2*(a^2+d^2) := by linarith only [sq_nonneg (a+d)]
  have h4 : (a-d)^4 ≤ 8*(a^4+d^4) := by
    linarith only [pow_le_pow_left₀ (sq_nonneg _) h2 2,sq_nonneg (a^2-d^2)]
  have hy : (a-d)^3 ≤ (a-d)^2/64 + 16*(a-d)^4 := by
    linarith only [sq_nonneg ((a-d)/8 - 4*(a-d)^2)]
  have hc : 8 ≤ m/32 := by linarith only [hm]
  linarith only [mul_le_mul_of_nonneg_left hy h0,mul_le_mul_of_nonneg_left h4 h0,
    mul_le_mul_of_nonneg_left h2 h0,h2,mul_le_mul_of_nonneg_right hc (add_nonneg
      (sq_nonneg a) (sq_nonneg d))]

theorem gap8_scalar {m l : ℝ} (hm : 16384 ≤ m) (hd : m*(m-l)^2 ≤ 4) (t : ℝ) :
    let a := millsL t-l
    let s := millsL t-m
    m*s^3 + 4*s^2 + m*(gaussianOmega t * millsQ t) + (3*m*s+4)*(1-millsV t) - 3/2 ≤
      5/8*(m/4*a^2-1) + 512*(m/4*a^4-3*a^2) := by
  dsimp only
  have hc := gap8_cube (a := millsL t-l) (d := m-l) hm
  rw [show millsL t-l-(m-l) = millsL t-m by ring] at hc
  have hh : (m-l)^2 ≤ 1/4096 := by
    linarith only [hd,mul_le_mul_of_nonneg_right hm (sq_nonneg (m-l))]
  have hq := mul_le_mul_of_nonneg_right hd (sq_nonneg (m-l))
  linarith only [hc,hd,hq,hh,gap8_correction hm t,mul_le_mul_of_nonneg_right hm (sq_nonneg (millsL t-l))]

theorem gap8_algebra {m a h w v : ℝ} :
    m*(h*(a^2-v)) + (-3*m^2+4)*(a^2-v) +
      (3*m^3-8*m+3*m)*a + (-m^4+4*m^2-3*m^2+5/2)
      = m*((2*a*v-w*(a^2-v))-(a^2-v)*(a-h)) +
        (m*(a-m)^3+4*(a-m)^2+m*(w*(a^2-v))+(3*m*(a-m)+4)*(1-v)-3/2) := by
  ring

end Selection
