import Gap9Floor

/-! Cubic test at elasticity 6/5. The cost varies with the displacement. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection

def short9B (d : ℝ) := 1.35-0.5*d
def short9C (d : ℝ) := 1.38-0.2*d
def short9P (d a : ℝ) := short9B d + short9C d*a + a^2

theorem short9_pos {d : ℝ} (h0 : 0 ≤ d) (hd : d ≤ 0.7) (a : ℝ) :
    0 ≤ short9P d a ∧ 0 ≤ short9B d + 2*short9C d*a + 3*a^2 := by
  have h : (short9C d)^2 ≤ 3*short9B d := by
    unfold short9B short9C
    linarith only [hd,pow_le_pow_left₀ h0 hd 2]
  have hb : 0 ≤ short9B d := by unfold short9B; linarith only [hd]
  unfold short9P
  constructor
  · linarith only [h,hb,sq_nonneg (2*a+short9C d)]
  linarith only [h,sq_nonneg (3*a+short9C d)]

theorem short9_left {d m a : ℝ} (h0 : 0 ≤ d) (hd : d ≤ 0.7) (hm : 4 ≤ m)
    (ha : a ≤ 0) :
    7 - m*d + m*a ≤ (1+1.2*(m-d))*short9P d a := by
  have ha' : 0 ≤ 1.62+0.4*d+(0.656-0.24*d)*a+1.2*a^2 := by
    linarith only [sq_nonneg (a+0.3),ha,h0,mul_nonpos_of_nonneg_of_nonpos h0 ha]
  have hu : (4.004-2.64*d)*a ≤ (4.004-2.816*d+0.24*d^2)*a := by
    apply mul_le_mul_of_nonpos_right _ ha
    linarith only [h0,mul_le_mul_of_nonneg_left hd h0]
  have he : 0 ≤ 0.83-0.52*d+0.6*d^2+(4.004-2.64*d)*a+4.96*a^2 := by
    linarith only [h0,sq_nonneg d,sq_nonneg (9.92*a+4.004-2.64*d)]
  have hv : 4.96 ≤ 5.8-1.2*d := by linarith only [hd]
  unfold short9P short9B short9C
  linear_combination mul_nonneg (sub_nonneg.mpr hm) ha' + hu + he +
    mul_le_mul_of_nonneg_right hv (sq_nonneg a)

theorem short9_right {d m a : ℝ} (h0 : 0 ≤ d) (hd : d ≤ 0.7) (hm : 4 ≤ m)
    (ha : 0 ≤ a) :
    (1+1.2*a)*(7-m*d+m*a) ≤ (1+1.2*(m-d)+1.2*a)*short9P d a := by
  have ha' : 0 ≤ 1.62+0.4*d+(0.656+0.96*d)*a := by positivity
  have h1 : 0.71 ≤ 0.83-0.52*d+0.6*d^2 := by linarith only [sq_nonneg (d-13/30)]
  have h2 : -2.776+1.384*d ≤ -2.776+1.384*d+0.24*d^2 :=
    le_add_of_nonneg_right (by positivity)
  have h3 : 0 ≤ 0.71+(-2.968+1.384*d)*a+(3.616-1.44*d)*a^2 := by
    have hk : (-2.968+1.384*d)^2 ≤ 2.84*(3.616-1.44*d) := by
      linarith only [mul_le_mul_of_nonneg_left hd h0,h0]
    linarith only [sq_nonneg (1.42+(-2.968+1.384*d)*a),
      mul_le_mul_of_nonneg_right hk (sq_nonneg a)]
  unfold short9P short9B short9C
  linear_combination mul_nonneg (sub_nonneg.mpr hm) ha' + h1 +
    mul_le_mul_of_nonneg_right h2 ha + h3 + (6/5)*mul_nonneg ha (sq_nonneg (a-0.4))

theorem short9_cost (d : ℝ) :
    short9B d+2*short9C d*d-4*d^2 + 1/3 ≤ 1.99 := by
  unfold short9B short9C
  linarith only [sq_nonneg (d-113/440)]

end Selection
