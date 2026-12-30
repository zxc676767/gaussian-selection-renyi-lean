import Gap8Cent

/-! A cubic test with coefficients adjusted to the displacement
between the mean and the coordinate of the mode. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection


def gap9B (d : ℝ) := 1.35-0.6*d
def gap9C (d : ℝ) := 1.5-d/2
def gap9P (d a : ℝ) := gap9B d + gap9C d*a + a^2

theorem gap9_asym_pos {d : ℝ} (h0 : 0 ≤ d) (hd : d ≤ 0.7) (a : ℝ) :
    0 ≤ gap9P d a ∧ 0 ≤ gap9B d + 2*gap9C d*a + 3*a^2 := by
  have h : (gap9C d)^2 ≤ 3*gap9B d := by
    unfold gap9B gap9C
    linarith only [hd,pow_le_pow_left₀ h0 hd 2]
  have hb : 0 ≤ gap9B d := by unfold gap9B; linarith only [hd]
  unfold gap9P
  constructor
  · linarith only [h,hb,sq_nonneg (2*a+gap9C d)]
  linarith only [h,sq_nonneg (3*a+gap9C d)]


theorem gap9_asym_left {d m a : ℝ} (h0 : 0 ≤ d) (hd : d ≤ 0.7) (hm : 4 ≤ m)
    (ha : a ≤ 0) :
    7 - m*d + m*a ≤ (1+1.5*(m-d))*gap9P d a := by
  have ha' : 0 ≤ 2.025+0.1*d+(1.25-0.75*d)*a+1.5*a^2 := by
    linarith only [sq_nonneg (a+0.5),ha,h0,mul_nonpos_of_nonneg_of_nonpos h0 ha]
  have hu : (6.5-5.2*d)*a ≤ (6.5-5.75*d+0.75*d^2)*a := by
    apply mul_le_mul_of_nonpos_right _ ha
    linarith only [h0,mul_le_mul_of_nonneg_left hd h0]
  have he : 0 ≤ 2.45-2.225*d+0.9*d^2+(6.5-5.2*d)*a+5.9*a^2 := by
    linarith only [h0,pow_le_pow_left₀ h0 hd 2,sq_nonneg (11.8*a+6.5-5.2*d)]
  have hv : 5.9 ≤ 7-1.5*d := by linarith only [hd]
  unfold gap9P gap9B gap9C
  linear_combination mul_nonneg (sub_nonneg.mpr hm) ha' + hu + he +
    mul_le_mul_of_nonneg_right hv (sq_nonneg a)

theorem gap9_asym_right {d m a : ℝ} (h0 : 0 ≤ d) (hd : d ≤ 0.7) (hm : 4 ≤ m)
    (ha : 0 ≤ a) :
    (1+1.5*a)*(7-m*d+m*a) ≤ (1+1.5*(m-d)+1.5*a)*gap9P d a := by
  have ha' : 0 ≤ 2.025+0.1*d+(1.25+0.75*d)*a := by positivity
  have h1 : 1.25 ≤ 2.45-2.225*d+0.9*d^2 := by linarith only [hd,sq_nonneg (d-0.7)]
  have h2 : -2.2 ≤ -1.975-0.65*d+0.75*d^2 := by linarith only [sq_nonneg (d-13/30)]
  have h3 : 1.5 ≤ 3.25-2.25*d := by linarith only [hd]
  have h4 : 0 ≤ 1.25-2.2*a+1.5*a^2 := by linarith only [sq_nonneg (1-a),sq_nonneg a]
  unfold gap9P gap9B gap9C
  linear_combination mul_nonneg (sub_nonneg.mpr hm) ha' + h1 +
    mul_le_mul_of_nonneg_right h2 ha + mul_le_mul_of_nonneg_right h3 (sq_nonneg a) +
    h4 + (3/2) * pow_nonneg ha 3

theorem gap9_asym_cost (d : ℝ) :
    gap9B d+2*gap9C d*d-4*d^2 + 1/3 ≤ 1.99 := by
  unfold gap9B gap9C
  linarith only [sq_nonneg (d-0.24)]

end Selection
