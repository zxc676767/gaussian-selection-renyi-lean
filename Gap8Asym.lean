import Gap8Obstruction

/-! A cubic test with coefficients adjusted to the displacement
between the mean and the coordinate of the mode. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection


def gap8B (d : ℝ) := 1.5-d
def gap8C (d : ℝ) := 1.85-d/2
def gap8P (d a : ℝ) := gap8B d + gap8C d*a + a^2

theorem gap8_asym_pos {d : ℝ} (h0 : 0 ≤ d) (hd : d ≤ 0.7) (a : ℝ) :
    0 ≤ gap8P d a ∧ 0 ≤ gap8B d + 2*gap8C d*a + 3*a^2 := by
  have h : (gap8C d)^2 ≤ 3*gap8B d := by
    unfold gap8B gap8C
    linarith only [hd,pow_le_pow_left₀ h0 hd 2]
  have hb : 0 ≤ gap8B d := by unfold gap8B; linarith only [hd]
  unfold gap8P
  constructor
  · linarith only [h,hb,sq_nonneg (2*a+gap8C d)]
  linarith only [h,sq_nonneg (3*a+gap8C d)]

theorem gap8_asym_left {d m a : ℝ} (h0 : 0 ≤ d) (hd : d ≤ 0.7) (hm : 5 ≤ m)
    (ha : a ≤ 0) :
    7 - m*d + m*a ≤ (m+1-d)*gap8P d a := by
  have ha' : 0 ≤ 1.5+(0.85-d/2)*a+a^2 := by
    linarith only [sq_nonneg (a+0.5),ha,mul_nonpos_of_nonneg_of_nonpos h0 ha]
  have hu : (6.1-4.5*d)*a ≤ (6.1-4.85*d+0.5*d^2)*a := by
    apply mul_le_mul_of_nonpos_right _ ha
    linarith only [mul_le_mul_of_nonneg_left hd h0]
  have he : 0 ≤ 2-2.5*d+d^2+(6.1-4.5*d)*a+5.3*a^2 := by
    linarith only [h0,sq_nonneg d,sq_nonneg (10.6*a+6.1-4.5*d)]
  unfold gap8P gap8B gap8C
  linear_combination mul_nonneg (sub_nonneg.mpr hm) ha' + hu + he +
    mul_le_mul_of_nonneg_right hd (sq_nonneg a)

theorem gap8_asym_right {d m a : ℝ} (h0 : 0 ≤ d) (hd : d ≤ 0.7) (hm : 5 ≤ m)
    (ha : 0 ≤ a) :
    (1+a)*(7-m*d+m*a) ≤ (m+1-d+a)*gap8P d a := by
  have ha' : 0 ≤ 1.5+(0.85+d/2)*a := by positivity
  have h1 : 0 ≤ 2-2.5*d+d^2 := by linarith only [sq_nonneg (d-1.25)]
  have h2 : 0 ≤ 0.6-0.85*d+0.5*d^2 := by linarith only [sq_nonneg (d-0.85)]
  have h3 : 0 ≤ 2.85-1.5*d := by linarith only [hd]
  unfold gap8P gap8B gap8C
  linear_combination mul_nonneg (sub_nonneg.mpr hm) ha' + h1 +
    mul_nonneg h2 ha + mul_nonneg h3 (sq_nonneg a) + pow_nonneg ha 3

theorem gap8_asym_cost (d : ℝ) :
    gap8B d+2*gap8C d*d-4*d^2 + 1/8 ≤ 1.99 := by
  unfold gap8B gap8C
  linarith only [sq_nonneg (d-0.27)]

end Selection

