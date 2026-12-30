import Power10Barrier

/-! A uniform polynomial comparison for scores at most three.
The coefficient in front of the second-moment improvement is either
8/5 or zero. No partition of the integration variable is needed. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection


def power10Budget (m d : ℝ) :=
  m*(1.22*0.91*d-3*0.91*d^2+2*d^3)+2.4*(0.91*d-d^2)

theorem power10_budget_bound {m d : ℝ} (hm : 0 ≤ m) (hd : 0 ≤ d) (hu : d ≤ 0.53) :
    power10Budget m d ≤ 0.142*m+0.49686-2.4*(d-0.455)^2 := by
  have h : 1.22*0.91*d-3*0.91*d^2+2*d^3 ≤ 0.142 := by
    linarith only [hd,mul_nonneg (show 0 ≤ 0.751-d by linarith only [hu])
      (sq_nonneg (d-0.307))]
  unfold power10Budget
  linarith only [mul_le_mul_of_nonneg_left h hm]

set_option maxHeartbeats 1000000
theorem power10_poly_small {m d z : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 2.1)
    (hd : 0 ≤ d) (hu : d ≤ 0.53) (ha : 1.28 ≤ m-d) (hz : 0 ≤ z) :
    m*(4.635+4.12*z-3*m)+2.4-1.36*(z-m+1.28+d)+0.72*z^2 ≤
      (1.675-power10Budget m d)*power10P z := by
  have hb := power10_budget_bound hm hd hu
  have h1 : 0.87994 ≤ 1.675-power10Budget m d := by
    linarith only [hb,hm',sq_nonneg (d-0.455)]
  have h2 : 1.17814-0.142*m ≤ 1.675-power10Budget m d := by
    linarith only [hb,sq_nonneg (d-0.455)]
  have he : (1.17814-0.142*m)*(2.67+3.35*z)+0.87994*(3*z^2+1.8*z^3)+6.408*(d-0.455)^2 ≤
      (1.675-power10Budget m d)*power10P z := by
    unfold power10P
    linarith only [hb,mul_le_mul_of_nonneg_right h2 hz,mul_le_mul_of_nonneg_right h1
      (show 0 ≤ 3*z^2+1.8*z^3 by positivity)]
  linarith only [he,ha,sq_nonneg (6*m-(7.61414+4.5957*z)),
    sq_nonneg (12.816*(d-0.455)+2.6),hz,sq_nonneg z,pow_nonneg hz 3,
    mul_nonneg hz (sq_nonneg (z-0.305)),sq_nonneg (z-0.305)]

theorem power10_poly_middle {m d z : ℝ} (hm : 2.1 ≤ m) (hm' : m ≤ 3)
    (hd : 0 ≤ d) (hu : d ≤ 0.53) (hz : 0 ≤ z) :
    m*(4.635+4.12*z-3*m)+2.4 ≤ (1.675-power10Budget m d)*power10P z := by
  have hb := power10_budget_bound (show 0 ≤ m by linarith only [hm]) hd hu
  have h1 : 0.75 ≤ 1.675-power10Budget m d := by
    linarith only [hb,hm',sq_nonneg (d-0.455)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (power10_barrier_pos hz).1.le)
  unfold power10P
  linarith only [hm,sq_nonneg (6*m-(9.635+4.12*z)),hz,sq_nonneg z,pow_nonneg hz 3,
    mul_nonneg hz (sq_nonneg (z-0.83)),sq_nonneg (z-0.83)]

theorem power10_poly {m d : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 3)
    (hd : 0 ≤ d) (hu : d ≤ 0.53) (ha : 1.28 ≤ m-d) :
    ∃ η : ℝ, 0 ≤ η ∧ η ≤ m*1.22+(2.4-3*m*d) ∧
      ∀ z : ℝ, 0 ≤ z → m*(4.635+4.12*z-3*m)+2.4 -
        η*(0.85*(z-m+1.28+d)-0.45*z^2) ≤ (1.675-power10Budget m d)*power10P z := by
  rcases le_total m 2.1 with h|h
  · refine ⟨1.6,by norm_num,?_,?_⟩
    · linarith only [h,mul_le_mul_of_nonneg_left hu hm]
    intro z hz
    linarith only [power10_poly_small hm h hd hu ha hz]
  refine ⟨0,le_rfl,?_,?_⟩
  · linarith only [hm',mul_le_mul_of_nonneg_left hu hm]
  intro z hz
  linarith only [power10_poly_middle h hm' hd hu hz]

end Selection
