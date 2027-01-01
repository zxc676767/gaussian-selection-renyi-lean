import Tri8Unit

/-! Stability of the two exponential factors in an edge weight. -/
noncomputable section
open Real Set
namespace Selection

theorem tri8_phi_factor_bound (z : ℝ) : |gaussianPhi (z/√6)/(2*√π)| ≤ 1 := by
  have hp : (1:ℝ) < √π := (lt_sqrt (by norm_num)).mpr (by linarith [pi_gt_d2])
  rw [abs_of_pos (div_pos (gaussianPhi_pos _) (by positivity)),div_le_iff₀ (by positivity)]
  exact (gaussianPhi_le_one _).trans (by linarith only [hp])

theorem tri8_bound_product {A B a b δ : ℝ} (ha : |A| ≤ 1) (hb : |B| ≤ 1)
    (hx : |A-a| ≤ δ) (hy : |B-b| ≤ δ) : |A*B-a*b| ≤ (2+δ)*δ := by
  have hδ := (abs_nonneg _).trans hx
  have hb' : |b| ≤ 1+δ := by
    have h := abs_sub_le b B 0
    rw [sub_zero,sub_zero,abs_sub_comm b B] at h
    linarith only [hb,hy,h]
  rw [show A*B-a*b = A*(B-b)+(A-a)*b by ring]
  refine (abs_add _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul ha hy (abs_nonneg _) zero_le_one)
    (mul_le_mul hx hb' (abs_nonneg _) hδ)).trans_eq (by ring)

theorem tri8_bound_factor {z y δ : ℝ} (hz : |z| ≤ 2*(16/5))
    (hy : |(∫ t in (0:ℝ)..1, exp ((-(z^2)/12)*t^2))-y| ≤ δ) :
    |gaussianPhi (z/√6)/(2*√π) - (1/(4*√π)+z/(4*π*√3)*y)| ≤ δ := by
  have hp : (1:ℝ) < √3 := (lt_sqrt (by norm_num)).mpr (by norm_num)
  have hc : |z/(4*π*√3)| ≤ 1 := by
    rw [abs_div,abs_of_pos (show 0 < 4*π*√3 by positivity),div_le_iff₀ (by positivity)]
    linarith only [hz,pi_gt_d2,mul_le_mul_of_nonneg_left hp.le pi_pos.le]
  rw [tri8_unit_phi,add_sub_add_left_eq_sub,← mul_sub,abs_mul]
  simp only [show ∀ t : ℝ, -(z^2*t^2)/12 = (-(z^2)/12)*t^2 by intro t; ring]
  exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans hy

theorem tri8_scale_gap {s a z : ℝ} (ha : |a| ≤ s) (hz : |z| ≤ 2*s) :
    |-(a^2)/4| ≤ s^2/3 ∧ |-(z^2)/12| ≤ s^2/3 := by
  have hx := pow_le_pow_left₀ (abs_nonneg a) ha 2
  have hy := pow_le_pow_left₀ (abs_nonneg z) hz 2
  rw [sq_abs] at hx hy
  rw [abs_div,abs_div,abs_neg,abs_neg,abs_of_nonneg (sq_nonneg a),abs_of_nonneg (sq_nonneg z),
    abs_of_pos (show (0:ℝ)<4 by norm_num),abs_of_pos (show (0:ℝ)<12 by norm_num)]
  constructor <;> linarith only [hx,hy,sq_nonneg s]

end Selection
