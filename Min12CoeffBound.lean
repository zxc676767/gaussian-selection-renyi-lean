import Min12Coeff

noncomputable section
open Set Real MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace Selection

variable {A c d : ℝ}

theorem min12_moment_bound (ha : A ≤ 0) (hd : d = -A+c^2/2) (j : ℕ) :
    |min12Moment A c j| ≤ d^j := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 1) (C := d^j) (f := fun v => min12Theta A c v ^ j) (fun v hv => by
      rw [uIoc_of_le zero_le_one] at hv
      have hv' : v ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self hv
      rw [norm_eq_abs,abs_pow]
      apply pow_le_pow_left₀ (abs_nonneg _)
      rw [abs_le,min12Theta]
      constructor
      · linarith only [hd,mul_le_of_le_one_right (sq_nonneg c)
          (show v^2 ≤ 1 from pow_le_one₀ hv'.1 hv'.2)]
      linarith only [ha,hd,sq_nonneg c,mul_nonneg (sq_nonneg c) (sq_nonneg v)])
  simpa only [min12Moment,norm_eq_abs,sub_zero,abs_one,mul_one] using h

theorem min12_coeff_bound (ha : A ≤ 0) (hd : d = -A+c^2/2) (j : ℕ) :
    |min12Even A j| + |min12Odd A c j| ≤
      (1/2 + |c| * scoreNormalConst)*d^j/(j.factorial:ℝ) := by
  have hA : |A| ≤ d := by rw [abs_of_nonpos ha];linarith only [hd,sq_nonneg c]
  have hj : (0:ℝ) < j.factorial := by positivity
  rw [min12Even,min12Odd,abs_div,abs_div,abs_pow,
    abs_of_pos (show 0 < 2*(j.factorial:ℝ) by positivity),abs_of_pos hj,
    abs_mul,abs_mul,abs_of_pos scoreNormalConst_pos]
  have h₁ := div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg A) hA j)
    (show 0 ≤ 2*(j.factorial:ℝ) by positivity)
  have h₂ := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (min12_moment_bound ha hd j)
      (mul_nonneg (abs_nonneg c) scoreNormalConst_pos.le)) hj.le
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end Selection
