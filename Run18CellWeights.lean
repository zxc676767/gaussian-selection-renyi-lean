import Run18CellCover

/-! Diminish the noncentral weights only. -/
noncomputable section
open Finset
namespace Selection

def cell18W (i : ℕ) : ℝ := 0.651*circle12w i + if i = 11 then 0.349 else 0

theorem cell18_nonneg (i : ℕ) : 0 ≤ cell18W i := by
  have hp := circle12_w_nonneg i
  unfold cell18W
  split <;> positivity

theorem cell18_center : cell18W 11 = 1 := by
  norm_num [cell18W,circle12w,circle12W]

theorem cell18_sum_w : (∑ i ∈ circle12Idx, cell18W i) ≤ 2.687 := by
  unfold cell18W
  rw [sum_add_distrib,← mul_sum]
  simp only [sum_ite_eq',circle12_zero,if_true]
  linarith only [circle12_w_sum]

theorem cell18_inc :
    (∑ i ∈ circle12Idx, cell18W i * (circle12r i-1)) ≤ 0.1055 := by
  have he (i : ℕ) : cell18W i * (circle12r i-1) = 0.651 * (circle12w i * (circle12r i-1)) := by
    by_cases h : i = 11
    · subst i
      norm_num [circle12r,circle12Rad,circle12Abs]
    rw [cell18W,if_neg h,add_zero,mul_assoc]
  simp_rw [he]
  rw [←mul_sum]
  linarith only [circle12_w_inc]

theorem cell18_weighted {X : ℝ} (hx : 0 ≤ X) :
    ∑ i ∈ circle12Idx, cell18W i * ((circle12r i-1)*X) ≤ 0.1055*X := by
  simp_rw [←mul_assoc]
  rw [←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right cell18_inc hx

end Selection
