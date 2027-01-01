import Run18CellWeights
import Run18CellProduct

noncomputable section
open Metric Finset
namespace Selection

theorem cell18_w_bound {u : ℝ} (hu : |u| ≤ 1/2) {i : ℕ} (hi : i ∈ circle12Idx) :
    ‖circle12P u * ((circle12Pt i-(u:ℂ))⁻¹ *
      Lagrange.nodalWeight circle12Grid id (circle12Pt i))‖ ≤ cell18W i := by
  by_cases he : i = 11
  · rw [he,cell18_center]
    have hh := circle12_w_bound hu hi
    rw [he,show circle12w 11 = 1 by norm_num [circle12w,circle12W]] at hh
    exact hh
  have hp : ‖circle12P u‖ ≤ (0.651/2) * 1593350922240000 := cell18_product hu
  rw [norm_mul,norm_mul,norm_inv,circle12_weight]
  have hi' : 1 ≤ circle12Rad i := by unfold circle12Rad circle12Abs; omega
  have hd : 0 < circle12Den i := circle12_positive i hi
  have hh := circle12_ceil i hi
  have hm : 1593350922240000*(1000000:ℝ) ≤
      (circle12W i:ℝ) * ((2:ℝ)*circle12Rad i-1) * circle12Den i := by
    have hc : 1593350922240000*1000000 ≤ (circle12W i:ℝ)*circle12Scale i := by
      exact_mod_cast hh.resolve_left he
    rw [circle12Scale,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ 2*circle12Rad i)] at hc
    push_cast at hc
    rwa [mul_assoc]
  have hr : (circle12Rad i:ℝ)-1/2 ≤ ‖circle12Pt i-(u:ℂ)‖ := by
    have h := norm_sub_norm_le (circle12Pt i) (u:ℂ)
    rw [circle12_norm,Complex.norm_real,Real.norm_eq_abs] at h
    linarith
  have hp' : 0 < (circle12Rad i:ℝ)-1/2 := by
    have : (1:ℝ) ≤ circle12Rad i := by exact_mod_cast hi'
    linarith
  have hd' : 0 < (circle12Den i:ℝ) := by exact_mod_cast hd
  calc
    _ ≤ ((0.651/2:ℝ)*1593350922240000) * (((circle12Rad i:ℝ)-1/2)⁻¹ * (circle12Den i:ℝ)⁻¹) := by
      apply mul_le_mul hp _ (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hp' hr) (by positivity)
    _ = 0.651 * (((1/2:ℝ)*1593350922240000) * (((circle12Rad i:ℝ)-1/2)⁻¹ * (circle12Den i:ℝ)⁻¹)) := by ring
    _ ≤ cell18W i := by
      rw [cell18W,if_neg he,add_zero]
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 0.651)
      unfold circle12w
      field_simp
      apply (div_le_div_iff₀ (mul_pos (by linarith only [hp'] : 0 < (circle12Rad i:ℝ)*2-1) hd') (by norm_num : (0:ℝ)<1000000)).2
      linarith only [hm]

end Selection
