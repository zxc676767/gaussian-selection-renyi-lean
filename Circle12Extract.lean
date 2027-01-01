import Circle12Prod
import Circle12Weights

noncomputable section
open Metric Finset
namespace Selection

theorem circle12_coefficient (u : ℂ) {a : ℂ} (ha : a ∈ circle12Grid)
    (hn : u ∉ circle12Grid) :
    Lagrange.nodalWeight (insert u circle12Grid) id a =
    (a-u)⁻¹ * Lagrange.nodalWeight circle12Grid id a := by
  have he : a ≠ u := fun e => hn (e ▸ ha)
  simp only [Lagrange.nodalWeight,erase_insert_of_ne he.symm,
    prod_insert (show u ∉ circle12Grid.erase a from fun h => hn (mem_of_mem_erase h)),id_eq]

def circle12P (u : ℂ) := ∏ a ∈ circle12Grid, (u-a)

theorem circle12_identity {u : ℂ} (hn : u ∉ circle12Grid) (f : ℂ → ℂ) :
    circle12P u * (∑ a ∈ insert u circle12Grid,
      Lagrange.nodalWeight (insert u circle12Grid) id a * f a) =
      f u + ∑ i ∈ circle12Idx,
        circle12P u * ((circle12Pt i-u)⁻¹ *
          Lagrange.nodalWeight circle12Grid id (circle12Pt i)) * f (circle12Pt i) := by
  have hne : circle12P u ≠ 0 :=
    prod_ne_zero_iff.mpr (fun i hi => sub_ne_zero.mpr (fun h => hn (h.symm ▸ hi)))
  have h : Lagrange.nodalWeight (insert u circle12Grid) id u = (circle12P u)⁻¹ := by
    rw [Lagrange.nodalWeight,erase_insert hn,prod_inv_distrib]
    rfl
  rw [sum_insert hn,mul_add,h,←mul_assoc,mul_inv_cancel₀ hne,one_mul,Finset.mul_sum]
  congr 1
  conv_lhs => arg 1; rw [circle12Grid]
  rw [Finset.sum_image circle12_inj.injOn]
  refine sum_congr rfl fun i hi => ?_
  rw [circle12_coefficient u (mem_image_of_mem _ hi) hn]
  ring

theorem circle12_w_bound {u : ℝ} (hu : |u| ≤ 1/2) {i : ℕ} (hi : i ∈ circle12Idx) :
    ‖circle12P u * ((circle12Pt i-(u:ℂ))⁻¹ *
      Lagrange.nodalWeight circle12Grid id (circle12Pt i))‖ ≤ circle12w i := by
  have hp : ‖circle12P u‖ ≤ |u| * 1593350922240000 := circle12_product hu
  rw [norm_mul,norm_mul,norm_inv,circle12_weight]
  by_cases he : i = 11
  · subst i
    rw [circle12_center,zero_sub,norm_neg,Complex.norm_real,Real.norm_eq_abs,
      circle12_den_zero,circle12w,circle12W,if_pos rfl]
    push_cast
    by_cases h : |u| = 0
    · simp [h]
    apply le_trans (mul_le_mul_of_nonneg_right hp (by positivity))
    field_simp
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
    _ ≤ ((1/2:ℝ)*1593350922240000) * (((circle12Rad i:ℝ)-1/2)⁻¹ * (circle12Den i:ℝ)⁻¹) := by
      apply mul_le_mul (hp.trans (by gcongr)) _ (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hp' hr) (by positivity)
    _ ≤ circle12w i := by
      unfold circle12w
      field_simp
      apply (div_le_div_iff₀ (mul_pos (by linarith only [hp'] : 0 < (circle12Rad i:ℝ)*2-1) hd') (by norm_num : (0:ℝ)<1000000)).2
      linarith only [hm]

end Selection
