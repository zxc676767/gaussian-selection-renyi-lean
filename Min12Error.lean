import Min12Approx
import Tri8Envelope

noncomputable section
open Set Real MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace Selection

variable {A c u : ℝ} {N : ℕ}

theorem min12_score_const : scoreNormalConst ≤ 1 := by
  rw [scoreNormalConst,div_le_iff₀ (by positivity),one_mul]
  exact (le_sqrt (by norm_num) (by positivity)).mpr (by linarith [pi_gt_d2])

theorem min12_odd_error (ha : A ≤ 0) (hd : -16 ≤ A-c^2/2)
    (hN : 32 ≤ (N:ℝ)+1) (hu : u ∈ Icc (0:ℝ) 1) :
    |(∫ v in (0:ℝ)..1, exp (min12Theta A c v*u^2))-
      (∫ v in (0:ℝ)..1, tri8Trunc N (min12Theta A c v*u^2))| ≤ tri8Err N 16 := by
  apply tri8_integral_error (by unfold min12Theta;fun_prop)
    (by unfold min12Theta tri8Trunc;fun_prop)
  exact fun v hv => tri8_exp_trunc (N := N) (by linarith only [hN])
    (tri8_exp_scale (min12_theta_bounds ha hd hv) hu)

theorem min12_approx_error (ha : A ≤ 0) (hd : -16 ≤ A-c^2/2) (hc : |c| ≤ 6)
    (hN : 32 ≤ (N:ℝ)+1) (hu : u ∈ Icc (0:ℝ) 1) :
    |min12Kernel A c u - min12Approx N A c u| ≤ 24*16^N/(N.factorial:ℝ) := by
  have hA : |A| ≤ 16 := abs_le.mpr ⟨by linarith only [hd,sq_nonneg c],by linarith only [ha]⟩
  have h₁ := tri8_exp_trunc (N := N) (by linarith only [hN]) (tri8_exp_scale hA hu)
  have h₂ := min12_odd_error ha hd hN hu
  have h₃ : |c*scoreNormalConst*u| ≤ 6 := by
    rw [abs_mul,abs_mul,abs_of_pos scoreNormalConst_pos,abs_of_nonneg hu.1]
    exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) scoreNormalConst_pos.le)
      hu.2).trans ((mul_le_of_le_one_right (abs_nonneg _) min12_score_const).trans hc)
  rw [min12_kernel_eq,min12_approx_formula]
  refine (tri8_linear_error (1/2) (c*scoreNormalConst*u) h₁ h₂).trans ?_
  have h₄ : |(1:ℝ)/2|+|c*scoreNormalConst*u| ≤ 12 := by
    rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    linarith only [h₃]
  exact (mul_le_mul_of_nonneg_right h₄ (show 0 ≤ tri8Err N 16 by
    unfold tri8Err;positivity)).trans_eq (by unfold tri8Err;ring)

theorem min12_kernel_cont (A c : ℝ) : Continuous (min12Kernel A c) :=
  continuous_iff_continuousAt.mpr fun u => (min12_kernel_deriv A c u).continuousAt

theorem min12_integral_error (ha : A ≤ 0) (hd : -16 ≤ A-c^2/2) (hc : |c| ≤ 6)
    (hN : 32 ≤ (N:ℝ)+1) :
    |(∫ u in (0:ℝ)..1, min12Kernel A c u) - min12Integral N A c| ≤
      24*16^N/(N.factorial:ℝ) := by
  rw [←min12_approx_integral]
  exact tri8_integral_error (min12_kernel_cont A c) (min12_approx_cont N A c)
    (fun _ hu => min12_approx_error ha hd hc hN hu)

set_option maxRecDepth 4096 in
theorem min12_error_160 :
    (24:ℝ)*16^160/(Nat.factorial 160:ℝ) < 1/10^90 := by
  have h : 24*16^160*10^90 < Nat.factorial 160 := by decide +kernel
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast h

theorem min12_integral_160 (ha : A ≤ 0) (hd : -16 ≤ A-c^2/2) (hc : |c| ≤ 6) :
    |(∫ u in (0:ℝ)..1, min12Kernel A c u) - min12Integral 160 A c| < 1/10^90 :=
  lt_of_le_of_lt (min12_integral_error (N := 160) ha hd hc (by norm_num)) min12_error_160

end Selection
