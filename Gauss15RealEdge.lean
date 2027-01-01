import Gauss15Pack
import Min12Level

noncomputable section
open Set Real MeasureTheory
namespace Selection

theorem gauss15_real_edge (a b : ℝ) (ha : |a| < 8) {u : ℝ}
    (hu : u ∈ Icc (0:ℝ) 0.15) :
    tri8Weight a b/2 ≤ tri8Weight (a-u) b := by
  have h1 : exp (-(a^2)/4)/2 ≤ exp (-((a-u)^2)/4) := by
    rw [←exp_log (by norm_num : (0:ℝ) < 2),←exp_sub,exp_le_exp]
    have ht := (abs_lt.mp ha).1
    nlinarith [hu.1,hu.2,log_two_gt_d9,mul_le_mul_of_nonneg_right ht.le hu.1]
  have h2 : gaussianPhi ((2*b-a)/√6) ≤ gaussianPhi ((2*b-(a-u))/√6) := by
    exact gaussianPhi_mono (div_le_div_of_nonneg_right (by linarith only [hu.1]) (by positivity))
  unfold tri8Weight
  rw [mul_div_right_comm]
  exact mul_le_mul h1 (div_le_div_of_nonneg_right h2 (by positivity))
    (div_nonneg (gaussianPhi_pos _).le (by positivity)) (exp_pos _).le

theorem gauss15_real_cmp (a b : ℝ) (ha : |a| < 8) :
    0.075*tri8Weight a b ≤ tri8Prob a b := by
  have hd (s : ℝ) : HasDerivAt (fun r : ℝ => tri8Prob r b) (tri8Weight s b) s := by
    have h1 (w : ℂ) : HasDerivAt (fun z : ℂ => z) 1 w := hasDerivAt_id' w
    have h2 (w : ℂ) : HasDerivAt (fun _ : ℂ => (b:ℂ)) 0 w := hasDerivAt_const _ _
    have h := (gauss15_p_deriv h1 h2 (s:ℂ)).real_of_complex
    simpa only [one_mul,zero_mul,add_zero,gauss15_p_real,gauss15_edge_real,Complex.ofReal_re] using h
  have hc : Continuous (fun r => tri8Weight r b) := by
    have hf : Continuous gaussianPhi := continuous_iff_continuousAt.mpr
      fun y => (gaussianPhi_deriv y).continuousAt
    unfold tri8Weight
    fun_prop
  have hh : a-0.15 ≤ a := by linarith
  have ht := intervalIntegral.integral_mono_on (μ := volume)
    (f := fun _ => tri8Weight a b/2) hh intervalIntegrable_const
    (hc.intervalIntegrable (a-0.15) a)
    (fun z hz => show tri8Weight a b/2 ≤ tri8Weight z b from by
      have h := gauss15_real_edge a b ha (u := a-z) ⟨by linarith only [hz.2],by linarith only [hz.1]⟩
      rwa [sub_sub_cancel] at h)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hc.intervalIntegrable _ _),intervalIntegral.integral_const,smul_eq_mul] at ht
  have hp : 0 < tri8Prob (a-0.15) b := by rw [←tri8_mass_eval]; exact tri8_mass_pos _ _
  linarith only [hp,ht]

end Selection