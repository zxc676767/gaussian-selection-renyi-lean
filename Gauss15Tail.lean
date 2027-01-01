import Gauss15Vertical
import TriadMomentsBase

noncomputable section
open Set MeasureTheory ProbabilityTheory Complex Filter
open scoped Topology
namespace Selection

theorem gauss15_density_mod (z : ℂ) :
    ‖gauss15φ z‖ = gaussianPDFReal 0 1 z.re * Real.exp (z.im^2/2) := by
  rw [gauss15φ,norm_mul,norm_real,Real.norm_eq_abs,_root_.abs_of_pos scoreNormalConst_pos,
    gauss15_norm_exp,div_ofNat_re,neg_re,pow_two,mul_re,scoreNormal_identity,mul_assoc,←Real.exp_add]
  congr 2
  ring

theorem gauss15_far (z : ℂ) :
    ‖gauss15Φ z‖ ≤ gaussianPhi z.re+gaussianPDFReal 0 1 z.re*Real.exp (z.im^2/2)*|z.im| := by
  let F := fun t => gauss15φ (gauss15Step z t)*((z.im:ℂ)*I)
  have hc : Continuous F := by unfold F gauss15Step gauss15φ; fun_prop
  have hi : (∫ t in (0:ℝ)..1, F t) = gauss15Φ z-(gaussianPhi z.re:ℂ) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => gauss15_step z t)
      (hc.intervalIntegrable _ _)]
    simp [gauss15Step,gauss15_cdf_real]
  have hb (t : ℝ) (ht : t ∈ Set.uIoc (0:ℝ) 1) :
      ‖F t‖ ≤ gaussianPDFReal 0 1 z.re*Real.exp (z.im^2/2)*|z.im| := by
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht' : t^2 ≤ 1 := by nlinarith [ht.1,ht.2]
    have hm : (gauss15Step z t).im = z.im*t := by simp [gauss15Step]
    have hr : (gauss15Step z t).re = z.re := by simp [gauss15Step]
    unfold F
    rw [norm_mul,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,gauss15_density_mod,
      hm,hr,mul_pow]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ?_) (gaussianPDFReal_nonneg _ _ _)) (_root_.abs_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left ht' (sq_nonneg z.im)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [hi,sub_zero,_root_.abs_one,mul_one] at h
  have g := norm_sub_norm_le (gauss15Φ z) (gaussianPhi z.re:ℂ)
  rw [norm_real,Real.norm_eq_abs,_root_.abs_of_pos (gaussianPhi_pos _)] at g
  linarith only [h,g]

theorem gauss15_decay (y : ℝ) :
    Tendsto (fun x : ℝ => ‖gauss15Φ ((x:ℂ)+y*I)‖) atBot (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => Real.exp (2*x+2)) atBot (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ => 2*x) atBot atBot :=
      Tendsto.const_mul_atBot (by norm_num : (0:ℝ)<2) tendsto_id
    have hl := (Real.tendsto_exp_atBot.comp ht).mul_const (Real.exp 2)
    simpa only [Function.comp_def,zero_mul,Real.exp_add] using hl
  have hd : Tendsto (fun x => gaussianPDFReal 0 1 x) atBot (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using h.const_mul scoreNormalConst)
      (gaussianPDFReal_nonneg 0 1) scoreNormal_exp_le
  have he := triad_Phi_bot.add ((hd.mul_const (Real.exp (y^2/2))).mul_const |y|)
  rw [zero_mul,zero_mul,add_zero] at he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun _ => norm_nonneg _) (fun x => by simpa using gauss15_far ((x:ℂ)+y*I))

end Selection