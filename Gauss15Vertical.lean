import Gauss15Jet
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Data.Complex.ExponentialBounds

noncomputable section
open Complex Set MeasureTheory
namespace Selection

theorem gauss15_norm_exp (z : ℂ) : ‖exp z‖ = Real.exp z.re := Complex.abs_exp z

theorem gauss15_density_bound (z : ℂ) :
    ‖gauss15φ z‖ ≤ scoreNormalConst * Real.exp (z.im^2/2) := by
  rw [gauss15φ,norm_mul,norm_real,Real.norm_eq_abs,_root_.abs_of_pos scoreNormalConst_pos,gauss15_norm_exp]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) scoreNormalConst_pos.le
  rw [div_ofNat_re,neg_re,pow_two,mul_re]
  nlinarith [sq_nonneg z.re]

def gauss15Step (z : ℂ) (t : ℝ) := (z.re:ℂ) + (z.im:ℂ)*I*t

theorem gauss15_step (z : ℂ) (t : ℝ) :
    HasDerivAt (fun s => gauss15Φ (gauss15Step z s))
      (gauss15φ (gauss15Step z t)*((z.im:ℂ)*I)) t := by
  have hd : HasDerivAt (fun w : ℂ => (z.re:ℂ)+(z.im:ℂ)*I*w) (z.im*I) (t:ℂ) := by
    simpa only [mul_one] using
      (((hasDerivAt_id' (t:ℂ)).const_mul ((z.im:ℂ)*I)).const_add (z.re:ℂ))
  exact ((gauss15_cdf _).comp _ hd).comp_ofReal

theorem gauss15_vertical (z : ℂ) :
    ‖gauss15Φ z-(gaussianPhi z.re:ℂ)‖ ≤ scoreNormalConst * Real.exp (z.im^2/2)*|z.im| := by
  let F := fun t => gauss15φ (gauss15Step z t)*((z.im:ℂ)*I)
  have hc : Continuous F := by unfold F gauss15Step gauss15φ; fun_prop
  have hi : (∫ t in (0:ℝ)..1, F t) = gauss15Φ z-(gaussianPhi z.re:ℂ) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => gauss15_step z t)
      (hc.intervalIntegrable _ _)]
    simp [gauss15Step,gauss15_cdf_real]
  have hb (t : ℝ) (ht : t ∈ Set.uIoc (0:ℝ) 1) :
      ‖F t‖ ≤ scoreNormalConst * Real.exp (z.im^2/2)*|z.im| := by
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht' : t^2 ≤ 1 := by nlinarith [ht.1,ht.2]
    unfold F
    rw [norm_mul,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ((gauss15_density_bound _).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) scoreNormalConst_pos.le))
      (_root_.abs_nonneg _)
    have hm : (gauss15Step z t).im = z.im*t := by simp [gauss15Step]
    rw [hm,mul_pow]
    linarith only [mul_le_mul_of_nonneg_left ht' (sq_nonneg z.im)]
  rw [←hi]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hb

theorem gauss15_cdf_bound (z : ℂ) :
    ‖gauss15Φ z‖ ≤ (1+scoreNormalConst*|z.im|)*Real.exp (z.im^2/2) := by
  have hm : ‖(gaussianPhi z.re:ℂ)‖ ≤ 1 := by
    rw [norm_real,Real.norm_eq_abs,_root_.abs_of_pos (gaussianPhi_pos _)]
    exact gaussianPhi_le_one _
  have h := norm_sub_le (gauss15Φ z-(gaussianPhi z.re:ℂ)) (-(gaussianPhi z.re:ℂ))
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at h
  have he : 1 ≤ Real.exp (z.im^2/2) := Real.one_le_exp_iff.mpr (by positivity)
  linarith only [h,gauss15_vertical z,he,hm]

end Selection