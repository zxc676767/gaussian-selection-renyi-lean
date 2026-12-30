import LongWindow
import MillsShift

/-! Right-tail limits for translation by a fixed multiple of the reciprocal
Gaussian score.  Factoring the Gaussian density ratio keeps the proof valid
for either sign of the translation. -/

noncomputable section
open Real Filter ProbabilityTheory
open scoped Topology
namespace Selection

theorem tilt_mills_top : Tendsto millsL atTop atTop := by
  apply tendsto_atTop.2
  intro a
  filter_upwards [eventually_ge_atTop a] with v hv
  exact hv.trans (le_add_of_nonneg_right (gaussianOmega_pos v).le)

theorem tilt_shift_zero (s : ℝ) :
    Tendsto (fun v => s / millsL v) atTop (𝓝 0) := by
  simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
    (tendsto_inv_atTop_zero.comp tilt_mills_top).const_mul s

theorem tilt_shift_top (s : ℝ) :
    Tendsto (fun v => v + s / millsL v) atTop atTop := by
  apply tendsto_atTop.2
  intro a
  filter_upwards [eventually_ge_atTop (a+1),
    (tilt_shift_zero s).eventually (lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num))] with v hv hs
  change -1 < s / millsL v at hs
  linarith

theorem tilt_v_limit : Tendsto (fun v => v / millsL v) atTop (𝓝 1) := by
  have h : Tendsto (fun v => gaussianOmega v / millsL v) atTop (𝓝 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
      gaussianOmega_tendsto.mul (tendsto_inv_atTop_zero.comp tilt_mills_top)
  have ht := h.const_sub 1
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards with v
  field_simp [(millsL_pos v).ne']
  unfold millsL
  ring

theorem tilt_length_limit (s : ℝ) :
    Tendsto (fun v => millsL (v+s/millsL v) / millsL v) atTop (𝓝 1) := by
  have h : Tendsto (fun v =>
      (s / millsL v + gaussianOmega (v+s/millsL v)) / millsL v) atTop (𝓝 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
      ((tilt_shift_zero s).add (gaussianOmega_tendsto.comp (tilt_shift_top s))).mul
        (tendsto_inv_atTop_zero.comp tilt_mills_top)
  have ht := tilt_v_limit.add h
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards with v
  rw [← add_div, ← add_assoc]
  rfl

theorem tilt_ratio_eq (v d : ℝ) :
    gaussianOmega (v+d) / gaussianOmega v =
      exp (-(v*d) - d^2/2) * (gaussianPhi v / gaussianPhi (v+d)) := by
  have he : gaussianPDFReal 0 1 (v+d) =
      exp (-(v*d) - d^2/2) * gaussianPDFReal 0 1 v := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_left_comm (exp (-(v*d) - d^2/2)), ← exp_add]
    congr 2
    ring
  unfold gaussianOmega
  rw [he]
  field_simp [(gaussianPhi_pos v).ne', (gaussianPhi_pos (v+d)).ne',
    (gaussianPDFReal_pos 0 1 v one_ne_zero).ne']
  ring

theorem tilt_ratio_limit (s : ℝ) :
    Tendsto (fun v => gaussianOmega (v+s/millsL v) / gaussianOmega v)
      atTop (𝓝 (exp (-s))) := by
  have h1 : Tendsto (fun v => v * (s / millsL v)) atTop (𝓝 s) := by
    have ht := tilt_v_limit.mul_const s
    rw [one_mul] at ht
    apply ht.congr'
    filter_upwards with v
    ring
  have h2 := Real.continuous_exp.continuousAt.tendsto.comp
    (h1.neg.sub (((tilt_shift_zero s).pow 2).div_const 2))
  have h3 := triad_Phi_top.div (triad_Phi_top.comp (tilt_shift_top s)) one_ne_zero
  have ht := h2.mul h3
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0), zero_div, sub_zero, div_one, mul_one] at ht
  apply ht.congr'
  filter_upwards with v
  exact (tilt_ratio_eq v _).symm

end Selection
