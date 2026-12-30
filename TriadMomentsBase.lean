import TriadMoments
import MillsBase

/-! Normalization of the mean at three equal offsets. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection

theorem triad_Phi_neg_limit :
    Tendsto (fun x : ℝ => gaussianPhi (-x)) atTop (𝓝 0) := by
  have he : Tendsto (fun x : ℝ => exp (2*(-x)+2)) atTop (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ => 2*x) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num : (0:ℝ)<2) tendsto_id
    have hl := (tendsto_exp_neg_atTop_nhds_zero.comp ht).mul_const (exp 2)
    simpa only [Function.comp_def, zero_mul, mul_neg, exp_add] using hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun _ => (gaussianPhi_pos _).le) (fun _ => gaussianPhi_exp_bound _)

theorem triad_Phi_top :
    Tendsto gaussianPhi atTop (𝓝 1) := by
  have h := triad_Phi_neg_limit.const_sub 1
  rw [sub_zero] at h
  exact h.congr' (Eventually.of_forall fun x => by
    linarith [triad_phi_add_neg x])

theorem triad_Phi_bot :
    Tendsto gaussianPhi atBot (𝓝 0) := by
  simpa only [Function.comp_def, neg_neg] using
    triad_Phi_neg_limit.comp (show Tendsto (fun x : ℝ => -x) atBot atTop from tendsto_neg_atBot_atTop)

theorem triad_integral_pdf_Phi_sq :
    (∫ x, gaussianPDFReal 0 1 x * (gaussianPhi x)^2) = 1 / 3 := by
  have hd (x : ℝ) : HasDerivAt (fun t => (gaussianPhi t)^3)
      (3 * (gaussianPDFReal 0 1 x * (gaussianPhi x)^2)) x := by
    convert (gaussianPhi_deriv x).pow 3 using 1
    norm_num
    ring
  have hi := triad_mul_phi_integrable (triad_mul_phi_integrable
    (integrable_gaussianPDFReal 0 1))
  have hi' : Integrable (fun x => gaussianPDFReal 0 1 x * (gaussianPhi x)^2) := by
    simpa only [sq, mul_assoc] using hi
  have h := integral_of_hasDerivAt_of_tendsto hd (hi'.const_mul 3)
    (triad_Phi_bot.pow 3) (triad_Phi_top.pow 3)
  rw [integral_mul_left] at h
  linarith

end Selection
