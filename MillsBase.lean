import ScoreIntegralPositive
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

noncomputable section
open MeasureTheory ProbabilityTheory Real Set
namespace Selection

theorem standardPDF_deriv (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  have hd := ((((hasDerivAt_id' x).pow 2).neg.div_const 2).exp).const_mul
    (Real.sqrt (2 * Real.pi))⁻¹
  unfold gaussianPDFReal
  simp only [NNReal.coe_one, mul_one, sub_zero]
  convert hd using 1
  norm_num
  ring

theorem gaussianPhi_deriv (x : ℝ) :
    HasDerivAt gaussianPhi (gaussianPDFReal 0 1 x) x := by
  have hc : Continuous (gaussianPDFReal 0 1) :=
    continuous_iff_continuousAt.mpr fun t => (standardPDF_deriv t).continuousAt
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable x x)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hi := integrable_gaussianPDFReal 0 1
  apply (hd.add_const (gaussianPhi x)).congr_of_eventuallyEq
  filter_upwards with y
  simp only [gaussianPhi_density, ← integral_Iic_eq_integral_Iio]
  exact sub_eq_iff_eq_add.mp (intervalIntegral.integral_Iic_sub_Iic
    (a := x) (b := y) hi.integrableOn hi.integrableOn)

theorem gaussianOmega_pos (x : ℝ) : 0 < gaussianOmega x :=
  div_pos (gaussianPDFReal_pos 0 1 x one_ne_zero) (gaussianPhi_pos x)

theorem gaussianOmega_deriv (x : ℝ) :
    HasDerivAt gaussianOmega (-(x + gaussianOmega x) * gaussianOmega x) x := by
  have hn := (gaussianPhi_pos x).ne'
  unfold gaussianOmega
  convert (standardPDF_deriv x).div (gaussianPhi_deriv x) hn using 1
  field_simp
  ring

theorem gaussianPhi_mul_omega (x : ℝ) :
    gaussianPhi x * gaussianOmega x = gaussianPDFReal 0 1 x :=
  mul_div_cancel₀ _ (gaussianPhi_pos x).ne'

theorem gaussianPhi_strict : StrictMono gaussianPhi :=
  strictMono_of_deriv_pos fun x => by
    rw [(gaussianPhi_deriv x).deriv]
    exact gaussianPDFReal_pos _ _ _ one_ne_zero

theorem gaussianPhi_lt_one (x : ℝ) : gaussianPhi x < 1 :=
  (gaussianPhi_strict (show x < x+1 by linarith)).trans_le (gaussianPhi_le_one _)

end Selection
