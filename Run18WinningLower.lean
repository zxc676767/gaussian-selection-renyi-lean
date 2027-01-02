import Run18WinningBase
import TriadMoments

/-! A product lower bound from a threshold event for the trailing label. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


theorem winning18_survival (c : ℝ) :
    (∫ t in Ioi c, gaussianPDFReal 0 1 t) = gaussianPhi (-c) := by
  rw [gaussianPhi_density,← integral_Iic_eq_integral_Iio,
    ← integral_comp_neg_Ioi c (gaussianPDFReal 0 1)]
  simp only [triad_pdf_even]

variable {d x r : ℝ}

theorem winning18_floor (j m : ℕ) (hd : 0 ≤ d) (hr : 0 ≤ r)
    (hx : x = ((j:ℝ)+1+1)*r) {t : ℝ} (ht : ((j:ℝ)+1)*r < t) :
    gaussianPhi (-r)^(j+1) * gaussianPhi 0^(m-1) ≤ winning18F j m d x t := by
  have ht' : 0 ≤ t := le_trans (by positivity) ht.le
  have hu : -r ≤ t-x := by linarith only [hx,ht]
  have hv := gaussianPhi_mono hu
  have hw := gaussianPhi_mono (hu.trans (le_add_of_nonneg_right hd))
  rw [pow_succ]
  exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (gaussianPhi_pos _).le hv _) hw
    (gaussianPhi_pos _).le (pow_nonneg (gaussianPhi_pos _).le _))
    (pow_le_pow_left₀ (gaussianPhi_pos _).le (gaussianPhi_mono ht') _)
    (pow_nonneg (gaussianPhi_pos _).le _) (mul_nonneg
    (pow_nonneg (gaussianPhi_pos _).le _) (gaussianPhi_pos _).le)

theorem winning18_lower (j m : ℕ) (hd : 0 ≤ d) (hr : 0 ≤ r)
    (hx : x = ((j:ℝ)+1+1)*r) :
    gaussianPhi (-(((j:ℝ)+1)*r)) * (gaussianPhi (-r)^(j+1) * gaussianPhi 0^(m-1)) ≤
      winning18V j m d x := by
  let c := ((j:ℝ)+1)*r
  let a := gaussianPhi (-r)^(j+1) * gaussianPhi 0^(m-1)
  have hi := winning18_integrable j m d x
  rw [← winning18_survival,← integral_mul_right]
  refine le_trans ?_ (setIntegral_le_integral (s := Ioi c) hi (ae_of_all _ fun t =>
    mul_nonneg (gaussianPDFReal_nonneg _ _ _) (winning18_pos _ _ _ _ _).le))
  apply setIntegral_mono_on ((integrable_gaussianPDFReal 0 1).mul_const a).integrableOn
    hi.integrableOn measurableSet_Ioi
  intro t ht
  exact mul_le_mul_of_nonneg_left (winning18_floor j m hd hr hx ht)
    (gaussianPDFReal_nonneg _ _ _)

end Selection
