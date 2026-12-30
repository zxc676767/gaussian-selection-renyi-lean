import ThresholdForms
import TriadMomentsBase
import ScoreDeriv

noncomputable section
open Real Selection ProbabilityTheory MeasureTheory Filter
namespace SharpGap

def cross (d t : ℝ) := gaussianPDFReal 0 1 t * gaussianPhi (t+d)
def pairWin (d : ℝ) := ∫ t, cross d t

theorem cross_integrable (d : ℝ) : Integrable (cross d) := by
  exact ((integrable_gaussianPDFReal 0 1).norm).mono'
    ((measurable_gaussianPDFReal _ _).mul
      (gaussianPhi_mono.measurable.comp (measurable_id.add measurable_const))).aestronglyMeasurable
    (ae_of_all _ fun t => by
      simp only [cross, Real.norm_eq_abs, abs_mul, abs_of_pos (gaussianPhi_pos _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (gaussianPhi_le_one _))

theorem pairWin_zero : pairWin 0 = 1/2 := by
  have hd (x : ℝ) : HasDerivAt (fun t => (gaussianPhi t)^2)
      (2 * cross 0 x) x := by
    convert (gaussianPhi_deriv x).pow 2 using 1
    norm_num [cross]
    ring
  have he := integral_of_hasDerivAt_of_tendsto hd ((cross_integrable 0).const_mul 2)
    (triad_Phi_bot.pow 2) (triad_Phi_top.pow 2)
  rw [integral_mul_left] at he
  unfold pairWin
  linarith

theorem pair_cross_d (d : ℝ) :
    HasDerivAt pairWin (∫ t, gaussianPDFReal 0 1 t * gaussianPDFReal 0 1 (t+d)) d := by
  have hd (t v : ℝ) : HasDerivAt (fun y => cross y t)
      (gaussianPDFReal 0 1 t * gaussianPDFReal 0 1 (t+v)) v := by
    simpa only [Function.comp_def,mul_one] using
      (((gaussianPhi_deriv (t+v)).comp v ((hasDerivAt_id' v).const_add t)).const_mul
      (gaussianPDFReal 0 1 t))
  have he := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := cross)
    (F' := fun v t => gaussianPDFReal 0 1 t * gaussianPDFReal 0 1 (t+v))
    (bound := fun t => gaussianPDFReal 0 1 t * scoreNormalConst) (x₀ := d)
    (μ := volume) (ε := 1) zero_lt_one
    (Eventually.of_forall fun v => (cross_integrable v).aestronglyMeasurable)
    (cross_integrable d)
    ((measurable_gaussianPDFReal _ _).mul
      ((measurable_gaussianPDFReal _ _).comp (measurable_id.add measurable_const))).aestronglyMeasurable
    (ae_of_all _ fun t v _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _))]
      exact mul_le_mul_of_nonneg_left (scoreNormal_le _) (gaussianPDFReal_nonneg _ _ _))
    ((integrable_gaussianPDFReal _ _).mul_const _) (ae_of_all _ fun t v _ => hd t v)
  exact he.2

end SharpGap
