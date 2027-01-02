import Run18WinningModel
import Rank8Density
import TriadMomentsBase

/-! Probability of the middle group winning, in its own Gaussian coordinate. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


def threshold18F (j m : ℕ) (d x t : ℝ) :=
  gaussianPDFReal 0 1 t * (gaussianPhi (t-d)^j * gaussianPhi (t-d+x)^m)

def threshold18W (j : ℕ) (d : ℝ) := winning18B j 0 d 0

theorem threshold18_phi : Continuous gaussianPhi :=
  continuous_iff_continuousAt.mpr fun t => (gaussianPhi_deriv t).continuousAt

theorem threshold18_cont (j m : ℕ) (d x : ℝ) : Continuous (threshold18F j m d x) := by
  have h := threshold18_phi
  have h' : Continuous (gaussianPDFReal 0 1) :=
    continuous_iff_continuousAt.mpr fun t => (standardPDF_deriv t).continuousAt
  unfold threshold18F
  fun_prop

theorem threshold18_bound (j m : ℕ) (d x t : ℝ) :
    ‖threshold18F j m d x t‖ ≤ gaussianPDFReal 0 1 t := by
  have hp := gaussianPDFReal_nonneg (0:ℝ) 1 t
  have h1 := (gaussianPhi_pos (t-d)).le
  have h2 := (gaussianPhi_pos (t-d+x)).le
  unfold threshold18F
  rw [Real.norm_of_nonneg (mul_nonneg hp (mul_nonneg (pow_nonneg h1 _) (pow_nonneg h2 _)))]
  exact mul_le_of_le_one_right hp (mul_le_one₀
    (pow_le_one₀ h1 (gaussianPhi_le_one _)) (pow_nonneg h2 _)
    (pow_le_one₀ h2 (gaussianPhi_le_one _)))

theorem threshold18_int (j m : ℕ) (d x : ℝ) : Integrable (threshold18F j m d x) :=
  (integrable_gaussianPDFReal _ _).mono' (threshold18_cont _ _ _ _).aestronglyMeasurable
    (ae_of_all _ (threshold18_bound j m d x))

theorem threshold18_zero (j : ℕ) : threshold18W j 0 = 1/((j:ℝ)+1) := by
  have hn : 0 < j+1 := Nat.succ_pos j
  have h := rank_J hn
  rw [Nat.cast_add,Nat.cast_one,mul_comm,← eq_div_iff (by positivity)] at h
  refine Eq.trans ?_ h
  unfold threshold18W winning18B gaussianJ
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [rank_K hn,sub_zero,pow_zero,mul_one,pow_succ]
  rw [← gaussianPhi_mul_omega]
  ring

end Selection
