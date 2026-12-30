import MaxMixture
import MaxIntegrable
import LossDerivatives
import GapSmooth

noncomputable section
open Real MeasureTheory
namespace Selection
variable {n : ℕ} {p : Fin n → ℝ}

theorem gaussianJ_loss (hp : Law p) (v : Fin n → ℝ) :
    gaussianJ p v = mixtureLoss (gaussianSpace n) (supportMax hp v) :=
  funext (gaussianJ_mixture hp v)

theorem gaussianJ_twice (hp : Law p) (v : Fin n → ℝ) :
    Differentiable ℝ (deriv (gaussianJ p v)) := by
  rw [gaussianJ_loss hp]
  exact fun y => (mixtureLoss_deriv2 (supportMax_meas hp v) (supportMax_integrable hp v)
    (maxLoss_integrable hp v) gaussianOmega_affine_bound y).differentiableAt

theorem gaussianJ_thrice (hp : Law p) (v : Fin n → ℝ) :
    Differentiable ℝ (deriv (deriv (gaussianJ p v))) := by
  rw [gaussianJ_loss hp]
  exact fun y => (mixtureLoss_deriv3 (supportMax_meas hp v) (supportMax_integrable hp v)
    (maxLoss_integrable hp v) gaussianOmega_affine_bound y).differentiableAt

theorem gaussianM_smooth (hp : Law p) (v : Fin n → ℝ) :
    Differentiable ℝ (gaussianM p v) ∧ Differentiable ℝ (deriv (gaussianM p v)) :=
  gaussianM_twice hp (gaussianJ_twice hp v) (gaussianJ_thrice hp v)

theorem gaussianJ_second_pos (hp : Law p) (v : Fin n → ℝ) (y : ℝ) :
    0 < deriv (deriv (gaussianJ p v)) y := by
  obtain ⟨hi,hd⟩ := mixtureLoss_second (supportMax_meas hp v) (supportMax_integrable hp v)
    (maxLoss_integrable hp v) gaussianOmega_affine_bound y
  rw [gaussianJ_loss hp,hd.deriv]
  have h (u : Fin n → ℝ) : 0 < -deriv gaussianOmega (supportMax hp v u-y) :=
    neg_pos.mpr (gaussianOmega_deriv_range _).2
  apply lt_of_le_of_ne (integral_nonneg fun u => (h u).le)
  intro he
  obtain ⟨u,hu⟩ := ((integral_eq_zero_iff_of_nonneg (fun u => (h u).le) hi).mp he.symm).exists
  exact (h u).ne' hu

theorem gaussianJ_third_pos (hp : Law p) (v : Fin n → ℝ) (y : ℝ) :
    0 < deriv (deriv (deriv (gaussianJ p v))) y := by
  obtain ⟨hi,hd⟩ := mixtureLoss_third (supportMax_meas hp v) (supportMax_integrable hp v)
    (maxLoss_integrable hp v) gaussianOmega_affine_bound y
  rw [gaussianJ_loss hp,hd.deriv]
  have h (u : Fin n → ℝ) : 0 < deriv (deriv gaussianOmega) (supportMax hp v u-y) :=
    gaussianOmega_second_pos _
  apply lt_of_le_of_ne (integral_nonneg fun u => (h u).le)
  intro he
  obtain ⟨u,hu⟩ := ((integral_eq_zero_iff_of_nonneg (fun u => (h u).le) hi).mp he.symm).exists
  exact (h u).ne' hu

end Selection
