import ShortHazard
import GaussianCurvature

/-! The scalar barrier is preserved by mixing. -/
noncomputable section
open Real MeasureTheory
namespace Selection
variable {n : ℕ} {p : Fin n → ℝ}

theorem gaussianJ_third_lt_third (hp : Law p) (v : Fin n → ℝ) (y : ℝ) :
    deriv (deriv (deriv (gaussianJ p v))) y < 1/3 := by
  obtain ⟨hi,hd⟩ := mixtureLoss_third (supportMax_meas hp v) (supportMax_integrable hp v)
    (maxLoss_integrable hp v) gaussianOmega_affine_bound y
  rw [gaussianJ_loss hp,hd.deriv]
  have hm : Integrable (fun _ : Fin n → ℝ => (1/3:ℝ)) (gaussianSpace n) := integrable_const _
  have h (u : Fin n → ℝ) : 0 < 1/3 - deriv (deriv gaussianOmega) (supportMax hp v u-y) :=
    sub_pos.mpr (gaussianOmega_second_lt_third _)
  have ht : 0 < ∫ u, 1/3 - deriv (deriv gaussianOmega) (supportMax hp v u-y) ∂gaussianSpace n := by
    apply lt_of_le_of_ne (integral_nonneg fun u => (h u).le)
    intro he
    obtain ⟨u,hu⟩ := ((integral_eq_zero_iff_of_nonneg (fun u => (h u).le)
      (hm.sub hi)).mp he.symm).exists
    exact (h u).ne' hu
  rw [integral_sub hm hi] at ht
  simpa using sub_pos.mp ht

end Selection
