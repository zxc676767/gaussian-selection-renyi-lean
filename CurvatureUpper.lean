import ScoreHigher
import LossQuadratic

noncomputable section
open Real MeasureTheory
namespace Selection
variable {n : ℕ} {p : Fin n → ℝ}

theorem gaussianJ_quadratic (hp : Law p) (v : Fin n → ℝ) (y k : ℝ) :
    0 < (1+k^2)*gaussianJ p v y +
      (deriv (deriv (gaussianJ p v)) y - 2*k*deriv (gaussianJ p v) y) := by
  obtain ⟨hi, hd⟩ := mixtureLoss_first (supportMax_meas hp v) (supportMax_integrable hp v)
    (maxLoss_integrable hp v) gaussianOmega_affine_bound y
  obtain ⟨hi₂, hd₂⟩ := mixtureLoss_second (supportMax_meas hp v) (supportMax_integrable hp v)
    (maxLoss_integrable hp v) gaussianOmega_affine_bound y
  rw [gaussianJ_loss hp,hd₂.deriv,hd.deriv]
  exact lossQuadratic_integral (X := fun u => supportMax hp v u - y)
    (maxLoss_integrable hp v y) hi hi₂ k

theorem gaussianM_deriv_lt_one (hp : Law p) (v : Fin n → ℝ) (x : ℝ) :
    deriv (gaussianM p v) x < 1 := by
  let k := gaussianM p v x
  have hj := gaussianJ_pos hp v (-x)
  have hq := gaussianJ_quadratic hp v (-x) k
  have he : deriv (gaussianJ p v) (-x) = k * gaussianJ p v (-x) :=
    (div_mul_cancel₀ _ hj.ne').symm
  rw [he] at hq
  rw [(gaussianM_hasDerivAt hp (gaussianJ_twice hp v) x).deriv]
  change k^2 - _ < 1
  rw [sub_lt_comm, lt_div_iff₀ hj]
  linarith

end Selection
