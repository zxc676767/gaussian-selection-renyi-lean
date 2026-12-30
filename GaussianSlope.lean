import CdfShift
import RateBound
import GaussianCurvature

/-! A shift of the entire integrand gives a slope bound on every face. -/
noncomputable section
open Real MeasureTheory
namespace Selection
variable {n : ℕ} {p : Fin n → ℝ} {i : Fin n}

theorem gaussianK_shift (hi : 0 < p i) (v : Fin n → ℝ) (t u : ℝ) (hu : 0 ≤ u) :
    gaussianK p v (t-u) ≤ exp (u*(t-v i))*gaussianK p v t := by
  have hm := mem_positiveSupport.mpr hi
  unfold gaussianK
  rw [← Finset.mul_prod_erase _ _ hm, ← Finset.mul_prod_erase _ (fun j => gaussianPhi (t-v j)) hm,
    ← mul_assoc, show t-u-v i = t-v i-u by ring]
  refine mul_le_mul (gaussianPhi_shift _ _ hu) ?_
    (Finset.prod_nonneg fun _ _ => (gaussianPhi_pos _).le)
    (mul_nonneg (exp_pos _).le (gaussianPhi_pos _).le)
  exact Finset.prod_le_prod (fun _ _ => (gaussianPhi_pos _).le)
    (fun _ _ => gaussianPhi_mono (by linarith))

theorem gaussianJ_shift_le (hp : Law p) (hi : 0 < p i) (v : Fin n → ℝ)
    (y u : ℝ) (hu : 0 ≤ u) :
    gaussianJ p v (y-2*u) ≤ exp (u*(y-v i))*gaussianJ p v y := by
  unfold gaussianJ
  rw [← integral_add_right_eq_self _ (-u), ← integral_mul_left]
  apply integral_mono ((gaussianJ_kernel_integrable hp v (y-2*u)).comp_add_right (-u))
    ((gaussianJ_kernel_integrable hp v y).const_mul _)
  intro t
  change gaussianK p v (t + -u) * gaussianOmega (t + -u - (y - 2*u)) ≤ _
  rw [show t + -u - (y - 2*u) = t-y+u by ring]
  refine (mul_le_mul (gaussianK_shift hi v t u hu) (gaussianOmega_shift (t-y) u hu)
    (gaussianOmega_pos _).le (mul_nonneg (exp_pos _).le
      (Finset.prod_nonneg fun _ _ => (gaussianPhi_pos _).le))).trans_eq ?_
  rw [mul_mul_mul_comm, ← exp_add, show u*(t-v i) + -u*(t-y) = u*(y-v i) by ring]

theorem gaussianJ_slope (hp : Law p) (hi : 0 < p i) (v : Fin n → ℝ) (y : ℝ) :
    (v i-y)/2 ≤ deriv (gaussianJ p v) y / gaussianJ p v y :=
  score_shift_lower (gaussianJ_differentiable hp v) (gaussianJ_pos hp v) (v i) y
    (gaussianJ_shift_le hp hi v y)

theorem PriceSolution.half_gap {α h : ℝ} {v : Fin n → ℝ}
    (hs : PriceSolution α h p v) (t : ℝ) : t/2 ≤ gaussianM p v t := by
  obtain ⟨j,hj,he⟩ := hs.top
  simpa [he, gaussianM] using gaussianJ_slope hs.law hj v (-t)

end Selection
