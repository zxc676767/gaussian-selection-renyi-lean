import Full10Closed

noncomputable section
open Real Set Profiles
namespace Selection

open MeasureTheory ProbabilityTheory

theorem inter11_phi (x : ℝ) {a : ℝ} (ha : 0 < a) :
    gaussianPhi x ≤ 0.4/a*exp (a*x+a^2/2) := by
  have hp (t : ℝ) : gaussianPDFReal 0 1 t ≤ 0.4*exp (a*t+a^2/2) := by
    rw [strong_pdf_id]
    apply mul_le_mul (by linarith only [strong_omega_zero.2]) _ (exp_pos _).le (by norm_num)
    exact exp_le_exp.mpr (by linarith only [sq_nonneg (t+a)])
  have hh (t : ℝ) (ht : t ≤ -a) : gaussianPhi t ≤ 0.4/a*exp (a*t+a^2/2) := by
    have hm := millsL_pos t
    unfold millsL at hm
    have h1 := mul_le_mul_of_nonneg_left (show a ≤ gaussianOmega t by
      linarith only [hm,ht]) (gaussianPhi_pos t).le
    rw [gaussianPhi_mul_omega] at h1
    rw [div_mul_eq_mul_div,le_div_iff₀ ha]
    exact h1.trans (hp t)
  rcases le_total x (-a) with h|h
  · exact hh x h
  let F := fun t => 0.4/a*exp (a*t+a^2/2)-gaussianPhi t
  have hd (t : ℝ) : HasDerivAt F (0.4*exp (a*t+a^2/2)-gaussianPDFReal 0 1 t) t := by
    convert (((((hasDerivAt_id' t).const_mul a).add_const (a^2/2)).exp).const_mul
      (0.4/a)).sub (gaussianPhi_deriv t) using 1
    field_simp
    ring
  have hmo : Monotone F := monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
    (fun t => by rw [(hd t).deriv];exact sub_nonneg.mpr (hp t))
  exact sub_nonneg.mp ((sub_nonneg.mpr (hh (-a) le_rfl)).trans (hmo h))

theorem inter11_cone {n : ℕ} {p v : Fin n → ℝ} {i j k : Fin n}
    (hp : Law p) (hi : 0 < p i) (hj : 0 < p j) (hk : 0 < p k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {y : ℝ}
    (hi' : v j + y ≤ v i) (hk' : v j + y ≤ v k) {a : ℝ} (ha : 0 < a) :
    gaussianJ p v (v j) ≤ (0.4/a)^2*exp (3*a^2-2*a*y) := by
  let b := (0.4/a)^2*exp (3*a^2-2*a*y)
  have he (t : ℝ) : gaussianPDFReal 0 1 (t-v j)*(0.4/a*exp (a*(t-v j-y)+a^2/2))^2 =
      b * gaussianPDFReal (v j+2*a) 1 t := by
    simp only [b,gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, mul_pow]
    rw [sq (exp _)]
    have he' : exp (-((t-v j)^2)/2)*(exp (a*(t-v j-y)+a^2/2) * exp (a*(t-v j-y)+a^2/2)) =
        exp (3*a^2-2*a*y)*exp (-((t-(v j+2*a))^2)/2) := by
      rw [←exp_add,←exp_add,←exp_add]
      congr 1
      ring
    linear_combination ((√(2*π))⁻¹*(0.4/a)^2)*he'
  change gaussianJ p v (v j) ≤ b
  have hint := (integrable_gaussianPDFReal (v j+2*a) 1).const_mul b
  refine le_trans ?_ (show (∫ t, b*gaussianPDFReal (v j+2*a) 1 t) ≤ b by
    rw [integral_mul_left,integral_gaussianPDFReal_eq_one _ one_ne_zero,mul_one])
  apply integral_mono (gaussianJ_kernel_integrable hp v _) hint
  intro t
  refine (cone_kernel hi hj hk hij hik hjk hi' hk' t).trans ?_
  refine le_trans ?_ (he t).le
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (gaussianPhi_pos _).le
    (inter11_phi _ ha) _) (gaussianPDFReal_nonneg _ _ _)

end Selection
