import Inter11Cone

noncomputable section
open Real Set Profiles
namespace Selection

open MeasureTheory ProbabilityTheory

theorem inter11_balanced_cone {n : ℕ} {p v : Fin n → ℝ} {i j k : Fin n}
    (hp : Law p) (hi : 0 < p i) (hj : 0 < p j) (hk : 0 < p k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {y : ℝ}
    (hsum : 2*(v j+y) = v i+v k) {a : ℝ} (ha : 0 < a) :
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
  have hmi := Finset.mem_erase.mpr ⟨hij,mem_positiveSupport.mpr hi⟩
  have hmk : k ∈ ((positiveSupport p).erase j).erase i :=
    Finset.mem_erase.mpr ⟨hik.symm,Finset.mem_erase.mpr ⟨hjk.symm,mem_positiveSupport.mpr hk⟩⟩
  refine le_trans ?_ (he t).le
  change gaussianK p v t * gaussianOmega (t-v j) ≤ _
  rw [gaussianK_mul_omega hj,← Finset.mul_prod_erase _ _ hmi,
    ← Finset.mul_prod_erase _ _ hmk,←mul_assoc (gaussianPhi (t-v i))]
  apply mul_le_mul_of_nonneg_left _ (gaussianPDFReal_nonneg _ _ _)
  apply le_trans (mul_le_of_le_one_right
    (mul_pos (gaussianPhi_pos _) (gaussianPhi_pos _)).le
    (Finset.prod_le_one (fun _ _ => (gaussianPhi_pos _).le) (fun _ _ => gaussianPhi_le_one _)))
  refine (mul_le_mul (inter11_phi _ ha) (inter11_phi _ ha)
    (gaussianPhi_pos _).le (by positivity)).trans_eq ?_
  rw [sq (0.4/a*exp _),mul_mul_mul_comm (0.4/a) (exp _) (0.4/a) (exp _),mul_mul_mul_comm (0.4/a) (exp _) (0.4/a) (exp _)]
  rw [←exp_add,←exp_add]
  have hxy : a*(t-v i)+a^2/2+(a*(t-v k)+a^2/2) =
      a*(t-v j-y)+a^2/2+(a*(t-v j-y)+a^2/2) := by
    linarith only [congrArg (a*·) hsum]
  rw [hxy]

end Selection
