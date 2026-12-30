import Sharp9Center

/-! The density 3 Φ² φ has unit mass and bounded second moment. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Selection
variable {n k : ℕ} {p v : Fin n → ℝ} {x y z κ β α : ℝ}

open ProbabilityTheory

theorem sharp10_pdf_poly (k : ℕ) :
    Integrable (fun t : ℝ => t^k * gaussianPDFReal 0 1 t) := by
  have h := (integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)
    (by linarith [Nat.cast_nonneg (α := ℝ) k] : (-1:ℝ) < (k:ℝ))).const_mul (√(2*π))⁻¹
  apply h.congr
  filter_upwards with t
  rw [Real.rpow_natCast]
  unfold gaussianPDFReal
  simp only [NNReal.coe_one,mul_one,sub_zero]
  rw [show -(t^2)/2 = -(1/2:ℝ)*t^2 by ring]
  ring

theorem sharp10_pdf_var :
    (∫ t : ℝ, t^2 * gaussianPDFReal 0 1 t) = 1 := by
  have hi : Integrable (fun t : ℝ => t * gaussianPDFReal 0 1 t) := by
    simpa using sharp10_pdf_poly 1
  have h := sharp9_zero hi
    (g := fun t => gaussianPDFReal 0 1 t - t^2 * gaussianPDFReal 0 1 t)
    ((integrable_gaussianPDFReal 0 1).sub' (sharp10_pdf_poly 2)) (by
      intro t
      convert (hasDerivAt_id' t).mul (standardPDF_deriv t) using 1
      ring)
  rw [integral_sub (integrable_gaussianPDFReal 0 1) (sharp10_pdf_poly 2),
    integral_gaussianPDFReal_eq_one 0 one_ne_zero] at h
  linarith only [h]

theorem sharp10D_nonneg (t : ℝ) : 0 ≤ sharp9D t :=
  mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (gaussianPDFReal_pos _ _ _ one_ne_zero).le

theorem sharp10D_mass : (∫ t, sharp9D t) = 1 := by
  have h (t : ℝ) : sharp9D t = 3*(gaussianPDFReal 0 1 t * (gaussianPhi t)^2) := by
    unfold sharp9D
    ring
  simp_rw [h]
  rw [integral_mul_left,triad_integral_pdf_Phi_sq]
  norm_num

theorem sharp10D_int : Integrable sharp9D :=
  Integrable.of_integral_ne_zero (by rw [sharp10D_mass]; norm_num)

theorem sharp10D_bound (t : ℝ) : sharp9D t * (6+t^2) ≤
    sharp9D t * 6 + 3*(t^2 * gaussianPDFReal 0 1 t) := by
  have h := gaussianPhi_le_one t
  have hg : sharp9D t ≤ 3*gaussianPDFReal 0 1 t :=
    mul_le_mul_of_nonneg_right (by nlinarith only [h,gaussianPhi_pos t])
      (gaussianPDFReal_pos _ _ _ one_ne_zero).le
  linarith only [mul_le_mul_of_nonneg_right hg (sq_nonneg t)]

theorem sharp10D_major :
    Integrable (fun t : ℝ => sharp9D t * 6 + 3*(t^2*gaussianPDFReal 0 1 t)) ∧
    (∫ t : ℝ, sharp9D t * 6 + 3*(t^2*gaussianPDFReal 0 1 t)) = 9 := by
  have ha := sharp10D_int.mul_const 6
  have hb := (sharp10_pdf_poly 2).const_mul 3
  refine ⟨ha.add'' hb,?_⟩
  rw [integral_add ha hb,integral_mul_right,integral_mul_left,sharp10D_mass,sharp10_pdf_var]
  norm_num

end Selection
