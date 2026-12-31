import Full10Closed

noncomputable section
open Real Set Profiles
namespace Selection

open MeasureTheory ProbabilityTheory

theorem inter11_x_pdf :
    Integrable (fun t => -(t:ℝ)*gaussianPDFReal 0 1 t) := by
  have hi := (integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)).const_mul
    (-(√(2*π))⁻¹)
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
  refine hi.congr (ae_of_all _ fun t => ?_)
  dsimp only
  rw [show -(1/2:ℝ)*t^2 = -(t^2)/2 by ring]
  ring

theorem inter11_binary_moment :
    Integrable (fun t => gaussianPDFReal 0 1 t*gaussianPhi t*millsL t) ∧
    (∫ t, gaussianPDFReal 0 1 t*gaussianPhi t*millsL t) = 1/√π := by
  let P := gaussianPDFReal 0 1
  have h1 := triad_mul_phi_integrable inter11_x_pdf
  have h2 : Integrable (fun t => P t * P t) := by simpa [P,sq] using triad_pdf_sq_integrable
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable standardPDF_deriv gaussianPhi_deriv h2
    h1 (triad_mul_phi_integrable (integrable_gaussianPDFReal 0 1))
  change (∫ t, P t * P t) = -(∫ t, -t * P t * gaussianPhi t) at h
  have he (t : ℝ) : gaussianPDFReal 0 1 t*gaussianPhi t*millsL t =
      P t*P t - (-t * P t * gaussianPhi t) := by
    unfold P millsL
    rw [mul_add,mul_assoc (gaussianPDFReal 0 1 t) (gaussianPhi t) (gaussianOmega t),
      gaussianPhi_mul_omega]
    ring
  simp only [he]
  refine ⟨h2.sub' h1,?_⟩
  rw [integral_sub h2 h1,←neg_neg (∫ t, -t*P t*gaussianPhi t),←h]
  have hb : (∫ t, P t * P t) = 1/(2*√π) := by simpa [P,sq] using triad_integral_sq
  rw [hb]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr pi_pos)]
  all_goals ring

theorem inter11_binary_cap {n : ℕ} {p v : Fin n → ℝ} {i k : Fin n}
    (hp : Law p) (hi : 0 < p i) (hk : 0 < p k) (hki : v k < v i) :
    deriv (gaussianJ p v) (v k) ≤ 1/√π := by
  let f := fun t => gaussianPDFReal 0 1 t*gaussianPhi t*millsL t
  obtain ⟨hf,he⟩ := inter11_binary_moment
  change Integrable f at hf
  change (∫ t, f t) = _ at he
  obtain ⟨h1,h2⟩ := momentZone_first (nearKernel hp v) (v k)
  have hm : i ∈ (positiveSupport p).erase k :=
    Finset.mem_erase.mpr ⟨fun h => hki.ne (congrArg v h.symm),mem_positiveSupport.mpr hi⟩
  change deriv (momentZoneJ (gaussianK p v)) (v k) ≤ _
  rw [h2.deriv,← he,← integral_add_right_eq_self f (-v k)]
  refine integral_mono h1 (hf.comp_add_right _) ?_
  intro t
  dsimp only [f]
  rw [← mul_assoc,gaussianK_mul_omega hk,← Finset.mul_prod_erase _ _ hm,←sub_eq_add_neg]
  apply mul_le_mul_of_nonneg_right _ (millsL_pos _).le
  apply mul_le_mul_of_nonneg_left _ (gaussianPDFReal_nonneg _ _ _)
  apply le_trans (mul_le_of_le_one_right (gaussianPhi_pos _).le
    (Finset.prod_le_one (fun _ _ => (gaussianPhi_pos _).le) (fun _ _ => gaussianPhi_le_one _)))
  exact gaussianPhi_mono (sub_le_sub_left hki.le _)

end Selection
