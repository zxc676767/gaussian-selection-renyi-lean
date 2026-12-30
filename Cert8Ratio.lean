import MaxIntegrable
import GridBase

/-! Reciprocal stability and an expression for the CDF that uses no
square-root or exponential constant. -/
noncomputable section
namespace Selection

theorem cert8_inv_floor {x : ℝ} (hx : |x| ≤ 23) : 1/25 ≤ gridInv x := by
  have h0 : gaussianOmega 0 ≤ 1 := by
    have h : 1 ≤ gridInv 0 := by
      have he := (abs_le.mp gridInit_error).1
      unfold gridInit at he
      linarith only [he]
    rw [gridInv] at h
    exact (one_le_inv₀ (gaussianOmega_pos 0)).mp h
  rw [gridInv,← one_div]
  exact one_div_le_one_div_of_le (gaussianOmega_pos _)
    ((gaussianOmega_affine_bound _).trans (by linarith only [hx,h0]))

theorem cert8_symmetry (x : ℝ) :
    gaussianPhi x * (gridInv x + gridInv (-x)) = gridInv x := by
  have he : gaussianPhi x * gaussianOmega x = gaussianPhi (-x) * gaussianOmega (-x) := by
    rw [gaussianPhi_mul_omega,gaussianPhi_mul_omega,triad_pdf_even]
  have hh : gaussianPhi x * gridInv (-x) = gaussianPhi (-x) * gridInv x := by
    rw [gridInv,gridInv,← div_eq_mul_inv,← div_eq_mul_inv,
      div_eq_div_iff (gaussianOmega_pos _).ne' (gaussianOmega_pos _).ne']
    exact he
  rw [mul_add,hh,← add_mul,triad_phi_add_neg,one_mul]

theorem cert8_inv_stable {x a : ℝ} (hx : |x| ≤ 23) (h : |gridInv x-a| ≤ 1/10^115) :
    1/30 ≤ a ∧ |gaussianOmega x-a⁻¹| ≤ 1/10^110 := by
  have hf := cert8_inv_floor hx
  have ha : 1/30 ≤ a := by linarith only [hf,(abs_le.mp h).2]
  refine ⟨ha,?_⟩
  have h1 : 0 < a := by linarith only [ha]
  have h2 : 0 < gridInv x := by linarith only [hf]
  have h3 : (1:ℝ)/25 * (1/30) ≤ gridInv x*a := mul_le_mul hf ha (by norm_num) h2.le
  have he : gaussianOmega x-a⁻¹ = (a-gridInv x)/(gridInv x*a) := by
    rw [eq_div_iff (mul_pos h2 h1).ne',sub_mul,
      show gaussianOmega x * (gridInv x*a) = a by
        rw [← mul_assoc,gridInv,mul_inv_cancel₀ (gaussianOmega_pos x).ne',one_mul],
      mul_left_comm,inv_mul_cancel₀ h1.ne',mul_one]
  rw [he,abs_div,abs_sub_comm,abs_of_pos (mul_pos h2 h1),div_le_iff₀ (mul_pos h2 h1)]
  linarith only [h,h3]

theorem cert8_phi_stable {x a b : ℝ} (hx : |x| ≤ 23)
    (h : |gridInv x-a| ≤ 1/10^115) (g : |gridInv (-x)-b| ≤ 1/10^115) :
    |gaussianPhi x-a/(a+b)| ≤ 1/10^110 := by
  have ha := (cert8_inv_stable hx h).1
  have hb := (cert8_inv_stable (by rwa [abs_neg]) g).1
  have hp : 0 < a+b := by linarith
  have h1 : |gaussianPhi x| ≤ 1 := by
    rw [abs_of_pos (gaussianPhi_pos _)]
    exact gaussianPhi_le_one _
  have h2 := (abs_add_le (gridInv x-a) (gridInv (-x)-b)).trans (add_le_add h g)
  have h3 : |gaussianPhi x*((gridInv x-a)+(gridInv (-x)-b))| ≤ 1*(1/10^115+1/10^115) := by
    rw [abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
  have he : gaussianPhi x * (a+b)-a =
      (gridInv x-a)-gaussianPhi x*((gridInv x-a)+(gridInv (-x)-b)) := by
    linarith only [cert8_symmetry x]
  rw [show gaussianPhi x - a/(a+b) = (gaussianPhi x*(a+b)-a)/(a+b) by
    rw [sub_div,mul_div_cancel_right₀ _ hp.ne'],abs_div,abs_of_pos hp,div_le_iff₀ hp,he]
  apply (abs_sub _ _).trans
  linarith only [h,h3,ha,hb]

end Selection
