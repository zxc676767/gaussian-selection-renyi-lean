import TriadScore
import MaxIntegrable

/-! Polynomial moments used at the singular point of the test. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Selection
variable {n k : ℕ} {p v : Fin n → ℝ} {x y z κ β α : ℝ}

open ProbabilityTheory

def sharp9A (k : ℕ) (x : ℝ) := x^k * (gaussianPDFReal 0 1 x)^3
def sharp9B (k : ℕ) (x : ℝ) := x^k * (gaussianPDFReal 0 1 x)^2 * gaussianPhi x
def sharp9W (x : ℝ) := sharp9A 0 x * gaussianOmega x
def sharp9X (x : ℝ) := x * sharp9W x
def sharp9K (x : ℝ) := sharp9W x * gaussianOmega x

theorem sharp9A_integrable (k : ℕ) : Integrable (sharp9A k) := by
  have h := (integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 3/2)
    (by linarith [Nat.cast_nonneg (α := ℝ) k] : (-1:ℝ) < (k:ℝ))).const_mul
    ((√(2*π))⁻¹ ^ 3)
  apply h.congr
  filter_upwards with t
  rw [Real.rpow_natCast,sharp9A,triad_pdf_cube]
  ring

theorem sharp9B_integrable (k : ℕ) : Integrable (sharp9B k) := by
  unfold sharp9B
  apply triad_mul_phi_integrable
  have h := (integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1)
    (by linarith [Nat.cast_nonneg (α := ℝ) k] : (-1:ℝ) < (k:ℝ))).const_mul
    ((√(2*π))⁻¹ ^ 2)
  apply h.congr
  filter_upwards with t
  rw [Real.rpow_natCast,triad_pdf_sq]
  ring

theorem sharp9_omega_int {f : ℝ → ℝ} (hf : Integrable f)
    (hg : Integrable (fun t => t * f t)) :
    Integrable (fun t => f t * gaussianOmega t) := by
  have hc : Continuous gaussianOmega :=
    continuous_iff_continuousAt.mpr (fun t => (gaussianOmega_deriv t).continuousAt)
  apply ((hf.norm.mul_const (gaussianOmega 0)).add hg.norm).mono'
    (hf.aestronglyMeasurable.mul hc.aestronglyMeasurable)
  filter_upwards with t
  simp only [Pi.add_apply,Pi.mul_apply,norm_mul,Real.norm_eq_abs,abs_of_pos (gaussianOmega_pos _)]
  linarith only [mul_le_mul_of_nonneg_left (gaussianOmega_affine_bound t) (abs_nonneg (f t))]

theorem sharp9W_integrable : Integrable sharp9W := by
  apply sharp9_omega_int (sharp9A_integrable 0)
  have h := sharp9A_integrable 1
  unfold sharp9A at h ⊢
  simpa using h

theorem sharp9X_integrable : Integrable sharp9X := by
  have h := sharp9_omega_int (sharp9A_integrable 1) (by
    apply (sharp9A_integrable 2).congr
    filter_upwards with t
    unfold sharp9A
    ring)
  apply h.congr
  filter_upwards with t
  unfold sharp9X sharp9W sharp9A
  ring

theorem sharp9K_integrable : Integrable sharp9K :=
  sharp9_omega_int sharp9W_integrable sharp9X_integrable

theorem sharp9_zero {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (hd : ∀ t, HasDerivAt f (g t) t) :
    (∫ t, g t) = 0 := by
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := f) (v := fun _ => (1:ℝ)) (u' := g) (v' := fun _ => (0:ℝ))
    hd (fun t => hasDerivAt_const t (1:ℝ)) (by change Integrable (fun x => f x * 0); simp)
    (by change Integrable (fun x => g x * 1); simpa using hg)
    (by change Integrable (fun x => f x * 1); simpa using hf)
  simpa using h.symm



theorem sharp9_a0 : (∫ x, sharp9A 0 x) = 1/(2*π*√3) := by
  simpa [sharp9A] using triad_integral_cube

theorem sharp9_b0 : (∫ x, sharp9B 0 x) = 1/(4*√π) := by
  simpa [sharp9B] using triad_integral_sq_Phi

theorem sharp9_b1 : (∫ x, sharp9B 1 x) = (1/2:ℝ)*(∫ x, sharp9A 0 x) := by
  simpa [sharp9B,sharp9A] using triad_integral_x_sq_Phi

theorem sharp9_a1 : (∫ x, sharp9A 1 x) = 0 := by
  have h := sharp9_zero (sharp9A_integrable 0)
    (g := fun x => (-3:ℝ)*sharp9A 1 x) ((sharp9A_integrable 1).const_mul (-3)) (by
      intro t
      unfold sharp9A
      simp only [pow_zero,one_mul,pow_one]
      convert (standardPDF_deriv t).pow 3 using 1
      norm_num
      ring)
  rw [integral_mul_left] at h
  linarith only [h]

theorem sharp9_a2 : (∫ x, sharp9A 2 x) = (1/3:ℝ)*(∫ x, sharp9A 0 x) := by
  have h := sharp9_zero (sharp9A_integrable 1)
    (g := fun x => sharp9A 0 x - 3*sharp9A 2 x)
    ((sharp9A_integrable 0).sub ((sharp9A_integrable 2).const_mul 3)) (by
      intro t
      unfold sharp9A
      simp only [pow_one]
      convert (hasDerivAt_id' t).mul ((standardPDF_deriv t).pow 3) using 1
      norm_num
      ring)
  rw [integral_sub (sharp9A_integrable 0) ((sharp9A_integrable 2).const_mul 3),
    integral_mul_left] at h
  linarith only [h]

theorem sharp9_b_rec (k : ℕ) :
    (∫ x, sharp9B (k+2) x) = ((k:ℝ)+1)/2*(∫ x, sharp9B k x) +
      (1/2:ℝ)*(∫ x, sharp9A (k+1) x) := by
  have ha := (sharp9B_integrable k).const_mul ((k:ℝ)+1)
  have hb := (sharp9B_integrable (k+2)).const_mul 2
  have h := sharp9_zero (sharp9B_integrable (k+1))
    (g := fun x => ((k:ℝ)+1)*sharp9B k x - 2*sharp9B (k+2) x + sharp9A (k+1) x)
    ((ha.sub' hb).add (sharp9A_integrable _)) (by
      intro t
      unfold sharp9B sharp9A
      convert (((hasDerivAt_id' t).pow (k+1)).mul (triad_pdf_sq_deriv t)).mul
        (gaussianPhi_deriv t) using 1
      simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
      ring)
  rw [integral_add (ha.sub' hb) (sharp9A_integrable _),integral_sub ha hb,
    integral_mul_left,integral_mul_left] at h
  linarith only [h]

theorem sharp9_x : (∫ x, sharp9X x) = -(1/4:ℝ)*(∫ x, sharp9K x) := by
  have h := sharp9_zero sharp9W_integrable
    (g := fun x => (-4:ℝ)*sharp9X x - sharp9K x)
    ((sharp9X_integrable.const_mul (-4)).sub sharp9K_integrable) (by
      intro t
      unfold sharp9K sharp9X sharp9W sharp9A
      simp only [pow_zero,one_mul]
      convert ((standardPDF_deriv t).pow 3).mul (gaussianOmega_deriv t) using 1
      norm_num
      ring)
  rw [integral_sub (sharp9X_integrable.const_mul (-4)) sharp9K_integrable,
    integral_mul_left] at h
  linarith only [h]

end Selection
