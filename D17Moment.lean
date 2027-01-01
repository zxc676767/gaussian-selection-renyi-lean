import Cap10Base
import Mid15Closed
import D16Kernel

noncomputable section
open Set Real MeasureTheory ProbabilityTheory
namespace Selection

def d17Weight (t : ℝ) := gaussianPDFReal 0 1 t * millsL t
def d17g (a b : ℝ) := ∫ t, d17Weight t * gaussianPhi (t+a) * gaussianPhi (t+b)

theorem d17_integrable {f : ℝ → ℝ} (hf : Pg9 f) :
    Integrable (fun t => gaussianPDFReal 0 1 t * f t) := by
  have h := cap10_int (x := 0) le_rfl (p := fun _ => 1) monotone_const
    (fun _ => zero_le_one) ⟨1,by rintro _ ⟨t,rfl⟩; exact le_rfl⟩ hf
  simpa only [osc9Density,sub_zero,mul_one,mul_comm (gaussianOmega _),gaussianPhi_mul_omega] using h

theorem d17_weight_int : Integrable d17Weight := d17_integrable pg9_L

theorem d17_weight_nonneg (t : ℝ) : 0 ≤ d17Weight t :=
  mul_nonneg (gaussianPDFReal_nonneg _ _ _) (millsL_pos _).le

/-- The Mills score has unit second moment under the standard Gaussian. -/
theorem d17_second : (∫ t, gaussianPDFReal 0 1 t * (millsL t)^2) = 1 := by
  have hd (t : ℝ) : HasDerivAt d17Weight
      (gaussianPDFReal 0 1 t - gaussianPDFReal 0 1 t * (millsL t)^2) t := by
    convert (standardPDF_deriv t).mul (millsL_deriv t) using 1
    unfold millsV millsL
    ring
  have hi := integrable_gaussianPDFReal 0 1
  have hj := d17_integrable (pg9_L.pow 2)
  have he := integral_eq_zero_of_hasDerivAt_of_integrable hd (hi.sub hj) d17_weight_int
  rw [integral_sub hi hj,integral_gaussianPDFReal_eq_one 0 one_ne_zero] at he
  exact (sub_eq_zero.mp he).symm

theorem d17_mul_cdf {f : ℝ → ℝ} (hf : Integrable f) (a : ℝ) :
    Integrable (fun t => f t * gaussianPhi (t+a)) := by
  have hm : Monotone (fun t => gaussianPhi (t+a)) :=
    fun _ _ h => gaussianPhi_mono (add_le_add_right h a)
  have h := hf.bdd_mul hm.measurable.aestronglyMeasurable
    ⟨1, fun t => by rw [Real.norm_eq_abs,abs_of_pos (gaussianPhi_pos _)]; exact gaussianPhi_le_one _⟩
  simpa only [mul_comm (gaussianPhi _)] using h

theorem d17_g_int (a b : ℝ) :
    Integrable (fun t => d17Weight t * gaussianPhi (t+a) * gaussianPhi (t+b)) :=
  d17_mul_cdf (d17_mul_cdf d17_weight_int a) b

theorem d17_g_nonneg (a b : ℝ) : 0 ≤ d17g a b :=
  integral_nonneg (fun t => mul_nonneg
    (mul_nonneg (d17_weight_nonneg t) (gaussianPhi_pos _).le) (gaussianPhi_pos _).le)

theorem d17_quad {p q l c f : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) (hf : 0 ≤ f) :
    2*p*q*(f*l*c) - q^2*(f*c) ≤ p^2*(f*l^2) := by
  have h := mul_nonneg (mul_nonneg hf hc) (sq_nonneg (p*l-q))
  have hk := mul_nonneg (mul_nonneg hf (sub_nonneg.mpr hc')) (sq_nonneg (p*l))
  linarith only [h,hk]

set_option maxHeartbeats 700000 in
theorem d17_cauchy (a b : ℝ) : (d17g a b)^2 ≤ tri8Prob a b := by
  let p := tri8Mass a b
  let q := d17g a b
  have hq := (d17_g_int a b).const_mul (2*p*q)
  have hp := (d17_mul_cdf (d17_mul_cdf (integrable_gaussianPDFReal 0 1) a) b).const_mul (q^2)
  have hs := (d17_integrable (pg9_L.pow 2)).const_mul (p^2)
  have hh := integral_mono (hq.sub hp) hs (fun t => by
    have h := d17_quad (p := p) (q := q) (l := millsL t)
      (mul_nonneg (gaussianPhi_pos (t+a)).le (gaussianPhi_pos (t+b)).le)
      (mul_le_one₀ (gaussianPhi_le_one _) (gaussianPhi_pos _).le (gaussianPhi_le_one _))
      (gaussianPDFReal_nonneg 0 1 t)
    simpa only [Pi.sub_apply,d17Weight,mul_assoc] using h)
  simp only [Pi.sub_apply] at hh
  rw [integral_sub hq hp,integral_mul_left,integral_mul_left,integral_mul_left] at hh
  change 2*p*q*q - q^2*p ≤ p^2*(∫ t, gaussianPDFReal 0 1 t * (millsL t)^2) at hh
  rw [d17_second] at hh
  rw [←tri8_mass_eval]
  apply le_of_mul_le_mul_left _ (tri8_mass_pos a b)
  change p*q^2 ≤ p*p
  linarith only [hh]

end Selection