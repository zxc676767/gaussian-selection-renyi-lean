import ScoreIntegralDensity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Global positivity and finiteness for the common Gaussian score. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Real Filter
namespace Selection
variable {n : ℕ} {p : Fin n → ℝ}

theorem gaussianPhi_mono : Monotone gaussianPhi :=
  fun _ _ h => ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Iio_subset_Iio h))

theorem gaussianPhi_le_one (x : ℝ) : gaussianPhi x ≤ 1 := by
  have h := ENNReal.toReal_mono (measure_ne_top (gaussianReal 0 1) univ)
    (measure_mono (subset_univ (Iio x)))
  simpa [gaussianPhi] using h

theorem gaussianPhi_density (x : ℝ) :
    gaussianPhi x = ∫ u in Iio x, gaussianPDFReal 0 1 u := by
  unfold gaussianPhi
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero]
  exact ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))

theorem gaussianPhi_exp_bound (x : ℝ) : gaussianPhi x ≤ exp (2*x + 2) := by
  have hf := integrable_gaussianPDFReal (-2) 1
  have hi := hf.const_mul (exp (2*x+2))
  rw [gaussianPhi_density]
  calc
    _ ≤ ∫ u in Iio x, exp (2*x+2) * gaussianPDFReal (-2) 1 u := by
      apply setIntegral_mono_on (integrable_gaussianPDFReal _ _).integrableOn
        hi.integrableOn measurableSet_Iio
      intro u hu
      calc
        _ = exp (2*u+2) * gaussianPDFReal (-2) 1 u := by
          simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
          rw [mul_left_comm (exp _), ← Real.exp_add]
          ring_nf
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by
          change u < x at hu
          linarith)) (gaussianPDFReal_nonneg _ _ _)
    _ ≤ ∫ u, exp (2*x+2) * gaussianPDFReal (-2) 1 u :=
      setIntegral_le_integral hi (ae_of_all _ fun u => mul_nonneg (exp_pos _).le
        (gaussianPDFReal_nonneg _ _ _))
    _ = _ := by rw [integral_mul_left, integral_gaussianPDFReal_eq_one (-2) one_ne_zero, mul_one]


theorem gaussianOmega_left {x : ℝ} (hx : x ≤ 0) :
    gaussianOmega x ≤ exp (1/2 - x) := by
  have hf := integrable_gaussianPDFReal 0 1
  have hi := hf.const_mul (exp (1/2 - x))
  rw [gaussianOmega, div_le_iff₀ (gaussianPhi_pos x), gaussianPhi_density, ← integral_mul_left]
  calc
    _ = ∫ _ in Ico (x-1) x, gaussianPDFReal 0 1 x := by
      rw [setIntegral_const, Real.volume_Ico, show x - (x-1) = 1 by ring]
      simp
    _ ≤ ∫ u in Ico (x-1) x, exp (1/2-x) * gaussianPDFReal 0 1 u := by
      apply setIntegral_mono_on (integrableOn_const.mpr (.inr (by
        rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top))) hi.integrableOn measurableSet_Ico
      intro u hu
      simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
      rw [mul_left_comm (exp _), ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hu.1) (show 0 ≤ 1-x-u by linarith [hu.2])]
    _ ≤ _ := by
      exact setIntegral_mono_set hi.integrableOn
        (ae_of_all _ fun u => mul_nonneg (exp_pos _).le (gaussianPDFReal_nonneg _ _ _))
        (ae_of_all _ fun _ hu => hu.2)

theorem gaussianK_le {i : Fin n} (hi : 0 < p i) (c : Fin n → ℝ) (t : ℝ) :
    gaussianK p c t ≤ gaussianPhi (t - c i) := by
  unfold gaussianK
  rw [← Finset.mul_prod_erase _ _ (mem_positiveSupport.mpr hi)]
  exact mul_le_of_le_one_right (gaussianPhi_pos _).le
    (Finset.prod_le_one (fun _ _ => (gaussianPhi_pos _).le) (fun _ _ => gaussianPhi_le_one _))

theorem gaussianJ_kernel_pos (p c : Fin n → ℝ) (y t : ℝ) :
    0 < gaussianK p c t * gaussianOmega (t-y) :=
  mul_pos (Finset.prod_pos (fun _ _ => gaussianPhi_pos _))
    (div_pos (gaussianPDFReal_pos _ _ _ one_ne_zero) (gaussianPhi_pos _))


theorem gaussianJ_kernel_integrable (hp : Law p) (c : Fin n → ℝ) (y : ℝ) :
    Integrable (fun t => gaussianK p c t * gaussianOmega (t-y)) := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (support_pos hp)
  have hip := mem_positiveSupport.mp hi
  have hK : Measurable (gaussianK p c) := Finset.measurable_prod
    (f := fun j t => gaussianPhi (t - c j)) _
    (fun _ _ => gaussianPhi_mono.measurable.comp (measurable_id.sub measurable_const))
  have hω : Measurable gaussianOmega :=
    (measurable_gaussianPDFReal _ _).div gaussianPhi_mono.measurable
  have hF : Measurable (fun t => gaussianK p c t * gaussianOmega (t-y)) :=
    hK.mul (hω.comp (measurable_id.sub measurable_const))
  have hleft : IntegrableOn (fun t => gaussianK p c t * gaussianOmega (t-y)) (Iic y) := by
    apply Integrable.mono' ((integrableOn_exp_Iic y).const_mul (exp (5/2 - 2*c i + y)))
      hF.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    rw [Real.norm_eq_abs, abs_of_pos (gaussianJ_kernel_pos p c y t)]
    have h1 := (gaussianK_le hip c t).trans (gaussianPhi_exp_bound _)
    have h2 := gaussianOmega_left (sub_nonpos.mpr ht)
    have h3 := div_pos (gaussianPDFReal_pos 0 1 (t-y) one_ne_zero) (gaussianPhi_pos (t-y))
    apply (mul_le_mul h1 h2 h3.le (exp_pos _).le).trans
    rw [← Real.exp_add, ← Real.exp_add]
    exact le_of_eq (congrArg exp (by ring))
  have hright : IntegrableOn (fun t => gaussianK p c t * gaussianOmega (t-y)) (Ici y) := by
    have hg : Integrable (fun t => gaussianPDFReal y 1 t / gaussianPhi 0) :=
      (integrable_gaussianPDFReal _ _).div_const _
    apply Integrable.mono' hg.integrableOn hF.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    rw [Real.norm_eq_abs, abs_of_pos (gaussianJ_kernel_pos p c y t)]
    have h1 := (gaussianK_le hip c t).trans (gaussianPhi_le_one _)
    have h3 := div_pos (gaussianPDFReal_pos 0 1 (t-y) one_ne_zero) (gaussianPhi_pos (t-y))
    apply (mul_le_of_le_one_left h3.le h1).trans
    rw [gaussianPDFReal_sub, zero_add]
    exact div_le_div_of_nonneg_left (gaussianPDFReal_nonneg _ _ _) (gaussianPhi_pos _)
      (gaussianPhi_mono (sub_nonneg.mpr ht))
  have h := hleft.union hright
  rwa [Iic_union_Ici, integrableOn_univ] at h

theorem gaussianJ_pos (hp : Law p) (c : Fin n → ℝ) (y : ℝ) : 0 < gaussianJ p c y := by
  have h := gaussianJ_kernel_pos p c y
  apply lt_of_le_of_ne (integral_nonneg fun t => (h t).le)
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg (fun t => (h t).le)
    (gaussianJ_kernel_integrable hp c y)).mp he.symm
  obtain ⟨t, ht⟩ := hz.exists
  exact (h t).ne' ht

end Selection
