import ScoreIntegral

/-! Common-score representation J(y)=∫ K(t) ω(t-y) dt for every
positive label, with a single K for the entire positive support. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace Selection
variable {n : ℕ} {p : Fin n → ℝ}

theorem gaussianPhi_pos (x : ℝ) : 0 < gaussianPhi x := by
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro hz
  have he := gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero hz
  rw [Real.volume_Iio] at he
  exact ENNReal.top_ne_zero he

theorem integral_stdGaussian_density (f : ℝ → ℝ) :
    (∫ t, f t ∂gaussianReal 0 1) = ∫ t, gaussianPDFReal 0 1 t * f t := by
  let g : ℝ → ℝ≥0 := fun t => (gaussianPDFReal 0 1 t).toNNReal
  have hg : Measurable g := (measurable_gaussianPDFReal 0 1).real_toNNReal
  have eq : gaussianReal 0 1 = volume.withDensity (fun t => g t) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
    rfl
  rw [eq, integral_withDensity_eq_integral_smul hg]
  apply integral_congr_ae
  filter_upwards with t
  rw [NNReal.smul_def, smul_eq_mul]
  simp only [g, Real.coe_toNNReal _ (gaussianPDFReal_nonneg _ _ _)]

def gaussianOmega (x : ℝ) := gaussianPDFReal 0 1 x / gaussianPhi x

def gaussianK (p c : Fin n → ℝ) (t : ℝ) :=
  ∏ j ∈ positiveSupport p, gaussianPhi (t - c j)

def gaussianJ (p c : Fin n → ℝ) (y : ℝ) :=
  ∫ t, gaussianK p c t * gaussianOmega (t - y)

theorem gaussianK_mul_omega {i : Fin n} (hi : 0 < p i) (c : Fin n → ℝ) (t : ℝ) :
    gaussianK p c t * gaussianOmega (t - c i) =
      gaussianPDFReal 0 1 (t-c i) *
        ∏ j ∈ (positiveSupport p).erase i, gaussianPhi (t - c j) := by
  unfold gaussianK gaussianOmega
  rw [← Finset.mul_prod_erase _ _ (mem_positiveSupport.mpr hi)]
  have hp := gaussianPhi_pos (t - c i)
  field_simp
  ring

variable [NeZero n]

theorem pickMass_gaussianJ {i : Fin n} (hi : 0 < p i) (c : Fin n → ℝ) :
    pickMass (gaussianSpace n) (rule p (fun j x => x j) c) i = gaussianJ p c (c i) := by
  rw [pickMass_gaussian_integral hi c, integral_stdGaussian_density, gaussianJ]
  conv_lhs => rw [← integral_sub_right_eq_self _ (c i)]
  apply integral_congr_ae
  filter_upwards with t
  simpa only [sub_add_cancel] using (gaussianK_mul_omega hi c t).symm

theorem calibrated_gaussianJ {c : Fin n → ℝ}
    (h : pickMass (gaussianSpace n) (rule p (fun j x => x j) c) = p) :
    ∀ i, 0 < p i → p i = gaussianJ p c (c i) :=
  fun i hi => (congrFun h i).symm.trans (pickMass_gaussianJ hi c)

end Selection
