import Rank8Density
import Rank8Transport

noncomputable section
open MeasureTheory ProbabilityTheory Set Finset
namespace Selection
variable {n m : ℕ} {p : Fin n → ℝ} {q : Fin m → ℝ} {α h : ℝ}

open scoped NNReal

theorem rank_expectation (hn : 0 < n) :
    rankMean n =
      ∫ x, millsL (supportMax (nearUniform_law hn) 0 x) ∂gaussianSpace n := by
  let u := nearUniform n
  have hu := nearUniform_law hn
  let D := nearDensity u 0 0
  let b := supportMax hu 0
  have hb : Measurable b := supportMax_meas hu 0
  have hc : Measurable D := by
    have hd : D = fun t => n * gaussianPhi t ^ (n-1) * gaussianPDFReal 0 1 t :=
      funext (rank_multiplicity hn)
    rw [hd]
    have hf : Continuous gaussianPhi :=
      continuous_iff_continuousAt.mpr fun t => (gaussianPhi_deriv t).continuousAt
    exact (measurable_const.mul (hf.pow _).measurable).mul (measurable_gaussianPDFReal _ _)
  let g := fun t => (D t).toNNReal
  have hg : Measurable g := hc.real_toNNReal
  let μ := volume.withDensity (fun t => g t)
  have hg' (f : ℝ → ℝ) : (∫ t, f t ∂μ) = ∫ t, D t * f t := by
    unfold μ
    rw [integral_withDensity_eq_integral_smul hg]
    apply integral_congr_ae
    filter_upwards with t
    have hp : 0 ≤ D t :=
      (div_pos (mul_pos (long_K_pos _ _ _) (gaussianOmega_pos _)) (gaussianJ_pos hu _ _)).le
    simp only [NNReal.smul_def,smul_eq_mul,g,Real.coe_toNNReal _ hp]
  have hμ (s : Set ℝ) (hs : MeasurableSet s) : (μ s).toReal = ∫ t in s, D t := by
    have he := hg' (s.indicator (fun _ => 1))
    have hv : (fun t => D t * s.indicator (fun _ => 1) t) = s.indicator D := by
      funext t
      by_cases h : t ∈ s <;> simp [h]
    rw [hv,integral_indicator_const _ hs,smul_eq_mul,mul_one,integral_indicator hs] at he
    exact he
  have h1 := hμ univ MeasurableSet.univ
  rw [setIntegral_univ,show (∫ t, D t) = 1 from (near_mass hu 0 0).2] at h1
  haveI : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr (fun he => by
    rw [he] at h1
    norm_num at h1)⟩
  have heq : (gaussianSpace n).map b = μ := by
    apply ext_of_generate_finite _ (borel_eq_generateFrom_Iio (α := ℝ)) isPiSystem_Iio
    · rintro _ ⟨t,rfl⟩
      rw [Measure.map_apply hb measurableSet_Iio]
      apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      rw [hμ _ measurableSet_Iio]
      exact (supportMax_cdf hu 0 t).trans ((rank_K hn t).trans (rank_primitive hn t).symm)
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    rw [Measure.map_apply hb MeasurableSet.univ,Set.preimage_univ,measure_univ,h1]
    norm_num
  have hl : Continuous millsL := by
    exact continuous_iff_continuousAt.mpr (fun t => (millsL_deriv t).continuousAt)
  change rankMean n = ∫ x, millsL (b x) ∂gaussianSpace n
  rw [← integral_map hb.aemeasurable hl.measurable.aestronglyMeasurable,heq,hg']
  exact (near_first hu 0 0).2.symm

end Selection
