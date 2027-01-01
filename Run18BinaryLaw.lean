import Run18BinaryNormal
import Canonical

/-! Realization by the shifted maximum on the finite Gaussian product. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace Selection

theorem bin18_identify {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ t : ℝ, (μ (Iio t)).toReal = (ν (Iio t)).toReal) : μ = ν := by
  apply Measure.ext_of_Ici
  intro t
  have he := congrArg ENNReal.ofReal (h t)
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_toReal (measure_ne_top _ _)] at he
  rw [← compl_Iio,measure_compl measurableSet_Iio (measure_ne_top _ _),
    measure_compl measurableSet_Iio (measure_ne_top _ _),he,measure_univ,measure_univ]

variable {n : ℕ} [NeZero n]

def bin18Max (a x : Fin n → ℝ) := topValue (fun i => x i + a i)

theorem bin18_max_int (a : Fin n → ℝ) : Integrable (bin18Max a) (gaussianSpace n) :=
  topIntegrable (canonical_scores n).1 a

theorem bin18_max_distribution (a : Fin n → ℝ) (t : ℝ) :
    (gaussianSpace n {x | bin18Max a x < t}).toReal = ∏ i, gaussianPhi (t + (-a) i) := by
  have he : {x | bin18Max a x < t} =
      ⋂ i ∈ Finset.univ, (fun x : Fin n → ℝ => x i) ⁻¹' Iio (t-a i) := by
    ext x
    simp [bin18Max,topValue,Finset.sup'_lt_iff,lt_sub_iff_add_lt]
  rw [he,canonical_rectangle n Finset.univ (fun i => Iio (t-a i)),ENNReal.toReal_prod]
  simp [gaussianPhi,sub_eq_add_neg]

theorem bin18_law (a : Fin n → ℝ) :
    (gaussianSpace n).map (bin18Max a) = (gaussianReal 0 1).map (bin18Q (-a)) := by
  have hm := (bin18_max_int a).aestronglyMeasurable.aemeasurable
  have hq := (bin18_increase (-a)).monotone.measurable.aemeasurable (μ := gaussianReal 0 1)
  letI := isProbabilityMeasure_map hm
  letI := isProbabilityMeasure_map hq
  apply bin18_identify
  intro t
  rw [Measure.map_apply_of_aemeasurable hm measurableSet_Iio,
    Measure.map_apply_of_aemeasurable hq measurableSet_Iio]
  exact (bin18_max_distribution a t).trans (bin18_distribution (-a) t).symm

end Selection
