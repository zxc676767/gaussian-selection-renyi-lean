import Run18RaceTangent

noncomputable section
open Real MeasureTheory ProbabilityTheory Set
namespace Selection

variable {n : ℕ} [NeZero n] {i : Fin n} {r : Fin n → Fin n}

def race18Event (i : Fin n) (r : Fin n → Fin n) (a : Fin n → ℝ) (v : ℝ) :=
  (fun x : Fin n → ℝ => x i) ⁻¹' Iio (-v) ∩
    mix18Top r a ⁻¹' Ici (v+value18A i a)

theorem race18_meas (i : Fin n) (r : Fin n → Fin n) (a : Fin n → ℝ) (v : ℝ) :
    MeasurableSet (race18Event i r a v) :=
  ((measurable_pi_apply i) measurableSet_Iio).inter ((rare18_meas r a) measurableSet_Ici)

theorem Rare18Erase.event (s : Rare18Erase i r) (hn : 1 < n) (a : Fin n → ℝ) (v : ℝ) :
    gaussianPhi (-v)*(1-(gaussianPhi v)^(n-1)) ≤
      (gaussianSpace n (race18Event i r a v)).toReal := by
  have ht := (s.cdf a (v+value18A i a)).trans (race18_product hn i a v)
  rw [race18Event,(s.indep a).measure_inter_preimage_eq_mul _ _ measurableSet_Iio
    measurableSet_Ici,ENNReal.toReal_mul,←Measure.map_apply (measurable_pi_apply i)
    measurableSet_Iio,canonical_map]
  have he : mix18Top r a ⁻¹' Ici (v+value18A i a) =
      (mix18Top r a ⁻¹' Iio (v+value18A i a))ᶜ := by
    rw [←preimage_compl,compl_Iio]
  rw [he,measure_compl ((rare18_meas r a) measurableSet_Iio) (measure_ne_top _ _),
    ENNReal.toReal_sub_of_le (measure_mono (subset_univ _)) (measure_ne_top _ _),measure_univ]
  change gaussianPhi (-v)*(1-(gaussianPhi v)^(n-1)) ≤ gaussianPhi (-v)*
    (1-(gaussianSpace n (mix18Top r a ⁻¹' Iio (v+value18A i a))).toReal)
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left ht 1) (gaussianPhi_pos _).le

end Selection
