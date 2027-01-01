import Run18BinaryContract
import GaussianTies

/-! Identification of the transported law on the actual normal space. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Set Finset
namespace Selection

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem bin18_cdf_strict (a : ι → ℝ) : StrictMono (bin18CDF a) := by
  intro x y h
  exact prod_lt_prod_of_nonempty (fun _ _ => gaussianPhi_pos _)
    (fun _ _ => gaussianPhi_strict (add_lt_add_right h _)) univ_nonempty

theorem bin18_distribution (a : ι → ℝ) (t : ℝ) :
    (gaussianReal 0 1 {x | bin18Q a x < t}).toReal = ∏ i, gaussianPhi (t+a i) := by
  obtain ⟨v,hv⟩ := bin18_inverse (bin18_product (fun i => t+a i))
  have he : bin18Q a v = t := (bin18_cdf_strict a).injective ((bin18_eval a v).trans hv)
  have hs : {x | bin18Q a x < t} = Iio v := by
    ext x
    rw [mem_setOf_eq,Set.mem_Iio,←he,(bin18_increase a).lt_iff_lt]
  rw [hs]
  exact hv

theorem bin18_mean :
    Integrable (fun x : ℝ => x) (gaussianReal 0 1) ∧
      (∫ x : ℝ, x ∂gaussianReal 0 1) = 0 := by
  have he : (gaussianReal 0 1).map (fun x => x) = gaussianReal 0 1 := Measure.map_id
  exact ⟨gaussianIntegrable he,gaussianMean he⟩

theorem bin18_tails (z : ℝ) :
    0 < gaussianReal 0 1 (Ioi z) ∧ 0 < gaussianReal 0 1 (Iio z) := by
  constructor
  · by_contra! h
    have ht := nonpos_iff_eq_zero.mp h
    have hs : (Set.univ : Set ℝ) ⊆ Iio (z+1) ∪ Ioi z := by
      intro x _
      rw [mem_union,Set.mem_Iio,Set.mem_Ioi]
      rcases lt_or_ge x (z+1) with hh|hh
      · exact Or.inl hh
      exact Or.inr (by linarith only [hh])
    have hg := (measure_mono (μ := gaussianReal 0 1) hs).trans (measure_union_le _ _)
    rw [ht,add_zero,measure_univ] at hg
    have hv := ENNReal.toReal_mono (measure_ne_top _ _) hg
    rw [ENNReal.one_toReal] at hv
    exact (gaussianPhi_lt_one (z+1)).not_le hv
  by_contra! h
  have ht := nonpos_iff_eq_zero.mp h
  have hh := gaussianPhi_pos z
  rw [gaussianPhi,ht,ENNReal.zero_toReal] at hh
  exact lt_irrefl _ hh

end Selection
