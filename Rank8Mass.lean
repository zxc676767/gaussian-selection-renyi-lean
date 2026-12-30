import Rank8Cut
import LongRatio

noncomputable section
open MeasureTheory ProbabilityTheory Set Real
namespace Selection
variable {n : ℕ} [NeZero n] {p v : Fin n → ℝ} {α h u : ℝ}

theorem rank_mass_floor {i : Fin n} (hi : 0 < p i)
    (hh : ∀ j, 0 < p j → -u ≤ v i - v j) :
    1/2 * gaussianPhi (-u) ^ ((positiveSupport p).card - 1) ≤ gaussianJ p v (v i) := by
  let μ := gaussianReal 0 1
  let s := (positiveSupport p).erase i
  let f := fun t : ℝ => ∏ j ∈ s, gaussianPhi (t + v i - v j)
  let b := gaussianPhi (-u) ^ ((positiveSupport p).card - 1)
  have hμ : (μ (Ici (0:ℝ))).toReal = 1/2 := by
    have h : (μ (Iio (0:ℝ))).toReal = 1/2 := long_phi_zero
    have hu := measure_add_measure_compl (μ := μ) (measurableSet_Iio (a := (0:ℝ)))
    rw [compl_Iio,measure_univ] at hu
    have hu' := congrArg ENNReal.toReal hu
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),h] at hu'
    norm_num at hu'
    linarith
  have hf (t : ℝ) : 0 ≤ f t :=
    Finset.prod_nonneg (fun _ _ => (gaussianPhi_pos _).le)
  have hcont : Continuous f := by
    apply continuous_finset_prod
    intro j _
    exact (continuous_iff_continuousAt.mpr (fun x => (gaussianPhi_deriv x).continuousAt)).comp
      ((continuous_id.add continuous_const).sub continuous_const)
  have hint : Integrable f μ := by
    apply (integrable_const (μ := μ) (1:ℝ)).mono' hcont.aestronglyMeasurable
    filter_upwards with t
    rw [Real.norm_eq_abs,abs_of_nonneg (hf t)]
    exact Finset.prod_le_one (fun _ _ => (gaussianPhi_pos _).le) (fun _ _ => gaussianPhi_le_one _)
  have hd (t : ℝ) : (Ici (0:ℝ)).indicator (fun _ => b) t ≤ f t := by
    by_cases ht : t ∈ Ici (0:ℝ)
    · rw [indicator_of_mem ht]
      have hb : b = ∏ _j ∈ s, gaussianPhi (-u) := by
        rw [Finset.prod_const,Finset.card_erase_of_mem (mem_positiveSupport.mpr hi)]
      rw [hb]
      apply Finset.prod_le_prod (fun _ _ => (gaussianPhi_pos _).le)
      intro j hj
      apply gaussianPhi_mono
      linarith only [mem_Ici.mp ht,hh j (mem_positiveSupport.mp (Finset.mem_erase.mp hj).2)]
    rw [indicator_of_not_mem ht]
    exact hf t
  have he := integral_mono ((integrable_const b).indicator measurableSet_Ici) hint hd
  rw [integral_indicator_const b measurableSet_Ici,smul_eq_mul,hμ] at he
  rw [← pickMass_gaussianJ hi v,pickMass_gaussian_integral hi]
  exact he

end Selection
