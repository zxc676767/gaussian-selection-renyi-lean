import Canonical
import Mathlib.MeasureTheory.Integral.Pi

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open MeasureTheory ProbabilityTheory

abbrev Triad11Vec := Fin 3 → ℝ

def triad11Density (x : Triad11Vec) : ℝ := ∏ i, gaussianPDFReal 0 1 (x i)

theorem triad11_density_pos (x : Triad11Vec) : 0 ≤ triad11Density x :=
  Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

theorem triad11_density_cont : Continuous triad11Density := by
  have h : Continuous (gaussianPDFReal 0 1) := by
    rw [gaussianPDFReal_def]
    fun_prop
  exact continuous_finset_prod _ fun i _ => h.comp (continuous_apply i)

theorem triad11_density_int : Integrable triad11Density :=
  Integrable.fintype_prod (f := fun _ : Fin 3 => gaussianPDFReal 0 1)
    (fun _ => integrable_gaussianPDFReal 0 1)

theorem triad11_density_law :
    gaussianSpace 3 = volume.withDensity (fun x => ENNReal.ofReal (triad11Density x)) := by
  unfold gaussianSpace
  apply Measure.pi_eq
  intro s hs
  have hp : MeasurableSet (Set.pi univ s) := MeasurableSet.pi (Set.countable_univ)
    (fun i _ => hs i)
  have he : (Set.pi univ s).indicator triad11Density = fun x =>
      ∏ i, (s i).indicator (gaussianPDFReal 0 1) (x i) := by
    funext x
    by_cases h : x ∈ Set.pi univ s
    · rw [Set.indicator_of_mem h]
      exact Finset.prod_congr rfl fun i _ =>
        (Set.indicator_of_mem (h i (mem_univ i)) _).symm
    rw [Set.indicator_of_not_mem h]
    simp only [Set.mem_univ_pi] at h
    push_neg at h
    obtain ⟨i,hi⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_not_mem hi _)).symm
  rw [withDensity_apply _ hp,← ofReal_integral_eq_lintegral_ofReal
    triad11_density_int.integrableOn (ae_of_all _ triad11_density_pos),← integral_indicator hp,he,
    integral_fintype_prod_eq_prod (Fin 3) (fun i => (s i).indicator (gaussianPDFReal 0 1))]
  rw [ENNReal.ofReal_prod_of_nonneg]
  · apply Finset.prod_congr rfl
    intro i _
    rw [integral_indicator (hs i),gaussianReal_apply_eq_integral 0 one_ne_zero]
  intro i _
  rw [integral_indicator (hs i)]
  exact integral_nonneg (gaussianPDFReal_nonneg _ _)

end Selection
