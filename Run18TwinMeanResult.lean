import Run18TwinMeanPoint
import Run18TwinWeightResult

/-! An integral formula for every real-valued jump statistic. Integrability follows from equality almost everywhere with a finite step function. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {x y a b : ℝ} {i j r : ℕ} {s : Set ℝ}
variable {right : Bool} [NeZero n]
variable {g : ℝ → ℕ → ℕ → ℝ}

theorem twinmean18_ae (ha : 1 < α) (g : ℝ → ℕ → ℕ → ℝ) :
    (Ioo 0 (log n)).indicator (twinmean18F n α g) =ᵐ[volume]
      (fun h => ∑ u ∈ (twinjump18_finite (n:=n) ha).toFinset, twinweight18Piece n α g u h) := by
  have he : ∀ᵐ h : ℝ, h ∉ twincells18E n α := by
    simpa only [ae_iff,not_not,setOf_mem_eq] using
      (twincells18_finite (n:=n) ha).countable.measure_zero volume
  filter_upwards [he] with h hr
  by_cases hh : h ∈ Ioo 0 (log n)
  · have hn : h ∉ twinjump18E n α := fun ht => ht.2
      ((twinjump18_off ha hh hr false).trans (twinjump18_off ha hh hr true).symm)
    obtain ⟨H,hx⟩ := twingap18_prev ha hh hn
    rw [indicator_of_mem hh,twinmean18_point ha H hx hr,twinweight18_result ha H hx]
  rw [indicator_of_not_mem hh,twinweight18_outside ha hh]

theorem twinmean18_integrable (ha : 1 < α) (g : ℝ → ℕ → ℕ → ℝ) :
    IntegrableOn (twinmean18F n α g) (Ioo 0 (log n)) := by
  apply (integrable_indicator_iff measurableSet_Ioo).mp
  apply Integrable.congr _ (twinmean18_ae ha g).symm
  exact integrable_finset_sum _ fun u _ => twinweight18_integrable n α g u

theorem twinmean18_result (ha : 1 < α) (g : ℝ → ℕ → ℕ → ℝ) :
    (∫ h in Ioo 0 (log n), twinmean18F n α g h) =
      ∑ u ∈ (twinjump18_finite (n:=n) ha).toFinset,
        g u (twinjump18J false n α u) (twinjump18J true n α u) := by
  rw [← integral_indicator measurableSet_Ioo,integral_congr_ae (twinmean18_ae ha g),
    twinweight18_sum ha]

end Selection
