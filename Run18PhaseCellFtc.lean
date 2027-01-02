import Run18RootMassIntegral
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! Integration of the negative derivative of a C¹ function given any representative on the open interval. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F g : ℝ → ℝ} {a b c x : ℝ}

open MeasureTheory

theorem phasecell18_ftc (hab : a < b) (hf : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 F t)
    (he : ∀ t ∈ Ioo a b, HasDerivAt F (-(g t)) t) :
    rootmass18On g a b (F a - F b) := by
  have hc : ContinuousOn (deriv F) (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    intro t ht
    have hd := ((hf t ht).fderiv_right (m := 0) (by simp)).continuousAt
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.continuousAt.comp hd).continuousWithinAt
  have hi := hc.intervalIntegrable (μ := volume)
  apply rootmass18_congr (f := fun t => -deriv F t) hab.le
  · intro t ht
    change -deriv F t = g t
    rw [(he t ht).deriv,neg_neg]
  refine ⟨hi.neg,?_⟩
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_deriv_eq_sub _ hi,neg_sub]
  rw [uIcc_of_le hab.le]
  exact fun t ht => (hf t ht).differentiableAt (by exact le_rfl)

end Selection
