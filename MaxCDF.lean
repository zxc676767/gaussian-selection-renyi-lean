import ScoreIntegralDensity
import NormalLogTail

/-! Distribution of the maximum on the exact positive support.
No coordinate outside this face enters the product. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace Selection
variable {n : ℕ} {p : Fin n → ℝ}

def supportMax (hp : Law p) (v x : Fin n → ℝ) : ℝ :=
  (positiveSupport p).sup' (Finset.card_pos.mp (support_pos hp)) (fun j => x j + v j)

theorem supportMax_meas (hp : Law p) (v : Fin n → ℝ) : Measurable (supportMax hp v) := by
  let F : Fin n → (Fin n → ℝ) → ℝ := fun j x => x j + v j
  have hS := Finset.card_pos.mp (support_pos hp)
  have h : Measurable ((positiveSupport p).sup' hS F) :=
    Finset.measurable_sup' hS (f := F)
      (fun i _ => (measurable_pi_apply i).add measurable_const)
  have he : (positiveSupport p).sup' hS F = supportMax hp v :=
    funext fun x => Finset.sup'_apply hS F x
  exact he ▸ h

theorem supportMax_lt (hp : Law p) (v x : Fin n → ℝ) (t : ℝ) :
    supportMax hp v x < t ↔ ∀ j ∈ positiveSupport p, x j < t - v j := by
  simp only [supportMax, Finset.sup'_lt_iff, lt_sub_iff_add_lt]

theorem supportMax_cdf (hp : Law p) (v : Fin n → ℝ) (t : ℝ) :
    (gaussianSpace n {x | supportMax hp v x < t}).toReal = gaussianK p v t := by
  have he : {x | supportMax hp v x < t} =
      ⋂ j ∈ positiveSupport p, (fun x : Fin n → ℝ => x j) ⁻¹' Iio (t - v j) := by
    ext x
    simp only [Set.mem_setOf_eq, supportMax_lt, mem_iInter, mem_preimage, mem_Iio]
  rw [he, canonical_rectangle n (positiveSupport p) (fun j => Iio (t - v j)),
    ENNReal.toReal_prod]
  rfl

end Selection
