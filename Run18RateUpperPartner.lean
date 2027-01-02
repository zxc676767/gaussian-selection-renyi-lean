import Run18PeakSlopeGap
import Run18LimitPeakSufficient
import Run18PeakPinBase

/-! At the nondegenerate upper threshold the flat coordinate is below one and a distinct split vector is also optimal in the limiting problem. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {c : ℕ} {v : Fin (c+1) → ℝ}

theorem rateupper18_small (hc : 1 < c) :
    splitgain18Threshold c / ((c:ℝ)+1) < 1 := by
  have h1 : 1 < (c:ℝ) := by exact_mod_cast hc
  exact (div_lt_one (by positivity)).mpr (splitgain18_location h1).2

theorem rateupper18_partner (hc : 1 < c) :
    ∃ v ∈ limitpeak18Maxima c (splitgain18Threshold c),
      v ≠ limitpeak18Equal c (splitgain18Threshold c) := by
  have hp := peakpin18_positive hc.le
  refine ⟨_,limitpeak18_large hc.le hp le_rfl 0,?_⟩
  intro he
  have he' := congrFun he 0
  simp only [limitpeak18Split,ite_true,limitpeak18Equal] at he'
  exact not_le_of_gt (peakslope18_big hc (le_refl (splitgain18Threshold c)))
    (he'.trans_le (rateupper18_small hc).le)

end Selection
