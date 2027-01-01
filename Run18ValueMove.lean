import Run18ValueChord
import Run18ValueSandwich

/-! Explicit movement of the second-order center. -/
noncomputable section
open Real Set ProbabilityTheory
namespace Selection

def value18B (r : ℝ) := bin18G r/r + bin18G r/(1-r)

variable {r b d k : ℝ}

theorem value18_sign (hr : r ∈ Ioo (0:ℝ) 1) : 0 < bin18G r := by
  obtain ⟨v,rfl⟩ := bin18_inverse hr
  rw [bin18_profile]
  exact gaussianPDFReal_pos 0 1 _ one_ne_zero

theorem value18_move (hk : 1 ≤ k) (hr : r ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1)
    (hh : 0 ≤ r-b) (hd : r-b ≤ d) :
    |value18Main k b - value18Main k r| ≤ d*(k + value18B r) := by
  have hg := value18_sign hr
  have hu := div_pos hg hr.1
  have hv := div_pos hg (sub_pos.mpr hr.2)
  have hp := zero_lt_one.trans_le hk
  have hB := add_pos hu hv
  obtain ⟨hl,hs⟩ := value18_chord hb hr (sub_nonneg.mp hh)
  have hx : 0 ≤ value18L k := sqrt_nonneg _
  have hy := (value18_diff hk).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hd (add_pos hp hB).le)
  unfold value18Main value18B
  rw [abs_le]
  constructor
  · linarith only [hl,mul_nonneg hh hx,mul_nonneg hh hp.le,mul_nonneg hh hv.le]
  linarith only [hs,mul_nonneg hh hy,mul_nonneg hh hu.le]

end Selection
