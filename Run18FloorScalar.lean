import Run18FloorPower
import Run18BarrierTail

noncomputable section
open Real Set
namespace Selection

variable {x b t u : ℝ} {m : ℕ}

theorem floor18_u_pos (hm : 1 < m) (hb : 0 < b) : 0 < floor18U m b :=
  mul_pos (mul_pos (by norm_num) hb) (log_pos (by exact_mod_cast hm))

theorem floor18_sqrt (m : ℕ) (hb : 0 < b) :
    √b * barrier18K m = √(floor18U m b) := by
  rw [barrier18K,←Real.sqrt_mul hb.le,floor18U,show b*(2*log m) = 2*b*log m by ring]

theorem floor18_scalar (hu : 0 < u)
    (he : 0 ≤ floor18A t - (1-x)*floor18A u ∧
      floor18A t - (1-x)*floor18A u ≤ b*log 2) :
    (floor18A t-b*log 2)*floor18F u ≤ (1-x)*√u ∧
      (1-x)*√u ≤ floor18A t*floor18F u := by
  have ha := floor18_a_pos hu
  have hf : 0 ≤ floor18F u := div_nonneg (sqrt_nonneg _) ha.le
  have hi : (1-x)*√u = ((1-x)*floor18A u)*floor18F u := by
    rw [floor18F,mul_assoc,mul_div_cancel₀ _ ha.ne']
  rw [hi]
  exact ⟨mul_le_mul_of_nonneg_right (by linarith only [he.2]) hf,
    mul_le_mul_of_nonneg_right (by linarith only [he.1]) hf⟩

end Selection
