import Run18TerminalBase
import Run18AtlasReverse

/-! One explicit cutoff works simultaneously for every order away
from one. Only the order at the left endpoint enters the bound. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


def terminal18Cap (b : ℝ) := max 3 (atlas18K b)

variable {a b : ℝ} {n : ℕ}

theorem terminal18_cap (b : ℝ) : 3 ≤ terminal18Cap b := le_max_left _ _

theorem terminal18_antitone (hb : 0 < b) (ha : b ≤ a) :
    atlas18K a ≤ atlas18K b := by
  have hz := floor18_z_pos.trans dagger18_point.bounds.1
  have hv : atlas18V a ≤ atlas18V b :=
    sqrt_le_sqrt (div_le_div_of_nonneg_left hz.le hb ha)
  have hl : 0 ≤ atlas18V a := sqrt_nonneg _
  have hm : atlas18Size a ≤ atlas18Size b :=
    mul_le_mul (mul_le_mul_of_nonneg_right hv (sqrt_nonneg _))
      (exp_le_exp.mpr (div_le_div_of_nonneg_right (pow_le_pow_left₀ hl hv _) (by norm_num)))
      (exp_pos _).le (mul_nonneg (hl.trans hv) (sqrt_nonneg _))
  exact max_le_max le_rfl (Nat.floor_mono hm)

theorem terminal18_bound (hb : 0 < b) (ha : b ≤ a) :
    atlas18Base a ≤ terminal18Cap b := by
  obtain ⟨_,hx,hy⟩ := atlas18_bounds (hb.trans_le ha)
  exact hx.trans (hy.trans ((terminal18_antitone hb ha).trans (le_max_right _ _)))

theorem terminal18_reverse (s : Bool) (hb : 0 < b) (ha : b ≤ a)
    (hn : terminal18Cap b ≤ n) :
    Jump18Reversal s (n+1) (1+a) ↔ Jump18Reversal s (terminal18Cap b+1) (1+a) :=
  atlas18_reverse s (hb.trans_le ha)
    ((terminal18_bound hb ha).trans (Nat.le_succ _)) (Nat.succ_le_succ hn)

end Selection
