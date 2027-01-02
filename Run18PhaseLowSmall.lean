import Run18AngleBoundResult
import Run18PhaseLowLarge

/-! In the bounded-radius regime the small-group mass controls the ratio of power gaps, also at the critical entropy log(k+l). -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b c v e K L M β H : ℝ}

def phaselow18P (α : ℝ) (r : ℕ) :=
  1/2 * gaussianPhi (-phaselow18D (α-1)) ^ (r-1)

def phaselow18Cut (α : ℝ) (r : ℕ) :=
  min (1/8) (min (α-1) 1 * phaselow18P α r / 4)

theorem phaselow18_pos (ha : 1 < α) (r : ℕ) :
    0 < phaselow18Cut α r := by
  have hp : 0 < phaselow18P α r :=
    mul_pos (by norm_num) (pow_pos (gaussianPhi_pos _) _)
  exact lt_min (by norm_num) (div_pos (mul_pos (lt_min (sub_pos.mpr ha) zero_lt_one) hp)
    (by norm_num))

theorem phaselow18_small {r : ℕ} (ha : 1 < α) (hk : 0 < K) (hl : 0 ≤ L) (hm : 1 ≤ M)
    (hc : 0 < c) (hcb : c < b) (hba : b < a) (hs : K*a+L*b+M*c=1)
    (he : K*a^α+L*b^α+M*c^α = exp ((1-α)*h)) (hh : h ≤ log (K+L))
    (hu : u < phaselow18Cut α r) (hp : phaselow18P α r ≤ c) :
    4*u * (a^(α-1)-c^(α-1)) < a^(α-1)-b^(α-1) := by
  have ht := sub_pos.mpr ha
  have hb := hc.trans hcb
  have hd := sub_pos.mpr (Real.rpow_lt_rpow hc.le (hcb.trans hba) ht)
  have hf := sub_pos.mpr (Real.rpow_lt_rpow hb.le hba ht)
  let w := (a^(α-1)-b^(α-1))/(a^(α-1)-c^(α-1))
  have hw : 0 < w := div_pos hf hd
  have hz : a^(α-1)-b^(α-1)-w*(a^(α-1)-c^(α-1)) = 0 :=
    sub_eq_zero.mpr (div_mul_cancel₀ _ hd.ne').symm
  have he' := anglebound18_result ha hk hl (zero_le_one.trans hm) hc hcb hba hs he hh hw hz
  have hd' : 4*u < min (α-1) 1 * phaselow18P α r := by
    have := (lt_min_iff.mp hu).2
    linarith
  apply (lt_div_iff₀ hd).mp
  exact (hd'.trans_le (mul_le_mul_of_nonneg_left
    (hp.trans (le_mul_of_one_le_left hc.le hm))
    (le_min ht.le zero_le_one))).trans he'

end Selection
