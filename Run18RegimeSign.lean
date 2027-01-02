import Run18RegimeGap
import Run18BandTestRatio

/-! Exclusion test using only the floor in the loss term. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {p v : Fin n → ℝ} {i j k : Fin n} {a h x u T η : ℝ}

def Regime18Small (n : ℕ) (a h : ℝ) : Prop :=
  min12J ((a-1)*bandtest18U n a h) < 2*(1-regime18E n (bandtest18K h))

theorem PriceSolution.regime18_sign (hs : PriceSolution a h p v)
    (hn : 3 ≤ n) (ha : 1 < a)
    (hf : AffinePricing (gaussianJ p v) p v (a-1) T η)
    (H : BandTest18Pair p a h i j) (hK : 10 ≤ bandtest18K h)
    (hg : Regime18Small n a h) :
    1 < nearRatio p v a T (p j) := by
  have hk := log_pos ((one_lt_div H.pos).mpr H.lt)
  have hb := sub_pos.mpr ha
  have hl := hs.regime18_lower ha hn H hK
  rw [hs.bandtest18_ratio ha hf H.pos H.lt] at hl
  have h2 := mul_pos hb hk
  have h3 := mul_pos hb (hk.trans_le H.bracket.2)
  apply lt_of_mul_lt_mul_left _ (bandtest18_positive h2).le
  rw [mul_one]
  exact ((bandtest18_growth.monotoneOn h2 h3
    (mul_le_mul_of_nonneg_left H.bracket.2 hb.le)).trans_lt hg).trans_le hl

end Selection
