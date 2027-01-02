import Run18RegimeLoss
import Run18LowBandInterval
import Run18BandTestChoose

/-! A relative deficit estimate at the actual odds. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {p v : Fin n → ℝ} {i j k : Fin n} {a h x u T η : ℝ}

theorem PriceSolution.regime18_gap (hs : PriceSolution a h p v) (ha : 1 < a)
    (hn : 3 ≤ n) (H : BandTest18Pair p a h i j) (hK : 10 ≤ bandtest18K h) :
    4*(1-regime18E n (bandtest18K h))*log (p i/p j) ≤ (v i-v j)^2 := by
  have hp := hs.lowband18_cost ha hn H.pos H.lt H.rest (le_refl (log (p i/p j)))
  linarith only [hp,regime18_loss hn hK H.bracket.1]

theorem PriceSolution.regime18_lower (hs : PriceSolution a h p v) (ha : 1 < a)
    (hn : 3 ≤ n) (H : BandTest18Pair p a h i j) (hK : 10 ≤ bandtest18K h) :
    2*(1-regime18E n (bandtest18K h)) ≤ lowband18Ratio p v i j := by
  have hx := (sub_pos.mpr (hs.ordered ha H.pos H.lt)).le
  have hk := log_pos ((one_lt_div H.pos).mpr H.lt)
  rw [lowband18Ratio,le_div_iff₀ hk]
  linarith only [hs.regime18_gap ha hn H hK,
    mul_le_mul_of_nonneg_left (hs.lowband18_gap ha H.pos H.lt).2 hx]

end Selection
