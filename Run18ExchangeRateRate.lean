import Run18ExchangeRateConvex
import Run18BandTestGrowth
import Run18BandTestRatio

/-! The multiplicative factor in the entropy comparison. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n m l : ℕ} {p q : Fin n → ℝ} {a b c d s r t u z w : ℝ}

def exchangerate18C (a w : ℝ) := a*w*min12J ((a-1)*w)

theorem exchangerate18_pos (ha : 1 < a) (hw : 0 < w) : 0 < exchangerate18C a w :=
  mul_pos (mul_pos (zero_lt_one.trans ha) hw)
    (bandtest18_positive (mul_pos (sub_pos.mpr ha) hw))

theorem exchangerate18_id (ha : 1 < a) (ht : 0 < t) (hd : t < d) :
    (a-1)*t^(a-1)*exchangerate18C a (log (d/t)) = a*(d^(a-1)-t^(a-1)) := by
  rw [exchangerate18C,← bandtest18_exp (sub_pos.mpr ha) ht (ht.trans hd) hd]
  ring

theorem exchangerate18_rate (ha : 1 < a) (hc : 0 < c)
    (hr : 0 < 1-c) (hu : 0 < 1-d) (hs : 0 < s) (ht : 0 < t) (hd : t < d)
    (hz : log s-log t = log (1-c)-log (1-d)+z)
    (he : c^a+(1-c)*s^(a-1) = d^a+(1-d)*t^(a-1)) :
    (1-c)*z ≤ exchangerate18C a (log (d/t))*((1-c)-(1-d)) := by
  have hp := mul_pos (sub_pos.mpr ha) (rpow_pos_of_pos ht (a-1))
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc _ (exchangerate18C _ _),exchangerate18_id ha ht hd]
  exact exchangerate18_convex ha hc (ht.trans hd) hr hu hs ht hz he

end Selection
