import Run18ExchangeRateLog

/-! The head is estimated at the second law. The logarithmic tangent
on the tails keeps the total mass of the first law in the numerator. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n m l : ℕ} {p q : Fin n → ℝ} {a b c d s r t u z w : ℝ}

theorem exchangerate18_convex (ha : 1 < a)
    (hc : 0 < c) (hd : 0 < d) (hr : 0 < 1-c) (hu : 0 < 1-d)
    (hs : 0 < s) (ht : 0 < t) (hz : log s-log t = log (1-c)-log (1-d)+z)
    (he : c^a+(1-c)*s^(a-1) = d^a+(1-d)*t^(a-1)) :
    (a-1)*t^(a-1)*((1-c)*z) ≤ a*(d^(a-1)-t^(a-1))*((1-c)-(1-d)) := by
  have hl := exchangerate18_tail hr hu hs ht (sub_pos.mpr ha) hz
  have hg := power_tangent ha hd.le hc.le
  unfold powerD at hg
  linarith only [hl,he,hg]

end Selection
