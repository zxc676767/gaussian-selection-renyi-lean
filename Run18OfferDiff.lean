import Run18OfferPrice
import Run18OfferSurplus
import MinPricingDirection

/-! Comparing arbitrary two-block prices, including the mass penalties. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {n m l : ℕ} {p q c v : Fin n → ℝ} {i j k : Fin n} {a h x y : ℝ}

theorem offer18_diff [NeZero n] {r s : Fin n → Fin n}
    (hp : Law p) (hq : Law q) (hr : Active p r) (hs : Active q s)
    (hv : Offer18Price p v m i x) (hc : Offer18Price q c l j y)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    gaussianFaceCost s q c - gaussianFaceCost r p v =
      (dilation18V l y + y*(1-q j)) - (dilation18V m x + x*(1-p i)) := by
  have he : (fun t => gaussianK p v t - gaussianK q c t) =
      fun t => dilation18Area l y t - dilation18Area m x t := by
    funext t
    rw [hv.product,hc.product,dilation18Area,dilation18Area]
    ring
  have ht := offer18_surplus hp hq hr hs v c
  rw [he,integral_sub (dilation18_area l hy) (dilation18_area m hx)] at ht
  unfold gaussianFaceCost cost dilation18V
  rw [hv.sum hp,hc.sum hq]
  linarith only [ht]

end Selection
