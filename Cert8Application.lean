import Cert8Closed
import ZoneReduced

noncomputable section
open Set
namespace Selection

theorem cert8_grid_final {y : ℝ} (hy : y ∈ Icc (-3:ℝ) 3) : gridTests y :=
  zone_31_sufficient cert8_closed hy

theorem PriceSolution.cert8_at_most_two {n : ℕ} {p v : Fin n → ℝ} {α h : ℝ}
    (hs : PriceSolution α h p v) (ha : 1.23 ≤ α) (hn : 4 ≤ (positiveSupport p).card) :
    (positiveMasses p).card ≤ 2 :=
  hs.two_of_31 ha hn cert8_closed

end Selection

#print axioms Selection.cert8_grid_final
#print axioms Selection.PriceSolution.cert8_at_most_two
