import GaussianCandidates
import MinPricingDirection

/-! The price realizing a stationary distribution is an exact dual
minimizer on its own face. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {n m l : ℕ} {p q c v : Fin n → ℝ} {i j k : Fin n} {a h x y : ℝ}

theorem PriceSolution.offer18_attain [NeZero n] {r : Fin n → Fin n}
    (hs : PriceSolution a h p v) (hr : Active p r) :
    gaussianWidth p = gaussianFaceCost r p v := by
  obtain ⟨hz,_,ht⟩ := canonical_scores n
  have hm := rule_measurable (Z := fun i (z : Fin n → ℝ) => z i)
    (fun i => measurable_pi_apply i) p v
  rw [← hs.value]
  exact (reward_eq_faceCost_iff hz ht hs.law hr hm hs.realized v).mpr
    (Filter.EventuallyEq.refl _ _)

end Selection
