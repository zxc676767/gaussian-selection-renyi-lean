import Run18ThreeLevelOrder
import Run18ThreeLevelTransfer

/-! At a prescribed intermediate top mass the old and new bottom masses strictly bracket the target power sum. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {p q r : Fin 3 → ℝ} {x y z : ℝ}

theorem threelevel18_bracket (ha : 1 < α) (hp : ThreeLevel18 α h p) (hq : ThreeLevel18 α h q)
    (hx : x ∈ Ioo (p 0) (q 0)) :
    threelevel18P α x (q 2) < exp ((1-α)*h) ∧
    exp ((1-α)*h) < threelevel18P α x (p 2) := by
  have hz := (hp.order hq ha (hx.1.trans hx.2)).1
  have ht := hp.total
  have hs := hq.total
  have hu := hp.2.2.1
  have hv := hq.1.1 1
  constructor
  · rw [← hq.power ha,threelevel18P]
    exact add_lt_add_of_lt_of_le (threelevel18_transfer ha (by linarith only [hs,hx.2,hv]) hv
      (by linarith only [ht,hu,hx.1,hz]) hx.2 (by linarith only [hs])) (le_refl _)
  rw [← hp.power ha,threelevel18P]
  exact add_lt_add_of_lt_of_le (threelevel18_transfer ha (hp.1.1 1)
    (by linarith only [hs,hx.2,hv,hz]) hu hx.1 (by linarith only [ht])) (le_refl _)

end Selection
