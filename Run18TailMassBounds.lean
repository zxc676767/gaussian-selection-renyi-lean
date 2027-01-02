import Run18TailMassSums

/-! Two finite-parameter bounds. The lower bound on the deficit
uses maximality of the deleted coordinate. The upper bound does not. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {p : Fin n → ℝ} {j : Fin n} {x u h r m : ℝ}

theorem tailmass18_lower (hp : Law p) (hu : 0 < u) (he : entropy (1+u) p = h)
    (hj : ∀ i, p i ≤ p j) :
    (1-h^u)*(1-p j) ≤ 1-exp (-(u*h)) := by
  have ht := tailmass18_major_sum hp hu (tailmass18_small hp hu he hj)
  have ha := rpow_le_self_of_le_one (hp.1 j) (law_le_one hp j) (le_add_of_nonneg_right hu.le)
  linarith only [ht,ha,tailmass18_sum hp hu he j]

theorem tailmass18_upper (hp : Law p) (hu : 0 < u) (he : entropy (1+u) p = h)
    (j : Fin n) (hr : 0 < r) :
    1-exp (-(u*h)) ≤ (1+u-r^u)*(1-p j)+((n-1:ℕ):ℝ)*u*r^u*r := by
  have ht := tailmass18_minor_sum hp hu hr j
  have ha := tailmass18_top (hp.1 j) hu
  linarith only [ht,ha,tailmass18_sum hp hu he j]

end Selection
