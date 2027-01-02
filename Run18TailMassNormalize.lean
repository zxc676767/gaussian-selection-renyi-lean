import Run18TailMassBounds

/-! Effective bounds on the entire tail at any comparison radius. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {p : Fin n → ℝ} {j : Fin n} {x u h r m : ℝ}

def tailmass18Lo (d : ℕ) (u h r : ℝ) :=
  ((1-exp (-(u*h)))/r-(d:ℝ)*u*r^u)/(1+u-r^u)

def tailmass18Hi (u h r : ℝ) := (1-exp (-(u*h)))/r/(1-h^u)

theorem tailmass18_left (hp : Law p) (hu : 0 < u) (he : entropy (1+u) p = h)
    (j : Fin n) (hr : 0 < r) (hd : 0 < 1+u-r^u) :
    tailmass18Lo (n-1) u h r ≤ (1-p j)/r := by
  rw [tailmass18Lo,div_le_iff₀ hd,sub_le_iff_le_add,div_le_iff₀ hr]
  have hq := tailmass18_upper hp hu he j hr
  rw [add_mul,mul_right_comm _ (1+u-r^u),div_mul_cancel₀ _ hr.ne',mul_comm (1-p j)]
  exact hq

theorem tailmass18_right (hp : Law p) (hu : 0 < u) (he : entropy (1+u) p = h)
    (hj : ∀ i, p i ≤ p j) (hr : 0 < r) (hd : 0 < 1-h^u) :
    (1-p j)/r ≤ tailmass18Hi u h r := by
  rw [tailmass18Hi,le_div_iff₀ hd,le_div_iff₀ hr,mul_right_comm,div_mul_cancel₀ _ hr.ne',mul_comm]
  exact tailmass18_lower hp hu he hj

end Selection
