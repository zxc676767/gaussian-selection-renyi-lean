import Run18TailMassNormalize

/-! The smaller comparison radius r/n removes the linear dependence on
dimension from the error term. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {p : Fin n → ℝ} {j : Fin n} {x u h r m : ℝ}

def tailmass18Floor (n : ℕ) (u h r : ℝ) :=
  ((1-exp (-(u*h)))/r-u*(r/n)^u)/(1+u-(r/n)^u)

theorem tailmass18_weight (j : Fin n) (hu : 0 < u) (hr : 0 < r) :
    ((n-1:ℕ):ℝ)*u*(r/n)^u*(r/n) ≤ u*(r/n)^u*r := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)
  calc
    _ ≤ (n:ℝ)*u*(r/n)^u*(r/n) := by
      have hl : ((n-1:ℕ):ℝ) ≤ (n:ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hl hu.le) (rpow_nonneg (div_pos hr hn).le u)) (div_pos hr hn).le
    _ = _ := by field_simp; ring

theorem tailmass18_floor (hp : Law p) (hu : 0 < u) (he : entropy (1+u) p = h)
    (j : Fin n) (hr : 0 < r) (hd : 0 < 1+u-(r/n)^u) :
    tailmass18Floor n u h r ≤ (1-p j)/r := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)
  have hq := tailmass18_upper hp hu he j (div_pos hr hn)
  rw [tailmass18Floor,div_le_iff₀ hd,sub_le_iff_le_add,div_le_iff₀ hr]
  rw [add_mul,mul_right_comm _ (1+u-(r/n)^u),div_mul_cancel₀ _ hr.ne',mul_comm (1-p j)]
  exact hq.trans (add_le_add le_rfl (tailmass18_weight j hu hr))

end Selection
