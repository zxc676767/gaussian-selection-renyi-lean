import Run18TailChargeMean

/-! Second-order bounds with ratio at most the reciprocal of the
retained mass. No division by the deleted mass is needed. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

theorem tailcharge18_reverse (hu : 0 < u) (ht : 0 < t) :
    t*(1-t^u) ≤ u*(1-t) := by
  have he := tailmass18_top ht.le hu
  rw [rpow_add ht,rpow_one] at he
  linarith only [he]

theorem tailcharge18_bounds (hu : 0 < u) (hv : u ≤ 1) (hx : 0 < x) (hy : x ≤ 1) :
    u*(1+u)/2*(1-x)^2 ≤ tailcharge18A u x ∧
      x*tailcharge18A u x ≤ u*(1+u)/2*(1-x)^2 := by
  rcases hy.eq_or_lt with h|h
  · subst x
    simp [tailcharge18_one]
  obtain ⟨t,ht,he⟩ := tailcharge18_mean u hx h
  have hp := hx.trans ht.1
  have hc : 0 < 2*(1-t) := mul_pos (by norm_num) (sub_pos.mpr ht.2)
  have hm : 0 ≤ (1-x)^2*(1+u) := by positivity
  constructor
  · apply le_of_mul_le_mul_left _ hc
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left (tailcharge18_bern hu hv hp.le) hm]
  apply (mul_le_mul_of_nonneg_right ht.1.le (tailcharge18_top hu hv hx.le).1).trans
  apply le_of_mul_le_mul_left _ hc
  rw [mul_left_comm _ t,he]
  linarith only [mul_le_mul_of_nonneg_left (tailcharge18_reverse hu hp) hm]

end Selection
