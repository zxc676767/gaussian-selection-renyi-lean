import Run18TraceChargePowers

/-! Bound each power contribution to the second derivative by the reciprocal of the mass parameter. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem tracech18_unit (hu : 0 < u) (hu' : u ≤ 1)
    (hx : 0 < x) (hx' : x ≤ 1) (ha : 0 ≤ a) (hy : 0 < y) (hh : a*y ≤ x) :
    u*x^(u-1)*a ≤ 1/y := by
  rw [Real.rpow_sub_one hx.ne',le_div_iff₀ hy]
  calc
    _ = u*x^u*((a*y)/x) := by ring
    _ ≤ 1*1*1 := by
      have he := Real.rpow_le_one hx.le hx' hu.le
      have hv := (div_le_one hx).mpr hh
      exact mul_le_mul (mul_le_mul hu' he (Real.rpow_nonneg hx.le _) zero_le_one)
        hv (div_nonneg (mul_nonneg ha hy.le) hx.le) (by norm_num)
    _ = 1 := by norm_num

theorem tracech18_sides [NeZero n] (hy : y ∈ tailcurve18Range n u) :
    (0 < centerlaw18R u*y ∧ centerlaw18R u*y ≤ 1) ∧
      (n:ℝ)*centerlaw18R u*y ≤ tracech18L n u y := by
  refine ⟨⟨mul_pos (centerlaw18_radius u) hy.1,
    (tailcurve18_strict hy).le.trans (tracech18_small hy)⟩,?_⟩
  rw [mul_assoc,tracech18L]
  linarith only [hy.2]

end Selection
