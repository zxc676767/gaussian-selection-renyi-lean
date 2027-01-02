import Run18TraceChargeDerivative
import Run18TraceChargeBound

/-! Uniform curvature control for the exact entropy charge on positive mass intervals. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem tracech18_up [NeZero n] (hu : 0 < u) (hy : y ∈ tailcurve18Range n u) :
    0 < tracech18G n u y :=
  sub_pos.mpr (Real.rpow_lt_rpow (tracech18_sides hy).1.1.le (tailcurve18_strict hy) hu)

theorem tracech18_curvature [NeZero n] (hu : 0 < u) (hu' : u ≤ 1)
    (hy : y ∈ tailcurve18Range n u) :
    -(2/y) ≤ tracech18T n u y ∧ tracech18T n u y ≤ 0 := by
  have hr := centerlaw18_radius u
  obtain ⟨⟨hf,hf'⟩,hh⟩ := tracech18_sides hy
  have hl := tracech18_pos hy
  have ht := tracech18_unit hu hu' hl (tracech18_small hy)
    (mul_nonneg (Nat.cast_nonneg _) hr.le) hy.1 hh
  have hd := tracech18_unit hu hu' hf hf' hr.le hy.1 le_rfl
  unfold tracech18T
  constructor
  · rw [show (2:ℝ)/y = 1/y + 1/y by ring]
    linarith only [ht,hd]
  · exact sub_nonpos.mpr ((neg_nonpos.mpr (by positivity)).trans (by positivity))

theorem tracech18_scaled [NeZero n] (hu : 0 < u) (hu' : u ≤ 1)
    (hy : y ∈ tailcurve18Range n u) (hx : 0 < x) (hxy : x ≤ y) (a : ℝ) :
    -(|a| *(2/x)) ≤ a*tracech18T n u y := by
  obtain ⟨ht,hs⟩ := tracech18_curvature hu hu' hy
  have hd := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) hx hxy
  rw [← mul_neg]
  exact (mul_le_mul_of_nonneg_left ((neg_le_neg hd).trans ht) (abs_nonneg a)).trans
    (mul_le_mul_of_nonpos_right (le_abs_self a) hs)

end Selection
