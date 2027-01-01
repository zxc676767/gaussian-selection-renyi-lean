import Run18RareScale

/-! A continuous formula for the two regimes of the small-entropy cost. -/
noncomputable section
open Real Set
namespace Selection

def race18W (d u : ℝ) := √((√d+√u)^2 + (max (√d-√u) 0)^2)
def race18G (d u : ℝ) := race18W d u / floor18A (d+u)

theorem race18_continuous : Continuous (fun t : ℝ × ℝ => race18W t.1 t.2) := by
  unfold race18W
  fun_prop

theorem race18_left {d u : ℝ} (hu : 0 ≤ u) (h : u ≤ d) :
    race18W d u = √(2*(d+u)) := by
  rw [race18W,max_eq_left (sub_nonneg.mpr (sqrt_le_sqrt h))]
  congr 1
  linarith only [sq_sqrt hu,sq_sqrt (hu.trans h)]

theorem race18_right {d u : ℝ} (h : d ≤ u) :
    race18W d u = √d+√u := by
  rw [race18W,max_eq_right (sub_nonpos.mpr (sqrt_le_sqrt h)),
    zero_pow (by decide),add_zero,sqrt_sq (by positivity)]

theorem race18_k {m : ℕ} (hm : 0 < m) {b : ℝ} (hb : 0 < b) :
    0 ≤ floor18U m b ∧ √(floor18U m b) = √b*barrier18K m := by
  have hl := log_nonneg (show 1 ≤ (m:ℝ) by exact_mod_cast hm)
  rw [floor18U,show 2*b*log (m:ℝ) = b*(2*log m) by ring,sqrt_mul hb.le,barrier18K]
  exact ⟨by positivity,rfl⟩

end Selection
