import GridApprox
import GridRaw
import GridRound

noncomputable section
namespace Selection

theorem grid_omega {x : ℝ} (m a b l u : ℕ)
    (hv : |x| ≤ 4)
    (hx : x*gridD = (a:ℝ)-b) (hm : (x*gridD)^2 = (m:ℝ)^2)
    (hc : gridTest m a b l u) :
    (l:ℝ) / 10^9 ≤ gaussianOmega x ∧ gaussianOmega x ≤ (u:ℝ) / 10^9 := by
  have he : (gridHead m:ℝ) + a * (gridUnit m:ℝ) =
      gridApprox x * gridScale + b * (gridUnit m:ℝ) := by
    simpa only [gridApprox,gridInit,gridPoly,pow_zero,one_mul,pow_one] using
      grid_eval m a b hx hm
  refine grid_round (Nat.cast_pos.mpr gridScale_pos) (gaussianOmega_pos _)
    (Nat.cast_nonneg l) (Nat.cast_nonneg u) he (gridApprox_error hv) ?_ ?_
  · exact_mod_cast hc.1
  exact_mod_cast hc.2

end Selection
