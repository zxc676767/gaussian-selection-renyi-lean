import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! A local second derivative bound controls the first derivative on the unit segment. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {p : ℝ → ℝ} {x H M v y z : ℝ}

theorem scalesquare18_slope (hd : Differentiable ℝ (deriv p))
    (hb : ∀ t, |t-x| ≤ 1 → |deriv (deriv p) t| ≤ M)
    (hz : |z-x| ≤ 1) :
    |deriv p z - deriv p x| ≤ M * |z-x| := by
  have hh : z ∈ Icc (x-1) (x+1) := by
    obtain ⟨h₀,h₁⟩ := abs_le.mp hz
    exact ⟨by linarith,by linarith⟩
  have hx : x ∈ Icc (x-1) (x+1) := ⟨by linarith,by linarith⟩
  have h : ∀ t ∈ Icc (x-1) (x+1), ‖deriv (deriv p) t‖ ≤ M := by
    rintro t ⟨h₀,h₁⟩
    rw [Real.norm_eq_abs]
    exact hb t (abs_le.mpr ⟨by linarith,by linarith⟩)
  simpa only [Real.norm_eq_abs] using (convex_Icc (x-1) (x+1)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => hd t) h hx hh

theorem scalesquare18_pair (h : |y-v| ≤ |v|/2) : v^2 ≤ 2*y*v := by
  have he := (le_abs_self (-((y-v)*v))).trans_eq (abs_neg _)
  rw [abs_mul] at he
  have hs := he.trans (mul_le_mul_of_nonneg_right h (abs_nonneg v))
  rw [div_mul_eq_mul_div,← sq,sq_abs] at hs
  linarith

end Selection
