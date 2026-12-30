import ZoneLines
import TiltMargin

/-! The exact scaled tests from the bounded comparison, with F and M
denoting the (unnormalized) zeroth and first truncated moments. -/
noncomputable section
open Real
namespace Selection

def zoneScalar (y d r u q F M : ℝ) :=
  exp (-10*y) * (zoneWeight y * (r * (M-u*F) * F + d * (q*F^2-0.77*M^2)) +
    0.091*y*M*F*d)

def zoneLastScalar (y F M : ℝ) :=
  exp (-10*y) * (zoneWeight y * (0.23*M^2 - F^2) + 0.091*y*M*F)

theorem zoneScalar_iff {y d r u q F M : ℝ} (hf : 0 < F) :
    0 < zoneScalar y d r u q F M ↔ 0 < zoneLine y d r u q (M/F) := by
  have he : zoneScalar y d r u q F M =
      exp (-10*y) * F^2 * zoneLine y d r u q (M/F) := by
    unfold zoneScalar zoneLine
    field_simp
    ring
  rw [he]
  exact ⟨fun h => pos_of_mul_pos_right h (by positivity),fun h => mul_pos (by positivity) h⟩

theorem zoneLastScalar_iff {y F M : ℝ} (hf : 0 < F) :
    0 < zoneLastScalar y F M ↔ 0 < zoneTail y (M/F) := by
  have he : zoneLastScalar y F M = exp (-10*y) * F^2 * zoneTail y (M/F) := by
    unfold zoneLastScalar zoneTail
    field_simp
    ring
  rw [he]
  exact ⟨fun h => pos_of_mul_pos_right h (by positivity),fun h => mul_pos (by positivity) h⟩

theorem zone_support_normalize {J K L r d u q : ℝ} (hJ : 0 < J)
    (h : r * (K-u*J) ≤ d * (L-q*J)) :
    r * (K/J-u) ≤ d * (L/J-q) := by
  apply le_of_mul_le_mul_right _ hJ
  rw [mul_assoc,sub_mul,div_mul_cancel₀ _ hJ.ne',mul_assoc d,sub_mul,div_mul_cancel₀ _ hJ.ne']
  exact h

theorem zone_raw {J : ℝ → ℝ} {y : ℝ} (hJ : 0 < J y)
    (h : 0 < zoneMargin y (deriv J y / J y) (deriv (deriv J) y / J y)) :
    0 < tiltMargin J 0.23 0.091 y := by
  have he : tiltMargin J 0.23 0.091 y =
      zoneMargin y (deriv J y / J y) (deriv (deriv J) y / J y) * (J y)^2 := by
    unfold tiltMargin zoneMargin zoneWeight
    field_simp
    ring
  rw [he]
  exact mul_pos h (sq_pos_of_pos hJ)

end Selection
