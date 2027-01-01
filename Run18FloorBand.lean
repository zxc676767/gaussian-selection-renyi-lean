import Run18FloorScalar
import Run18FloorRough

/-! An effective lower-profile comparison, with the truncation error
charged separately to the binary entropy and the Gaussian approximation. -/
noncomputable section
open Real Set
namespace Selection

variable {n : ℕ} [NeZero n] {p : Fin n → ℝ} {c h b : ℝ} {i : Fin n}

theorem Floor18Atom.band (s : Floor18Atom p i c) (hn : 2 < n) (hb : 0 < b)
    (he : entropy (1+b) p = h) :
    (floor18A (floor18T b h)-b*log 2)*floor18F (floor18U (n-1) b) - 5*√b ≤
      √b * gaussianWidth p ∧
    √b * gaussianWidth p ≤ floor18A (floor18T b h)*floor18F (floor18U (n-1) b) + 5*√b := by
  have hr : 1 < n := by omega
  have ha : 1 < 1+b := by linarith only [hb]
  have h0 := floor18_power (m := n-1) (by omega) hb (s.mass hr).1 (s.power hr ha he)
  have hu := floor18_scalar (floor18_u_pos (by omega : 1 < n-1) hb) h0
  rw [←floor18_sqrt _ hb] at hu
  have hm := abs_le.mp (s.rough hn)
  have hh := sqrt_nonneg b
  constructor
  · linarith only [hu.1,mul_le_mul_of_nonneg_left hm.1 hh]
  linarith only [hu.2,mul_le_mul_of_nonneg_left hm.2 hh]

end Selection
