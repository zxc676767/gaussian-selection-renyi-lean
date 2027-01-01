import Run18RaceBand
import Run18RareOpt
import Orbit12Mix

/-! Normalize by the deficit of the power sum. This captures both
asymptotic regimes without dividing by a vanishing difference of bounds. -/
noncomputable section
open Real Set
namespace Selection

structure Race18Fit (b h u z y : ℝ) : Prop where
  low : rare18T b h ≤ y
  high : y ≤ rare18T b h + rare18Error b
  lower : race18W y u - 8*√b ≤ z*(floor18A (y+u)+b)
  upper : z*floor18A (y+u) ≤ race18W y u + 2*b/√y

def race18Z (b h w : ℝ) := √b*w / rare18Q b h

variable {n : ℕ} [NeZero n] {b h c : ℝ} {p : Fin n → ℝ} {i : Fin n}

theorem Rare18Box.fit (s : Rare18Box b h p i c) :
    Race18Fit b h (floor18U (n-1) b) (race18Z b h (gaussianWidth p)) (rare18T b (1-p i)) := by
  have hb := s.pars.order.1
  have hq := (rare18_charge hb s.pars.level.1).1
  obtain ⟨hd,h1,h2,h3,h4⟩ := s.band
  obtain ⟨hl,hu⟩ := s.atom.race18_band s.size s.half.le hb
  let z := race18Z b h (gaussianWidth p)
  have hz : 0 ≤ z := div_nonneg
    (mul_nonneg (sqrt_nonneg _) (orbit12_nonneg s.atom.law)) hq.le
  have he : z*rare18Q b h = √b*gaussianWidth p := div_mul_cancel₀ _ hq.ne'
  refine ⟨h1,h2,?_,?_⟩
  · apply le_of_mul_le_mul_left _ hd.1
    rw [mul_left_comm (1-p i) (race18Z b h (gaussianWidth p))]
    exact (hl.trans_eq he.symm).trans (mul_le_mul_of_nonneg_left h4 hz)
  apply le_of_mul_le_mul_left _ hd.1
  rw [mul_left_comm (1-p i) (race18Z b h (gaussianWidth p))]
  exact ((mul_le_mul_of_nonneg_left h3 hz).trans_eq he).trans hu

end Selection
