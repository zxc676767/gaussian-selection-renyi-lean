import Wr9Data

namespace Selection
set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

theorem wr9_square_0 (v : ℝ) : wr9 v wr9A0 = (wr9 v wr9P03)^2 := by
  have h := wr9_check (u := wr9A0) (v := wr9Mul wr9P03 wr9P03) (by decide +kernel) v
  rwa [wr9_mul,← sq] at h

theorem wr9_square_1 (v : ℝ) : wr9 v wr9A1 = (wr9 v wr9P12)^2 := by
  have h := wr9_check (u := wr9A1) (v := wr9Mul wr9P12 wr9P12) (by decide +kernel) v
  rwa [wr9_mul,← sq] at h

theorem wr9_square_2 (v : ℝ) : wr9 v wr9A2 = (wr9 v wr9P21)^2 := by
  have h := wr9_check (u := wr9A2) (v := wr9Mul wr9P21 wr9P21) (by decide +kernel) v
  rwa [wr9_mul,← sq] at h

end Selection
