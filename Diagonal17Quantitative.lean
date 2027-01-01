import Diagonal17Dyadic
import Diagonal17Margin

noncomputable section
open Set
namespace Selection

variable {x y t : ℝ}

/-- Endpoint lower bounds with the common zero factor removed.
The two finite enclosure conditions are grouped in D17Rounding. -/
theorem d17_quantitative_endpoints (hr : D17Rounding)
    (hx : x ∈ Ioc (0:ℝ) (23/12)) (hy : y ∈ Ioc (0:ℝ) 4)
    (hs : x+y < 4) :
    0.00000037 * (x*y*(x+y))^2 < d16Kernel x y (1/8) ∧
    0.00000037 * (x*y*(x+y))^2 < d16Kernel x y (1/4) :=
  ⟨d17_margin_endpoint (hr true) hx hy hs,d17_margin_endpoint (hr false) hx hy hs⟩

/-- The dyadic comparison gives a common margin on the full order
interval. This remains conditional on the same grid enclosures. -/
theorem d17_quantitative (hr : D17Rounding)
    (hx : x ∈ Ioc (0:ℝ) (23/12)) (hy : y ∈ Ioc (0:ℝ) 4)
    (hs : x+y < 4) (ht : t ∈ Icc (1/8:ℝ) (1/4)) :
    0.000000185 * (x*y*(x+y))^2 < d16Kernel x y t := by
  obtain ⟨h₁,h₂⟩ := d17_quantitative_endpoints hr hx hy hs
  have he : (1/4:ℝ) = 2 * (1/8) := by norm_num
  rw [he] at h₂ ht
  have h := d17_dyadic hx.1 hy.1 (by norm_num) (by norm_num) ht (by positivity) h₁ h₂
  linarith only [h]

theorem d17_uniform_margin (hr : D17Rounding)
    (hx : x ∈ Ioc (0:ℝ) (23/12)) (hy : y ∈ Ioc (0:ℝ) 4)
    (hs : x+y < 4) (ht : t ∈ Icc (1/8:ℝ) (1/4)) :
    0.000000185 < d17Test x y t := by
  have hz := pow_pos (mul_pos (mul_pos hx.1 hy.1) (add_pos hx.1 hy.1)) 2
  exact (lt_div_iff₀ hz).mpr (d17_quantitative hr hx hy hs ht)

end Selection
