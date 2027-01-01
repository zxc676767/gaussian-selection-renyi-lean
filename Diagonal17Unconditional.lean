import Diagonal17Conclusion
import Diagonal17Quantitative

noncomputable section
open Set
namespace Selection

variable {x y t : ℝ}

theorem diagonal17_margin_endpoints (hx : x ∈ Ioc (0:ℝ) (23/12))
    (hy : y ∈ Ioc (0:ℝ) 4) (hs : x+y < 4) :
    0.00000037 * (x*y*(x+y))^2 < d16Kernel x y (1/8) ∧
    0.00000037 * (x*y*(x+y))^2 < d16Kernel x y (1/4) :=
  d17_quantitative_endpoints diagonal17_rounding hx hy hs

theorem diagonal17_margin (hx : x ∈ Ioc (0:ℝ) (23/12)) (hy : y ∈ Ioc (0:ℝ) 4)
    (hs : x+y < 4) (ht : t ∈ Icc (1/8:ℝ) (1/4)) :
    0.000000185 < d17Test x y t :=
  d17_uniform_margin diagonal17_rounding hx hy hs ht

end Selection
