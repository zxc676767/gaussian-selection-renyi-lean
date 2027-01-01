import Diagonal17Conclusion
import Run18Applications

/-! Unconditional conclusions after the independently checked table assembly. -/
noncomputable section
open Set
namespace Selection

variable {x y t : ℝ}

theorem diagonal18_margin (hx : x ∈ Ioc (0:ℝ) (23/12)) (hy : y ∈ Ioc (0:ℝ) 4)
    (hs : x+y < 4) (ht : t ∈ Icc (1/8:ℝ) (1/4)) :
    0.00000037 < d17Test x y t :=
  arc18_margin diagonal17_rounding hx hy hs ht

theorem diagonal18_exact_min (hx : x ∈ Ioc (0:ℝ) (23/12)) (hy : y ∈ Ioc (0:ℝ) 4)
    (hs : x+y < 4) :
    IsLeast (d16Kernel x y '' Icc (1/8:ℝ) (1/4))
      (min (d16Kernel x y (1/8)) (d16Kernel x y (1/4))) ∧
    ∀ t ∈ Ioo (1/8:ℝ) (1/4), min (d16Kernel x y (1/8)) (d16Kernel x y (1/4)) <
      d16Kernel x y t :=
  arc18_exact diagonal17_rounding hx hy hs

theorem diagonal18_peak (hx : x ∈ Ioc (0:ℝ) (23/12)) (hy : y ∈ Ioc (0:ℝ) 4)
    (hs : x+y < 4) :
    ∃ u ∈ Icc (1/8:ℝ) (1/4), IsMaxOn (d16Kernel x y) (Icc (1/8:ℝ) (1/4)) u ∧
      StrictMonoOn (d16Kernel x y) (Icc (1/8:ℝ) u) ∧
      StrictAntiOn (d16Kernel x y) (Icc u (1/4)) :=
  arc18_unique_peak diagonal17_rounding hx hy hs

end Selection

