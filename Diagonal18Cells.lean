import Diagonal17Conclusion
import Run18CellRegion

noncomputable section
open Set
namespace Selection

variable {x y t : ℝ}

theorem diagonal18_region (hx : x ∈ Ioc (0:ℝ) (371/192)) (hy : 0 < y)
    (hs : x+y ≤ 385/96) (ht : t ∈ Icc (1/8:ℝ) (1/4)) :
    0.0000023 * (x*y*(x+y))^2 < d16Kernel x y t :=
  cell18_region diagonal17_rounding hx hy hs ht

theorem diagonal18_cells (hx : 0 < x) (hy : 0 < y) (hc : Cell18Cover x y)
    (ht : t ∈ Icc (1/8:ℝ) (1/4)) : 0.0000023 < d17Test x y t :=
  cell18_margin diagonal17_rounding hx hy hc ht

theorem diagonal18_extension (d : Bool) :
    ∃ F, Chart12Extends (d17Fn d) F ∧
      ∀ x y : ℝ, Cell18Cover x y → 0.0000023 < (F x y).re :=
  cell18_continuation (diagonal17_rounding d)

theorem diagonal18_cells_gain (hx : 0 < x) (hy : 0 < y) (hc : Cell18Cover x y)
    (ht : t ∈ Ioo (1/8:ℝ) (1/4)) :
    let G := arc18Left x y (1/8) t (1/4) + arc18Right x y (1/8) t (1/4)
    1 < G ∧ G * 0.0000023 < d17Test x y t :=
  cell18_gain diagonal17_rounding hx hy hc ht

end Selection
