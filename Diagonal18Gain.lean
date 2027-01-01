import Diagonal17Conclusion
import Run18Bonus

noncomputable section
open Set
namespace Selection

variable {x y t : ℝ}

theorem diagonal18_gain (hx : x ∈ Ioc (0:ℝ) (23/12))
    (hy : y ∈ Ioc (0:ℝ) 4) (hs : x+y < 4) (ht : t ∈ Ioo (1/8:ℝ) (1/4)) :
    let G := arc18Left x y (1/8) t (1/4) + arc18Right x y (1/8) t (1/4)
    1 < G ∧ G * 0.00000037 < d17Test x y t :=
  arc18_boost diagonal17_rounding hx hy hs ht

end Selection
