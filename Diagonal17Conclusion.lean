import Bind17All
import Word17Joined
import Bind17Tables
import Bind17Weights

namespace Selection
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem diagonal17_rounding : D17Rounding :=
  fx17_rounding grid17_rows word17_rows bind17_all bind17_weight_rows bind17_table_rows

theorem diagonal17_positive {x y t : ℝ}
    (hx : x ∈ Set.Ioc (0:ℝ) (23/12)) (hy : y ∈ Set.Ioc (0:ℝ) 4)
    (hs : x+y < 4) (ht : t ∈ Set.Icc (1/8:ℝ) (1/4)) :
    0 < d16Kernel x y t :=
  d17_interval diagonal17_rounding hx hy hs ht

theorem diagonal17_endpoints {x y : ℝ}
    (hx : x ∈ Set.Ioc (0:ℝ) (23/12)) (hy : y ∈ Set.Ioc (0:ℝ) 4)
    (hs : x+y < 4) :
    0 < d16Kernel x y (1/8) ∧ 0 < d16Kernel x y (1/4) :=
  ⟨diagonal17_positive hx hy hs (by constructor <;> norm_num),
   diagonal17_positive hx hy hs (by constructor <;> norm_num)⟩

theorem PriceSolution.diagonal17_exclude {n : ℕ} {p z : Fin n → ℝ} {i j k : Fin n}
    {α h T η : ℝ} (hs : PriceSolution α h p z)
    (ha : 1 < α) (hj : 0 < p j) (hjk : p j < p k) (hki : p k < p i)
    (hn : (positiveSupport p).card = 3)
    (hT : 0 < T) (hc : ∀ l ∈ positiveSupport p, z l = η + T * (p l)^(α-1)) :
    ¬ diagonalTest α T p z (blockStep p i j 1 ((z k-z j)/(z i-z k))) :=
  hs.d17_exclude diagonal17_rounding ha hj hjk hki hn hT hc

end Selection
