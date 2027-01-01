import Run18Contacts
import Run18Margin

/-! Exact sign relative to two contacts and explicit improvement
of the lower bound inside the grid interval. -/
noncomputable section
open Set
namespace Selection

variable {x y r s t M : ℝ}

theorem arc18_sides (hx : 0 < x) (hy : 0 < y) (hr : 0 < r) (hs : s ≤ 1) (hrs : r < s)
    (hM : 0 ≤ M) (hu : d16Kernel x y r = M)
    (hv : d16Kernel x y s = M) (ht : t ∈ Ioc (0:ℝ) 1) :
    (M < d16Kernel x y t ↔ t ∈ Ioo r s) ∧
    (d16Kernel x y t = M ↔ t = r ∨ t = s) ∧
    (d16Kernel x y t < M ↔ t < r ∨ s < t) := by
  have he : arc18Residual x y 0 0 = d16Kernel x y := by
    funext u
    simp [arc18Residual]
  rw [←he] at hu hv ⊢
  exact arc18_contacts hx hy hr hs hrs hM hu hv ht

theorem arc18_boost (hr : D17Rounding) (hx : x ∈ Ioc (0:ℝ) (23/12))
    (hy : y ∈ Ioc (0:ℝ) 4) (hs : x+y < 4) (ht : t ∈ Ioo (1/8:ℝ) (1/4)) :
    let G := arc18Left x y (1/8) t (1/4) + arc18Right x y (1/8) t (1/4)
    1 < G ∧ G * 0.00000037 < d17Test x y t := by
  have hu := arc18_margin hr hx hy hs (show (1/8:ℝ) ∈ Icc (1/8:ℝ) (1/4) from ⟨le_rfl,by norm_num⟩)
  have hv := arc18_margin hr hx hy hs (show (1/4:ℝ) ∈ Icc (1/8:ℝ) (1/4) from ⟨by norm_num,le_rfl⟩)
  obtain ⟨hp,hq,hg⟩ := arc18_weights hx.1 hy.1 (by norm_num) ht
  refine ⟨hg,?_⟩
  rw [add_mul]
  exact (add_lt_add (mul_lt_mul_of_pos_left hu hp) (mul_lt_mul_of_pos_left hv hq)).trans
    (arc18_test hx.1 hy.1 (by norm_num) (by norm_num) ht)

end Selection
