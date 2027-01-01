import Run18Levels

/-! Shape and value conclusions from the same two endpoint tables. -/
noncomputable section
open Set
namespace Selection

variable {x y t : ℝ}

theorem arc18_exact (hr : D17Rounding) (hx : x ∈ Ioc (0:ℝ) (23/12)) (hy : y ∈ Ioc (0:ℝ) 4)
    (hs : x+y < 4) :
    IsLeast (d16Kernel x y '' Icc (1/8:ℝ) (1/4))
      (min (d16Kernel x y (1/8)) (d16Kernel x y (1/4))) ∧
    ∀ t ∈ Ioo (1/8:ℝ) (1/4), min (d16Kernel x y (1/8)) (d16Kernel x y (1/4)) <
      d16Kernel x y t :=
  arc18_minimum hx.1 hy.1 (by norm_num) (by norm_num) (by norm_num)
    (d17_interval hr hx hy hs ⟨le_rfl,by norm_num⟩)
    (d17_interval hr hx hy hs ⟨by norm_num,le_rfl⟩)

theorem arc18_unique_peak (hr : D17Rounding) (hx : x ∈ Ioc (0:ℝ) (23/12)) (hy : y ∈ Ioc (0:ℝ) 4)
    (hs : x+y < 4) :
    ∃ u ∈ Icc (1/8:ℝ) (1/4), IsMaxOn (d16Kernel x y) (Icc (1/8:ℝ) (1/4)) u ∧
      StrictMonoOn (d16Kernel x y) (Icc (1/8:ℝ) u) ∧
      StrictAntiOn (d16Kernel x y) (Icc u (1/4)) :=
  arc18_peak hx.1 hy.1 (by norm_num) (by norm_num) (by norm_num)
    (d17_interval hr hx hy hs ⟨le_rfl,by norm_num⟩)
    (d17_interval hr hx hy hs ⟨by norm_num,le_rfl⟩)

end Selection

