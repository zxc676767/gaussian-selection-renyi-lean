import Run18CellExtension
import Run18Bonus

/-! Sign and strict margin on the enlarged cell cover, conditional
only on the indicated numerical enclosures. -/
noncomputable section
open Set
namespace Selection
set_option maxHeartbeats 1400000

variable {x y t : ℝ} {d : Bool}

/-- On ties this concerns the continuation. The literal real quotient
would have zero denominator there. -/
theorem cell18_continuation (hr : Diag17Enclosed d (chart12Table (d17Fn d))) :
    ∃ F, Chart12Extends (d17Fn d) F ∧
      ∀ x y : ℝ, Cell18Cover x y → 0.0000023 < (F x y).re := by
  obtain ⟨F,he⟩ := d17_analytic d
  exact ⟨F,he,fun _ _ hc => cell18_chart he hr hc⟩

theorem cell18_margin (hr : D17Rounding)
    (hx : 0 < x) (hy : 0 < y) (hc : Cell18Cover x y) (ht : t ∈ Icc (1/8:ℝ) (1/4)) :
    0.0000023 < d17Test x y t := by
  have hn := (mul_pos (mul_pos hx hy) (add_pos hx hy)).ne'
  have hl := cell18_off_ties (hr true) hc hn
  have hu := cell18_off_ties (hr false) hc hn
  simp only [d17Fn,d17Order,if_true,Bool.false_eq_true,if_false] at hl hu
  exact (arc18_margin_iff (r := 1/8) (s := 1/4) hx hy (by norm_num) (by norm_num) (by norm_num)
    (by norm_num : 0 ≤ (0.0000023:ℝ))).mpr
      ⟨hl,hu⟩ t ht

theorem cell18_region (hr : D17Rounding)
    (hx : x ∈ Ioc (0:ℝ) (371/192)) (hy : 0 < y) (hs : x+y ≤ 385/96)
    (ht : t ∈ Icc (1/8:ℝ) (1/4)) :
    0.0000023 * (x*y*(x+y))^2 < d16Kernel x y t := by
  have hc := cell18_triangle ⟨hx.1.le,hx.2⟩ hy.le hs
  exact (lt_div_iff₀ (pow_pos (mul_pos (mul_pos hx.1 hy) (add_pos hx.1 hy)) 2)).mp
    (cell18_margin hr hx.1 hy hc ht)

theorem cell18_gain (hr : D17Rounding) (hx : 0 < x) (hy : 0 < y) (hc : Cell18Cover x y)
    (ht : t ∈ Ioo (1/8:ℝ) (1/4)) :
    let G := arc18Left x y (1/8) t (1/4) + arc18Right x y (1/8) t (1/4)
    1 < G ∧ G * 0.0000023 < d17Test x y t := by
  have hu := cell18_margin hr hx hy hc (show (1/8:ℝ) ∈ Icc (1/8:ℝ) (1/4) from ⟨le_rfl,by norm_num⟩)
  have hv := cell18_margin hr hx hy hc (show (1/4:ℝ) ∈ Icc (1/8:ℝ) (1/4) from ⟨by norm_num,le_rfl⟩)
  obtain ⟨hp,hq,hg⟩ := arc18_weights hx hy (by norm_num) ht
  refine ⟨hg,?_⟩
  rw [add_mul]
  exact (add_lt_add (mul_lt_mul_of_pos_left hu hp) (mul_lt_mul_of_pos_left hv hq)).trans
    (arc18_test hx hy (by norm_num) (by norm_num) ht)

end Selection
