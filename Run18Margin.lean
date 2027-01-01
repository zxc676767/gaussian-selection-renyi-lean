import Run18Barrier

/-! Strict interior dominance and exact minima over a closed interval.
The interpolation is analytic, independent of grid enclosures. -/
noncomputable section
open Real Set
namespace Selection

variable {x y r s t M : ℝ}

theorem arc18_minimum (hx : 0 < x) (hy : 0 < y) (hr : 0 < r)
    (hs : s ≤ 1) (hrs : r ≤ s)
    (h1 : 0 < d16Kernel x y r) (h2 : 0 < d16Kernel x y s) :
    IsLeast (d16Kernel x y '' Icc r s) (min (d16Kernel x y r) (d16Kernel x y s)) ∧
    ∀ t ∈ Ioo r s, min (d16Kernel x y r) (d16Kernel x y s) < d16Kernel x y t := by
  have hi (t : ℝ) (ht : t ∈ Ioo r s) :=
    arc18_kernel hx hy hr hs ht (lt_min h1 h2) (min_le_left _ _) (min_le_right _ _)
  refine ⟨⟨?_,?_⟩,hi⟩
  · rcases le_total (d16Kernel x y r) (d16Kernel x y s) with h|h
    · exact ⟨r,⟨le_rfl,hrs⟩,(min_eq_left h).symm⟩
    exact ⟨s,⟨hrs,le_rfl⟩,(min_eq_right h).symm⟩
  rintro _ ⟨t,ht,rfl⟩
  rcases ht.1.eq_or_lt with e|e
  · rw [←e];exact min_le_left _ _
  rcases ht.2.eq_or_lt with f|f
  · rw [f];exact min_le_right _ _
  exact (hi t ⟨e,f⟩).le

theorem arc18_margin_iff (hx : 0 < x) (hy : 0 < y)
    (hr : 0 < r) (hs : s ≤ 1) (hrs : r ≤ s) (hM : 0 ≤ M) :
    (∀ t ∈ Icc r s, M < d17Test x y t) ↔
      M < d17Test x y r ∧ M < d17Test x y s := by
  refine ⟨fun h => ⟨h _ ⟨le_rfl,hrs⟩,h _ ⟨hrs,le_rfl⟩⟩,?_⟩
  rintro ⟨h1,h2⟩ t ht
  have hz := pow_pos (mul_pos (mul_pos hx hy) (add_pos hx hy)) 2
  simp only [d17Test,lt_div_iff₀ hz] at h1 h2 ⊢
  exact arc18_interval hx hy hr hs ht (mul_nonneg hM hz.le) h1 h2

theorem arc18_margin (hr : D17Rounding) (hx : x ∈ Ioc (0:ℝ) (23/12))
    (hy : y ∈ Ioc (0:ℝ) 4) (hs : x+y < 4) (ht : t ∈ Icc (1/8:ℝ) (1/4)) :
    0.00000037 < d17Test x y t := by
  obtain ⟨h1,h2⟩ := d17_quantitative_endpoints hr hx hy hs
  have hz := pow_pos (mul_pos (mul_pos hx.1 hy.1) (add_pos hx.1 hy.1)) 2
  exact (lt_div_iff₀ hz).mpr
    (arc18_interval hx.1 hy.1 (by norm_num) (by norm_num) ht (by positivity) h1 h2)

end Selection

