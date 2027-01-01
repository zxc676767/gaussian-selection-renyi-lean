import D16Z
import Min12Ordered
import Triad11Compact

noncomputable section
open Real Set
namespace Selection

/-- The sign test is a function of two positive gaps and the order shift.
It does not require an entropy level, a price solution or a root finder. -/
def d16Kernel (x y t : ℝ) :=
  let g := deriv (triad11Integral x y)
  d16Z (min12A x y) (min12B x y) (min12C x y)
    (g 0) (g (-x)) (g (-(x+y))) x y t

variable {x y t r s : ℝ}

theorem d16_gpos (hx : 0 < x) (hy : 0 < y) (z : ℝ) :
    0 < deriv (triad11Integral x y) z := by
  let v : Fin 3 → ℝ := ![0,-x,-(x+y)]
  have he : gaussianJ triadLaw v = triad11Integral x y := by
    have h1 : v 1 < v 0 := neg_neg_of_pos hx
    have h2 : v 2 < v 1 := show -(x+y) < -x by linarith only [hy]
    have h := triad11_integral tri8_card (tri8_pos 0) (tri8_pos 1) (tri8_pos 2) rfl h1 h2
    change gaussianJ triadLaw v = triad11Integral (- -x) (-x - -(x+y)) at h
    rwa [neg_neg,show -x - -(x+y) = y by ring] at h
  rw [←he]
  exact gaussianJ_deriv_pos triadLaw_prob v z

theorem d16_kernel_interval (hx : 0 < x) (hy : 0 < y) (hr : 0 < r) (hs : s ≤ 1)
    (ht : t ∈ Icc r s) (h1 : 0 < d16Kernel x y r) (h2 : 0 < d16Kernel x y s) :
    0 < d16Kernel x y t := by
  obtain ⟨hc,hb,ha,hl⟩ := min12_ordered hx hy
  exact d16_interval ha hb hc (d16_gpos hx hy 0) (d16_gpos hx hy (-x))
    (d16_gpos hx hy (-(x+y))) hx hy hl hr hs ht h1 h2

theorem d16_two_checks (hx : 0 < x) (hy : 0 < y)
    (hr : 0 < r) (hs : s ≤ 1) (hrs : r ≤ s) :
    (∀ t ∈ Icc r s, 0 < d16Kernel x y t) ↔
      0 < d16Kernel x y r ∧ 0 < d16Kernel x y s := by
  constructor
  · exact fun h => ⟨h r ⟨le_rfl,hrs⟩,h s ⟨hrs,le_rfl⟩⟩
  exact fun h _ ht => d16_kernel_interval hx hy hr hs ht h.1 h.2

end Selection