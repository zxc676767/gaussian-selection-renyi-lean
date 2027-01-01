import Run18Chord
import Run18Weights

/-! Strict weighted interpolation of the unnormalized Gaussian kernel.
The conclusion holds even for signed endpoint values. -/
noncomputable section
open Real Set
namespace Selection

def arc18Left (x y r t s : ℝ) := arc18L (min12A x y) (min12B x y) (min12C x y) r t s
def arc18Right (x y r t s : ℝ) := arc18R (min12A x y) (min12B x y) (min12C x y) r t s

variable {x y r s t : ℝ}

theorem arc18_weights (hx : 0 < x) (hy : 0 < y)
    (hr : 0 < r) (ht : t ∈ Ioo r s) :
    0 < arc18Left x y r t s ∧ 0 < arc18Right x y r t s ∧
      1 < arc18Left x y r t s + arc18Right x y r t s := by
  obtain ⟨hc,hb,ha,_⟩ := min12_ordered hx hy
  obtain ⟨hp,hq,_⟩ := arc18_fit hc hb ha hr ht.1 ht.2
  exact ⟨hp,hq,arc18_gain hc hb ha (d17_top_mass hx hy).2 hr ht.1 ht.2⟩

theorem arc18_field (hx : 0 < x) (hy : 0 < y)
    (hr : 0 < r) (hs : s ≤ 1) (ht : t ∈ Ioo r s) :
    arc18Left x y r t s * d16Kernel x y r +
      arc18Right x y r t s * d16Kernel x y s < d16Kernel x y t := by
  obtain ⟨hc,hb,ha,_⟩ := min12_ordered hx hy
  obtain ⟨_,_,he,hf⟩ := arc18_fit hc hb ha hr ht.1 ht.2
  obtain ⟨P,Q,hP,hQ⟩ := arc18_solve (arc18_det hc hb ha hr (ht.1.trans ht.2))
    (d16Kernel x y r) (d16Kernel x y s)
  have hh := arc18_touch hx hy hr hs ht hP.le hQ.le
  apply lt_of_eq_of_lt _ hh
  rw [←hP,←hQ,←he,←hf]
  unfold arc18Left arc18Right
  ring

theorem arc18_test (hx : 0 < x) (hy : 0 < y)
    (hr : 0 < r) (hs : s ≤ 1) (ht : t ∈ Ioo r s) :
    arc18Left x y r t s * d17Test x y r +
      arc18Right x y r t s * d17Test x y s < d17Test x y t := by
  have hz := pow_pos (mul_pos (mul_pos hx hy) (add_pos hx hy)) 2
  unfold d17Test
  rw [←mul_div_assoc,←mul_div_assoc,←add_div]
  exact (div_lt_div_iff_of_pos_right hz).mpr (arc18_field hx hy hr hs ht)

end Selection
