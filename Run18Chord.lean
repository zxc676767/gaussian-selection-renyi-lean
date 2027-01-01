import Run18Tight
import Run18Barrier

noncomputable section
open Real Set
namespace Selection

variable {a b c A B C x y t r s P Q : ℝ}
set_option maxHeartbeats 1700000

theorem arc18_weak_sign (ha : b < a) (hb : c < b) (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) (A B C P Q : ℝ) :
    P * (a^t-b^t) + Q * (b^t-c^t) ≤ d16Z a b c A B C x y t ↔
      min12EP a b c x y (A*B*C) (min12U (A*C) (A*B) (B*C) x y - P)
        (min12V (A*C) (A*B) (B*C) x y - Q) t ≤ 0 := by
  let U := min12U (A*C) (A*B) (B*C) x y
  let V := min12V (A*C) (A*B) (B*C) x y
  have he : t * min12EP a b c x y (A*B*C) (U-P) (V-Q) t * b^t =
      P*(a^t-b^t) + Q*(b^t-c^t) - d16Z a b c A B C x y t := by
    have hh := d16_transform ha hb hc hx hy ht A B C
    unfold min12EP at hh ⊢
    rw [min12_F_power ha hb hc ht] at hh ⊢
    unfold U V
    linear_combination hh
  rw [←sub_nonpos,←he]
  have hB := rpow_pos_of_pos (hc.trans hb) t
  exact ⟨fun h => le_of_mul_le_mul_left (by rw [mul_zero];exact le_of_mul_le_mul_right (by rwa [zero_mul]) hB) ht,
    fun h => mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ht.le h) hB.le⟩

theorem arc18_touch_aux (ha : b < a) (hb : c < b) (hc : 0 < c)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hx : 0 < x) (hy : 0 < y) (hl : y*log (a/b) < x*log (b/c))
    (hr : 0 < r) (hs : s ≤ 1) (ht : t ∈ Ioo r s)
    (h1 : P*(a^r-b^r) + Q*(b^r-c^r) ≤ d16Z a b c A B C x y r)
    (h2 : P*(a^s-b^s) + Q*(b^s-c^s) ≤ d16Z a b c A B C x y s) :
    P*(a^t-b^t) + Q*(b^t-c^t) < d16Z a b c A B C x y t := by
  obtain ⟨e,f⟩ := ht
  have ht' := hr.trans e
  apply (d17_barrier_sign ha hb hc hx hy ht' A B C P Q).mpr
  exact arc18_pair ha hb hc hx hy (mul_pos (mul_pos hA hB) hC) hl hr hs
    ((arc18_weak_sign ha hb hc hx hy hr A B C P Q).mp h1)
    ((arc18_weak_sign ha hb hc hx hy (ht'.trans f) A B C P Q).mp h2) ⟨e,f⟩

/-- An exact two-point fit is a strict lower barrier in the interior. -/
theorem arc18_touch (hx : 0 < x) (hy : 0 < y)
    (hr : 0 < r) (hs : s ≤ 1) (ht : t ∈ Ioo r s)
    (h1 : P*(min12A x y ^r-min12B x y ^r) + Q*(min12B x y ^r-min12C x y ^r)
      ≤ d16Kernel x y r)
    (h2 : P*(min12A x y ^s-min12B x y ^s) + Q*(min12B x y ^s-min12C x y ^s)
      ≤ d16Kernel x y s) :
    P*(min12A x y ^t-min12B x y ^t) + Q*(min12B x y ^t-min12C x y ^t)
      < d16Kernel x y t := by
  obtain ⟨hc,hb,ha,hl⟩ := min12_ordered hx hy
  exact arc18_touch_aux ha hb hc (d16_gpos hx hy 0) (d16_gpos hx hy (-x))
    (d16_gpos hx hy (-(x+y))) hx hy hl hr hs ht h1 h2

end Selection
