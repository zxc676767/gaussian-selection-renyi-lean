import Run18Field

/-! Arbitrary two-term corrections and nonnegative levels. -/
noncomputable section
open Real Set
namespace Selection

def arc18Residual (x y P Q t : ℝ) :=
  d16Kernel x y t - (P * (min12A x y ^ t - min12B x y ^ t) +
    Q * (min12B x y ^ t - min12C x y ^ t))

variable {x y r t s P Q M : ℝ}

theorem arc18_residual (hx : 0 < x) (hy : 0 < y) (P Q : ℝ)
    (hr : 0 < r) (hs : s ≤ 1) (ht : t ∈ Ioo r s) :
    arc18Left x y r t s * arc18Residual x y P Q r +
      arc18Right x y r t s * arc18Residual x y P Q s < arc18Residual x y P Q t := by
  obtain ⟨hc,hb,ha,_⟩ := min12_ordered hx hy
  obtain ⟨_,_,he,hf⟩ := arc18_fit hc hb ha hr ht.1 ht.2
  have hm := arc18_field hx hy hr hs ht
  unfold arc18Residual
  unfold arc18Left arc18Right at hm ⊢
  rw [←he,←hf]
  linarith only [hm]

theorem arc18_superlevel (hx : 0 < x) (hy : 0 < y)
    (hr : 0 < r) (hs : s ≤ 1) (ht : t ∈ Ioo r s)
    (hM : 0 ≤ M) (hu : M ≤ arc18Residual x y P Q r)
    (hv : M ≤ arc18Residual x y P Q s) : M < arc18Residual x y P Q t := by
  obtain ⟨hp,hq,hg⟩ := arc18_weights hx hy hr ht
  refine lt_of_le_of_lt ?_ (arc18_residual hx hy P Q hr hs ht)
  calc
    _ ≤ (arc18Left x y r t s + arc18Right x y r t s)*M := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hg.le hM
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hu hp.le) (mul_le_mul_of_nonneg_left hv hq.le)

end Selection
