import Run18TailMomentData

/-! A dimension-free pair of inequalities for the tail fraction and
the conditional moment. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {q : Fin n → ℝ} {u x h w r m v : ℝ}

theorem tailmoment18_low (s : TailMoment18 u h x w) :
    (1-w*h^u)*x ≤ 1-exp (-(u*h)) := by
  have ht := mul_le_mul_of_nonneg_left (tailmass18_major s.tail.1.le s.cap s.pos) s.weight.1
  have ha := rpow_le_self_of_le_one (sub_nonneg.mpr s.tail.2.le)
    (sub_le_self 1 s.tail.1.le) (le_add_of_nonneg_right s.pos.le)
  linarith only [ht,ha,s.power]

theorem tailmoment18_high (s : TailMoment18 u h x w) (hr : 0 < r) :
    1-exp (-(u*h)) ≤ (1+u-w*r^u)*x+u*r^u*r := by
  have ht := mul_le_mul_of_nonneg_left (tailmass18_minor s.tail.1.le s.pos hr) s.weight.1
  have ha := tailmass18_top (sub_nonneg.mpr s.tail.2.le) s.pos
  have hd := mul_nonneg (sub_nonneg.mpr s.weight.2)
    (mul_nonneg (mul_nonneg s.pos.le (rpow_nonneg hr.le u)) hr.le)
  linarith only [ht,ha,s.power,hd]

theorem tailmoment18_scaled (s : TailMoment18 u h x w) (hr : 0 < r) :
    (1-w*h^u)*(x/r) ≤ (1-exp (-(u*h)))/r ∧
      (1-exp (-(u*h)))/r-u*r^u ≤ (1+u-w*r^u)*(x/r) := by
  constructor
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (tailmoment18_low s) hr.le
  rw [sub_le_iff_le_add,div_le_iff₀ hr,add_mul,mul_assoc,div_mul_cancel₀ _ hr.ne']
  exact tailmoment18_high s hr

end Selection
