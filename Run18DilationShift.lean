import Run18DilationWindow

/-! Translate the two Gaussian tails in opposite roles with an equal
loss of d in each CDF argument. The weight moves to the left. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {m l : ℕ} {x y d a b : ℝ}

theorem dilation18_shift (hm : 0 < m) (hl : m ≤ l) (hd : 0 ≤ d) (x t : ℝ) :
    dilation18Term m l x (x+2*d) (t-d) ≤ exp (-(x*d))*dilation18Term m l x x t := by
  have hw := dilation18_mono hm hl x (sub_le_self t hd)
  have he : gaussianPhi (t-d)*gaussianPhi (-(t-d+(x+2*d))) ≤
      exp (-(x*d))*(gaussianPhi t*gaussianPhi (-(t+x))) := by
    rw [show -(t-d+(x+2*d)) = -(t+x)-d by ring]
    apply (mul_le_mul (gaussianPhi_shift t d hd) (gaussianPhi_shift (-(t+x)) d hd)
      (gaussianPhi_pos _).le (mul_pos (exp_pos _) (gaussianPhi_pos _)).le).trans_eq
    rw [mul_mul_mul_comm,← exp_add,show d*t+d* -(t+x) = -(x*d) by ring]
  unfold dilation18Term
  rw [← mul_assoc (exp _)]
  exact mul_le_mul he hw (dilation18_weight hm hl _ _).1.le
    (mul_pos (exp_pos _) (mul_pos (gaussianPhi_pos _) (gaussianPhi_pos _))).le

theorem dilation18_scale (hm : 0 < m) (hl : m < l) (hx : 0 < x) :
    0 < log ((l:ℝ)/m)/x ∧
      l*exp (-(x*(log ((l:ℝ)/m)/x))) = (m:ℝ) := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hq : (m:ℝ) < l := by exact_mod_cast hl
  have hr := hp.trans hq
  refine ⟨div_pos (log_pos ((one_lt_div hp).mpr hq)) hx,?_⟩
  rw [mul_div_cancel₀ _ hx.ne',exp_neg,exp_log (div_pos hr hp),inv_div,mul_div_cancel₀ _ hr.ne']

end Selection
