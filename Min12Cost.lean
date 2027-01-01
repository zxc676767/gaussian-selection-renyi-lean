import Min12Tangent
import Min12Exponent

noncomputable section
open Set Real MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace Selection

variable {a b c x y p q β T : ℝ}

def min12Cost (a b c x y : ℝ) := y^2/a+(x+y)^2/b+x^2/c
def min12Tilt (a c x y : ℝ) := x*(y^2/a)-y*(x^2/c)
def min12Loss (a b c x y d : ℝ) :=
  min12Lambda x (log (a/b)) d * min12Cost a b c x y+d*min12Tilt a c x y

theorem min12_cost_pos (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hx : 0 < x) (hy : 0 < y) :
    0 < min12Cost a b c x y := by unfold min12Cost;positivity

theorem min12_tilt_upper (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hx : 0 < x) (hy : 0 < y) :
    min12Tilt a c x y*(1+exp (log (a/b))) ≤ min12Cost a b c x y*x := by
  unfold min12Tilt min12Cost
  rw [exp_log (div_pos ha hb)]
  have he : x*(y^2/a)*(a/b) = x*(y^2/b) := by field_simp
  linarith only [he,mul_nonneg (show 0 ≤ y*(x^2/c) by positivity)
    (show 0 ≤ 1+a/b by positivity),show 0 ≤ x*(x^2/c) by positivity,
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ hy.le (show y ≤ x+y by linarith only [hx]) 2) hb.le) hx.le]

theorem min12_loss_mono {d : ℝ} (ha : b < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) (hd : 0 < d) (h : d ≤ β) (hu : β ≤ 1) :
    min12Loss a b c x y β ≤ min12Loss a b c x y d :=
  min12_lambda_cost hx (log_pos ((one_lt_div hb).mpr ha))
    (min12_cost_pos (hb.trans ha) hb hc hx hy)
    (min12_tilt_upper (hb.trans ha) hb hc hx hy) hd h hu

theorem min12_power_order (ha : b < a) (hb : 0 < b) (hc : 0 < c)
    (hx : x = T*a^β - T*b^β) (hy : y = T*b^β - T*c^β)
    (hβ : 0 < β) :
    min12Signal x y (log (a/b)) (log (b/c)) β = 0 ∧
      min12Lambda x (log (a/b)) β = T*b^β*β := by
  have ha' := hb.trans ha
  have hu : T*b^β*(exp (β*log (a/b))-1) = x := by
    rw [mul_comm β,← rpow_def_of_pos (div_pos ha' hb),
      div_rpow ha'.le hb.le,hx,mul_sub,mul_assoc T,
      mul_div_cancel₀ _ (rpow_pos_of_pos hb β).ne']
    ring
  have hv : T*b^β*(exp (β*(-log (b/c)))-1) = -y := by
    rw [← log_inv,inv_div,mul_comm β,← rpow_def_of_pos (div_pos hc hb),
      div_rpow hc.le hb.le,hy,mul_sub,mul_assoc T,
      mul_div_cancel₀ _ (rpow_pos_of_pos hb β).ne']
    ring
  constructor
  · unfold min12Signal
    rw [← hu,show y = -(T*b^β*(exp (β*(-log (b/c)))-1)) by linarith only [hv]]
    ring
  have hh : 0 < exp (β*log (a/b))-1 :=
    sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos hβ (log_pos ((one_lt_div hb).mpr ha))))
  rw [min12Lambda,div_eq_iff hh.ne']
  linarith only [congrArg (β*·) hu]

theorem min12_loss_eq (ha : b < a) (hb : 0 < b) (hc : 0 < c)
    (hx : x = T*a^β - T*b^β) (hy : y = T*b^β - T*c^β)
    (hβ : 0 < β) :
    min12Loss a b c x y β =
      T*β*(a^(β-1)*y^2+c^(β-1)*x^2+b^(β-1)*(x+y)^2) := by
  have hu := (min12_power_order ha hb hc hx hy hβ).2
  rw [min12Loss,hu,rpow_sub_one (hb.trans ha).ne',rpow_sub_one hc.ne',rpow_sub_one hb.ne']
  unfold min12Cost min12Tilt
  linear_combination (β*(y^2/a))*hx-(β*(x^2/c))*hy

end Selection
