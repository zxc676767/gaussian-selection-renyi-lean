import Min12Function
import Min12Canonical

noncomputable section
open Set Real MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace Selection

variable {x y p q β : ℝ}

theorem min12_lambda_pos (hx : 0 < x) (hp : 0 < p) (ht : 0 < β) :
    0 < min12Lambda x p β :=
  div_pos (mul_pos ht hx) (sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos ht hp)))

theorem min12_lambda_pair (hx : 0 < x) (hp : 0 < p) (ht : 0 < β)
    (hz : min12Signal x y p q β = 0) :
    min12Lambda x p β * (exp (β*p)-1) = β*x ∧
      min12Lambda x p β * (exp (β*(-q))-1) = -(β*y) := by
  have h₁ : min12Lambda x p β * (exp (β*p)-1) = β*x :=
    div_mul_cancel₀ _ (sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos ht hp))).ne'
  refine ⟨h₁,mul_left_cancel₀ hx.ne' ?_⟩
  unfold min12Signal at hz
  linear_combination (min12Lambda x p β)*hz - y*h₁

theorem min12_J_eval {z w r : ℝ} (hz : z ≠ 0) (ht : 0 < β)
    (hw : w*(exp (β*z)-1) = β*r) (u : ℝ) :
    w*(u*z*min12J (β*z)) = u*r := by
  rw [min12J,←mul_div_assoc,←mul_div_assoc,div_eq_iff (mul_ne_zero ht.ne' hz)]
  linear_combination (u*z)*hw

theorem min12_F_identity (hx : 0 < x) (hp : 0 < p) (hq : 0 < q) (ht : 0 < β)
    (hz : min12Signal x y p q β = 0) (A B C U V : ℝ) :
    min12Lambda x p β * min12F A B C U V p q β =
      min12Lambda x p β*(A+B+C)+β*(x*A-y*B)-(x*U+y*V) := by
  obtain ⟨hu,hv⟩ := min12_lambda_pair hx hp ht hz
  have h₁ := min12_J_eval hp.ne' ht hu U
  rw [←mul_neg] at hv
  have h₂ := min12_J_eval (neg_ne_zero.mpr hq.ne') ht hv (-V)
  rw [neg_mul_neg,neg_mul_neg] at h₂
  unfold min12F min12Piece
  linear_combination A*hu + B*hv - h₁ - h₂

def min12Trial (a b c x y e f g U V t : ℝ) :=
  let D := min12Det e f g
  min12F (D*(y^2/a)) (D*(x^2/c)) (D*((x+y)^2/b)) U V (log (a/b)) (log (b/c)) t

set_option maxHeartbeats 500000 in
theorem min12_trial_identity {a b c U V : ℝ} (ha : b < a) (hb : c < b) (hc : 0 < c)
    (hx : 0 < x) (ht : 0 < β) (hz : min12Score a b c x y β = 0)
    (hu : x*U+y*V = min12Numer (min12X x y) (min12Y x y) (min12Z x y) x y) :
    min12Lambda x (log (a/b)) β *
      min12Trial a b c x y (min12X x y) (min12Y x y) (min12Z x y) U V β =
      -min12Surplus a b c x y β := by
  have hp := log_pos ((one_lt_div (hc.trans hb)).mpr ha)
  have hq := log_pos ((one_lt_div hc).mpr hb)
  dsimp only [min12Trial]
  rw [min12_F_identity hx hp hq ht hz,hu]
  unfold min12Surplus min12Loss min12Cost min12Tilt
  ring

end Selection
