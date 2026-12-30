import TriadLarge
import EndpointBounds

/-! In the narrow first gap, cancellation leaves a quadratic term.
The exponential bound on the second gap dominates this term. -/
noncomputable section
open Real
namespace Profiles

theorem cone_numeric {x y q β p d A B : ℝ} (hx : 0 < x) (hx' : x ≤ 0.1)
    (hy : 0 < y) (hq : 16 ≤ q) (hy' : 2.5*y ≤ q) (hb : β ≤ 1/4)
    (hp : 0 ≤ p) (hp' : p ≤ 1.31*x) (hd : d ≤ 1.3*x)
    (hA : 0.05 ≤ A) (hB : (1-p)*d ≤ exp (-((1-β)*p))*B) :
    (1+y/x)^2*d < exp ((1-β)*q)*A + (y/x)^2 * exp (-((1-β)*p))*B := by
  have hqp : 0 < q := by linarith
  have he := (Selection.triad_exp_tail hq).trans_le (exp_le_exp.mpr
    (show 3*q/4 ≤ (1-β)*q by linarith [mul_le_mul_of_nonneg_right hb hqp.le]))
  have hyq : y ≤ q := by linarith
  have hsq : q ≤ q^2 := by nlinarith
  have hz : 1.3*(x+2*y+1.55*y^2) < exp ((1-β)*q)*0.05 := by
    linarith only [hx',hq,he,hyq,hsq,pow_le_pow_left₀ hy.le hyq 2]
  rw [mul_assoc ((y/x)^2)]
  exact endDefect _ _ _ _ _ _ hB
    ((threeCancellation x y p d hx hy.le hp (by linarith) hd).trans_lt hz)
    (mul_le_mul_of_nonneg_left hA (exp_pos _).le)

end Profiles
