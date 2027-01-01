import Gauss15Tail
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
open MeasureTheory
namespace Selection

theorem phase15_cosh (x : ℝ) : x^2 ≤ (Real.sinh x)^2 := by
  rcases le_total 0 x with h|h
  · exact pow_le_pow_left₀ h (Real.self_le_sinh_iff.mpr h) _
  have e := Real.self_le_sinh_iff.mpr (neg_nonneg.mpr h)
  rw [Real.sinh_neg] at e
  nlinarith

theorem phase15_scalar (x : ℝ) :
    5 ≤ Real.cos x + 2*(Real.exp (x/2)+Real.exp (-(x/2))) := by
  have h : Real.cosh (x/2) = Real.cosh (x/4)^2 + Real.sinh (x/4)^2 := by
    simpa only [show 2*(x/4) = x/2 by ring] using Real.cosh_two_mul (x/4)
  rw [Real.cosh_eq] at h
  linarith only [h,Real.cosh_sq_sub_sinh_sq (x/4),phase15_cosh (x/4),
    show 1-x^2/2 ≤ Real.cos x from Real.one_sub_sq_div_two_le_cos]

def phase15W (x : ℝ) (z : ℂ) := Complex.exp (x*z)

def Phase15Good (F : ℂ → ℂ) := ∀ x : ℝ,
  5*(F 0).re ≤ (phase15W x Complex.I * F Complex.I).re +
    2*((phase15W x (1/2)*F (1/2)).re + (phase15W x (-(1/2))*F (-(1/2))).re)

open Complex in
theorem phase15_one : Phase15Good (fun _ => 1) := by
  intro x
  have hp : phase15W x (1/2) = Real.exp (x/2) := by
    rw [phase15W,Complex.ofReal_exp,Complex.ofReal_div,Complex.ofReal_ofNat,mul_one_div]
  have hm : phase15W x (-(1/2)) = Real.exp (-(x/2)) := by
    rw [phase15W,mul_neg,mul_one_div,ofReal_exp,ofReal_neg,ofReal_div,ofReal_ofNat]
  simp only [hp,hm,mul_one,ofReal_re,one_re]
  rw [phase15W,exp_ofReal_mul_I_re]
  simpa only [mul_one] using phase15_scalar x

theorem phase15_add (x y : ℝ) (z : ℂ) :
    phase15W x z * phase15W y z = phase15W (x+y) z := by
  simp [phase15W,add_mul,Complex.exp_add]

theorem Phase15Good.shift {F : ℂ → ℂ} (h : Phase15Good F) (y : ℝ) :
    Phase15Good (fun z => phase15W y z*F z) := by
  intro x
  have h0 : phase15W y 0 = 1 := by simp [phase15W]
  simp only [h0,one_mul,←mul_assoc,phase15_add]
  exact h (x+y)

theorem Phase15Good.scale {F : ℂ → ℂ} (h : Phase15Good F) {a : ℝ} (ha : 0 ≤ a) :
    Phase15Good (fun z => (a:ℂ)*F z) := by
  intro x
  have hm (z : ℂ) : ((a:ℂ)*z).re = a*z.re := by simp
  simp only [mul_left_comm (phase15W _ _) (a:ℂ),hm]
  linarith only [mul_le_mul_of_nonneg_left (h x) ha]

end Selection