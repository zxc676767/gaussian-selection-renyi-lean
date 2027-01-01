import D17Trace

noncomputable section
open Complex
namespace Selection

def d17Test (x y t : ℝ) := d16Kernel x y t / (x*y*(x+y))^2

set_option maxHeartbeats 1000000 in
theorem d17_clear {x y : ℝ} (t : ℝ) (hn : x*y*(x+y) ≠ 0) :
    disk12HN x y (d17Trace x y t) = disk12W x y ^ 3 * (d17Test x y t : ℂ) := by
  let a := min12A x y
  let b := min12B x y
  let c := min12C x y
  have h₁ : x ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hn)
  have h₂ : y ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hn)
  have h₃ : x+y ≠ 0 := right_ne_zero_of_mul hn
  apply Eq.symm
  apply disk12_h_clear (s := ↑(hess12S a b x t)) (D := ↑(hess12D a b c x y t))
  · change (x:ℂ)*↑(hess12S a b x t) = ↑(a^t:ℝ)-↑(b^t:ℝ)
    rw [←ofReal_mul,←ofReal_sub,hess12S,mul_div_cancel₀ _ h₁]
  · change (x:ℂ)*y*(x+(y:ℂ))*↑(hess12D a b c x y t) =
      (y:ℂ)*↑(a^t:ℝ)-(x+(y:ℂ))*↑(b^t:ℝ)+(x:ℂ)*↑(c^t:ℝ)
    have h : x*y*(x+y)*hess12D a b c x y t = y*a^t-(x+y)*b^t+x*c^t := by
      unfold hess12D hess12S
      field_simp
      ring
    simpa only [ofReal_add,ofReal_sub,ofReal_mul] using congrArg Complex.ofReal h
  · have h : (x*y*(x+y))^2*d17Test x y t = d16Kernel x y t :=
      mul_div_cancel₀ _ (pow_ne_zero 2 hn)
    have he : hess12S b c y t = hess12S a b x t-(x+y)*hess12D a b c x y t := by
      rw [hess12D,mul_div_cancel₀ _ h₃]
      ring
    rw [disk12W,←ofReal_add,←ofReal_mul,←ofReal_mul,←ofReal_pow,←ofReal_mul,h]
    let g := deriv (triad11Integral x y)
    change (d16Z a b c (g 0) (g (-x)) (g (-(x+y))) x y t:ℂ) = _
    have eq : d16Z a b c (g 0) (g (-x)) (g (-(x+y))) x y t =
        let A := g 0
        let B := g (-x)
        let C := g (-(x+y))
        let r := hess12S a b x t
        let s := hess12S b c y t
        let w := hess12D a b c x y t
        B*C*y^2*(r+x*w-t*a^(t-1)*A) +
          A*C*(x+y)^2*(r-x*w-t*b^(t-1)*B) + A*B*x^2*(s-y*w-t*c^(t-1)*C) := rfl
    dsimp only at eq
    rw [eq,he]
    simp [disk12HG,d17Trace,a,b,c,g]
    ring

end Selection