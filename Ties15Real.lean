import Disk12Hessian
import Hessian12Gap

noncomputable section
open Complex
namespace Selection

def trace15 (x y t : ℝ) : Disk12Data :=
  let a := min12A x y
  let b := min12B x y
  let c := min12C x y
  let e := min12X x y
  let f := min12Y x y
  let g := min12Z x y
  let k := t * min12Det e f g
  ⟨![(a^t:ℝ),(b^t:ℝ),(c^t:ℝ)],![g,e,f],
    ![(k*a^(t-1):ℝ),(k*b^(t-1):ℝ),(k*c^(t-1):ℝ)]⟩

set_option maxHeartbeats 1000000 in
theorem trace15_clear {x y : ℝ} (t : ℝ) (hn : x*y*(x+y) ≠ 0) :
    disk12HN x y (trace15 x y t) = disk12W x y ^ 3 * (hess12Test x y t : ℂ) := by
  let a := min12A x y
  let b := min12B x y
  let c := min12C x y
  let e := min12X x y
  let f := min12Y x y
  let g := min12Z x y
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
  · have h : (x*y*(x+y))^2*hess12Test x y t = hess12Gap a b c e f g x y t :=
      mul_div_cancel₀ _ (pow_ne_zero 2 hn)
    rw [disk12W,←ofReal_add,←ofReal_mul,←ofReal_mul,←ofReal_pow,←ofReal_mul,h]
    unfold disk12HG hess12Gap
    simp [trace15,a,b,c,e,f,g]
    ring

end Selection
