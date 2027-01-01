import Bound17Def
import D16Z
import Hessian12Gap

noncomputable section
namespace Selection

set_option maxHeartbeats 1800000 in
theorem bound17_equal {x y a b c : ℝ} (t e f g : ℝ)
    (hx : x*y*(x+y) ≠ 0) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    bound17Numer t x y a b c e f g (a^t) (b^t) (c^t) =
    ball12Denom x y a b c * (d16Z a b c e f g x y t/(x*y*(x+y))^2) := by
  have h₁ : x ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hx)
  have h₂ : y ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hx)
  have h₃ : x+y ≠ 0 := right_ne_zero_of_mul hx
  let W := x*y*(x+y)
  have hs : (a^t-b^t)*y*(x+y) = W*hess12S a b x t := by
    unfold W hess12S
    field_simp
    ring
  have hd : y*a^t-(x+y)*b^t+x*c^t = W*hess12D a b c x y t := by
    unfold W hess12D hess12S
    field_simp
    ring
  have hp : b*c*a^t*y^2+a*c*b^t*(x+y)^2+a*b*c^t*x^2 =
      a*b*c*(a^(t-1)*y^2+b^(t-1)*(x+y)^2+c^(t-1)*x^2) := by
    rw [Real.rpow_sub_one ha.ne',Real.rpow_sub_one hb.ne',Real.rpow_sub_one hc.ne']
    generalize a^t = u
    generalize b^t = v
    generalize c^t = w
    field_simp
    ring
  have he : hess12S b c y t = hess12S a b x t-(x+y)*hess12D a b c x y t := by
    rw [hess12D,mul_div_cancel₀ _ h₃]
    ring
  have hv : d16Z a b c e f g x y t =
      let r := hess12S a b x t
      let s := hess12S b c y t
      let d := hess12D a b c x y t
      f*g*y^2*(r+x*d-t*a^(t-1)*e) +
        e*g*(x+y)^2*(r-x*d-t*b^(t-1)*f) + e*f*x^2*(s-y*d-t*c^(t-1)*g) := rfl
  unfold bound17Numer ball12Denom
  rw [hv]
  dsimp only
  rw [hs,hd,hp,he]
  generalize hess12S a b x t = s
  generalize hess12D a b c x y t = d
  have hW : W ≠ 0 := hx
  change _ = W^2*W*a*b*c*(_/W^2)
  rw [show W^2*W*a*b*c = (W*a*b*c)*W^2 by ring,mul_assoc (W*a*b*c) (W^2),
    mul_div_cancel₀ _ (pow_ne_zero 2 hW)]
  unfold W
  ring

end Selection
