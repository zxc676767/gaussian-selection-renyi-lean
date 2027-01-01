import Bound17Core
import Ball12Residual
import D17Bound

namespace Selection
noncomputable section

def bound17Numer (t x y a b c e f g u v w : ℝ) : ℝ :=
  let z := x+y
  let W := x*y*z
  let C := y*u-z*v+x*w
  let B := (u-v)*y*z
  let D := e*f*g
  let L := (f*g)*y^2*(B+C*x)+(e*g)*z^2*(B-C*x)+(e*f)*x^2*(B-C*(y+y+x))
  let R := W*t*D*(b*c*u*y^2+a*c*v*z^2+a*b*w*x^2)
  a*b*c*L-R

theorem bound17_width (d : Bool) : (bound17Width d).Valid (d17Order d) := by
  cases d <;> norm_num [d17Order,bound17Width,Ball12.Valid,ball12S]

theorem bound17_power {p : Ball12} {v : ℝ} {u : ℕ} (hp : p.Valid v) (hv : 0 < v)
    (hb : ball12Brackets p u = true) (d : Bool) :
    (bound17Power d u).Valid (v ^ d17Order d) := by
  have h := ball12_root hp hv hb
  cases d
  · exact ball12_power hp hv hb false
  · have h2 := h.sq
    rw [←Real.rpow_mul_natCast hv.le,show (1:ℝ)/16*(2:ℕ) = 1/8 by norm_num] at h2
    exact h2

end
end Selection
