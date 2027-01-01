import D16Kernel

noncomputable section
open Real Set
namespace Selection

/-- A division-free signed numerator. The inputs u,v,w are the powered
masses, A,B,C are derivatives, and k is eight times the order shift. -/
def d16Poly (a b c A B C x y u v w k : ℝ) :=
  let V := x*y*(x+y)
  let R := (u-v)*y*(x+y)
  let S := (v-w)*x*(x+y)
  let D := (u-v)*y-(v-w)*x
  B*C*y^2*(8*a*(R+x*D)-k*u*A*V)*b*c +
    A*C*(x+y)^2*(8*b*(R-x*D)-k*v*B*V)*a*c +
    A*B*x^2*(8*c*(S-y*D)-k*w*C*V)*a*b

variable {a b c x y : ℝ}

set_option maxHeartbeats 2500000 in
theorem d16_poly_id (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) (A B C t : ℝ) :
    d16Poly a b c A B C x y (a^t) (b^t) (c^t) (8*t) =
      (8*a*b*c*(x*y*(x+y))) * d16Z a b c A B C x y t := by
  let V := x*y*(x+y)
  let r := (a^t-b^t)/x
  let s := (b^t-c^t)/y
  have hxy := add_pos hx hy
  have h1 : (a^t-b^t)*y*(x+y) = V*r := by
    dsimp only [V,r]
    field_simp
    ring
  have h2 : (b^t-c^t)*x*(x+y) = V*s := by
    dsimp only [V,s]
    field_simp
    ring
  have h3 : (a^t-b^t)*y-(b^t-c^t)*x = V*((r-s)/(x+y)) := by
    dsimp only [V,r,s]
    field_simp
    ring
  have hh (p : ℝ) (hp : 0 < p) : p*p^(t-1) = p^t := by
    rw [rpow_sub_one hp.ne',mul_div_cancel₀ _ hp.ne']
  dsimp only [d16Poly,d16Z]
  rw [h1,h2,h3]
  dsimp only [V,r,s]
  linear_combination
    8*t*A*B*C*x*y*(x+y)*y^2*b*c * hh a ha +
    8*t*A*B*C*x*y*(x+y)*(x+y)^2*a*c * hh b hb +
    8*t*A*B*C*x*y*(x+y)*x^2*a*b * hh c hc

theorem d16_power_eighth {u : ℝ} (ha : 0 < a) (hu : 0 < u) (he : u^8 = a) :
    u = a^((1:ℝ)/8) := by
  have h : (a^((1:ℝ)/8))^8 = a := by
    rw [← Real.rpow_mul_natCast ha.le,show (1:ℝ)/8*(8:ℕ) = 1 by norm_num,Real.rpow_one]
  exact (pow_left_inj₀ hu.le (rpow_pos_of_pos ha _).le (by decide : (8:ℕ) ≠ 0)).mp (he.trans h.symm)

theorem d16_poly_sign (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) (A B C t : ℝ) :
    0 < d16Z a b c A B C x y t ↔
      0 < d16Poly a b c A B C x y (a^t) (b^t) (c^t) (8*t) := by
  rw [d16_poly_id ha hb hc hx hy]
  have h : 0 < 8*a*b*c*(x*y*(x+y)) := by positivity
  exact ⟨mul_pos h,fun hp => pos_of_mul_pos_right hp h.le⟩

end Selection