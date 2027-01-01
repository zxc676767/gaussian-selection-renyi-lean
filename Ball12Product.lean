import Ball12Bounds

noncomputable section
namespace Selection

theorem ball12_round {a b : ℤ} (hb : 0 < b) :
    |(a:ℝ)/b - (↑(a/b):ℝ)| ≤ 1 := by
  have h := ball12_div (a := a) hb
  rw [abs_of_nonneg (sub_nonneg.mpr h.1)]
  linarith only [h.2]

namespace Ball12

variable {A B : Ball12} {x y : ℝ}

theorem Valid.times_aux (hx : A.Valid x) (hy : B.Valid y) :
    |(ball12S:ℝ)*(x*y)-(A.m:ℝ)*B.m/ball12S| ≤
    (((A.m.natAbs:ℝ)+A.r)*B.r + (B.m.natAbs:ℝ)*A.r)/ball12S := by
  have h0 := ball12_pos
  have h : (ball12S:ℝ)*(x*y)-(A.m:ℝ)*B.m/ball12S =
      ((ball12S:ℝ)*x*((ball12S:ℝ)*y-B.m) + B.m*((ball12S:ℝ)*x-A.m))/ball12S := by
    field_simp
    ring
  rw [h,abs_div,abs_of_pos h0]
  apply div_le_div_of_nonneg_right _ h0.le
  apply (abs_add _ _).trans
  rw [abs_mul,abs_mul (B.m:ℝ),ball12_natAbs B.m]
  exact add_le_add (mul_le_mul hx.estimate hy (abs_nonneg _)
      ((abs_nonneg _).trans hx.estimate)) (mul_le_mul_of_nonneg_left hx (abs_nonneg _))

theorem Valid.mul (hx : A.Valid x) (hy : B.Valid y) : (A*B).Valid (x*y) := by
  let a := ((A.m.natAbs:ℤ)+A.r)*B.r + (B.m.natAbs:ℤ)*A.r
  have h : 0 < ball12S := by norm_num [ball12S]
  have hf := (ball12_div (a := a) h).2
  have hg := ball12_round (a := A.m*B.m) h
  rw [Int.cast_mul] at hg
  have he := hx.times_aux hy
  have hf' : (a:ℝ) = ((A.m.natAbs:ℝ)+A.r)*B.r+(B.m.natAbs:ℝ)*A.r := by
    simp only [a,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  rw [← hf'] at he
  change |(ball12S:ℝ)*(x*y) - (↑(A.m*B.m/ball12S):ℝ)| ≤ (↑(a/ball12S+2):ℝ)
  rw [Int.cast_add,Int.cast_ofNat]
  apply le_trans (abs_sub_le _ ((A.m:ℝ)*B.m/ball12S) _)
  linarith only [he,hg,hf]

theorem Valid.sq (hx : A.Valid x) : A.sq.Valid (x^2) := by
  rw [pow_two]
  exact hx.mul hx

theorem Valid.quarter (hx : A.Valid x) : A.quarter.Valid (x^4) := by
  rw [show x^4 = (x^2)^2 by ring]
  exact hx.sq.sq

end Ball12

theorem ball12_x (z : ℤ) : (ball12X z).Valid ((z:ℝ)/192) := by
  simp only [Ball12.Valid,ball12X,ball12S]
  push_cast
  ring_nf
  simp

theorem ball12_third : ball12Third.Valid (1/3) := by
  norm_num [Ball12.Valid,ball12Third,ball12S]

theorem ball12_ratio (p m : ℕ) :
    (ball12Ratio p m).Valid (((p:ℝ)-m)/(442368^159*(Nat.factorial 320:ℝ))) := by
  have h := ball12_round (a := ((p:ℤ)-m)*ball12S)
    (b := (442368:ℤ)^159*(Nat.factorial 320:ℤ)) (by positivity)
  simp only [Ball12.Valid,ball12Ratio,Int.cast_one]
  rw [← mul_div_assoc,mul_comm (ball12S:ℝ)]
  simpa only [Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_pow,Int.cast_ofNat] using h

end Selection
