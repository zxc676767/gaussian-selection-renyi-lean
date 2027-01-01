import Ball12RootBound

noncomputable section
namespace Selection

def ball12Numer (t x y a b c e f g u v w : ℝ) : ℝ :=
  let z := x+y
  let W := x*y*z
  let C := y*u-z*v+x*w
  let B := (u-v)*y*z
  let D := e*f+f*g+g*e
  let L := g*y^2*(B+C*x)+e*z^2*(B-C*x)+f*x^2*(B-C*(y+y+x))
  let R := W*t*D*(b*c*u*y^2+a*c*v*z^2+a*b*w*x^2)
  a*b*c*L-R

def ball12Denom (x y a b c : ℝ) : ℝ :=
  let W := x*y*(x+y)
  W^2*W*a*b*c

theorem ball12_separate {p q : Ball12} {x y : ℝ} (hx : p.Valid x) (hy : q.Valid y)
    (h : (p.m.natAbs:ℤ)+p.r < (q.m.natAbs:ℤ)-q.r) : |x| < |y| := by
  have h' : (p.m.natAbs:ℝ)+p.r < (q.m.natAbs:ℝ)-q.r := by
    rw [ball12_natAbs,ball12_natAbs,←Int.cast_abs,←Int.cast_abs]
    exact_mod_cast h
  have e := hy
  unfold Ball12.Valid at e
  rw [abs_sub_comm] at e
  have hh := (abs_sub_abs_le_abs_sub _ _).trans e
  rw [←ball12_natAbs] at hh
  have f : |(ball12S:ℝ)*x| < |(ball12S:ℝ)*y| :=
    (hx.estimate.trans_lt h').trans_le (by linarith only [hh])
  rw [abs_mul,abs_mul] at f
  exact lt_of_mul_lt_mul_left f (abs_nonneg _)

theorem ball12_compare {p q : Ball12} {x y t : ℝ} {n : ℕ}
    (hx : p.Valid x) (hy : q.Valid y) (he : x = y*t)
    (h : let z := p.mulZ (10^16)-q.mulZ n
         (z.m.natAbs:ℤ)+z.r < (q.m.natAbs:ℤ)-q.r) :
    |10^16*t-(n:ℝ)| ≤ 1 := by
  have hh := ball12_separate ((hx.mulZ (10^16)).sub (hy.mulZ n)) hy h
  rw [he,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast,mul_assoc,mul_comm t,
    ←mul_sub,abs_mul] at hh
  exact le_of_lt (lt_of_mul_lt_mul_left (hh.trans_eq (mul_one |y|).symm) (abs_nonneg _))

set_option maxHeartbeats 720000 in
theorem ball12_test {d : Bool} {X Y A B C E F G U V W : Ball12}
    {x y a b c e f g u v w t : ℝ} {n : ℕ}
    (hx : X.Valid x) (hy : Y.Valid y) (ha : A.Valid a) (hb : B.Valid b)
    (hc : C.Valid c) (he : E.Valid e) (hf : F.Valid f) (hg : G.Valid g)
    (hu : U.Valid u) (hv : V.Valid v) (hw : W.Valid w)
    (hae : ball12Numer (ball12T d) x y a b c e f g u v w = ball12Denom x y a b c*t)
    (h : ball12Test d X Y A B C E F G U V W n = true) :
    |10^16*t-(n:ℝ)| ≤ 1 := by
  have hz := hx.add hy
  have hW := (hx.mul hy).mul hz
  have hC := ((hy.mul hu).sub (hz.mul hv)).add (hx.mul hw)
  have hB := ((hu.sub hv).mul hy).mul hz
  have hD := ((he.mul hf).add (hf.mul hg)).add (hg.mul he)
  have hL := (((hg.mul hy.sq).mul (hB.add (hC.mul hx))).add
    ((he.mul hz.sq).mul (hB.sub (hC.mul hx)))).add
      ((hf.mul hx.sq).mul (hB.sub (hC.mul ((hy.add hy).add hx))))
  have hR := ((hW.mul (ball12_width d)).mul hD).mul
    (((((hb.mul hc).mul hu).mul hy.sq).add (((ha.mul hc).mul hv).mul hz.sq)).add
      (((ha.mul hb).mul hw).mul hx.sq))
  have hN := (((ha.mul hb).mul hc).mul hL).sub hR
  have hQ := (((hW.sq.mul hW).mul ha).mul hb).mul hc
  simp only [ball12Test,decide_eq_true_eq] at h
  exact ball12_compare hN hQ hae h

end Selection
