import Bound17Def

noncomputable section
namespace Selection

theorem bound17_compare {p q : Ball12} {x y t : ℝ} {n : ℕ}
    (hx : p.Valid x) (hy : q.Valid y) (he : x = y*t)
    (h : let z := p.mulZ (10^10)-q.mulZ n
         (z.m.natAbs:ℤ)+z.r < (q.m.natAbs:ℤ)-q.r) :
    |10^10*t-(n:ℝ)| ≤ 1 := by
  have hh := ball12_separate ((hx.mulZ (10^10)).sub (hy.mulZ n)) hy h
  rw [he,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast,mul_assoc,mul_comm t,
    ←mul_sub,abs_mul] at hh
  exact le_of_lt (lt_of_mul_lt_mul_left (hh.trans_eq (mul_one |y|).symm) (abs_nonneg _))

set_option maxHeartbeats 720000 in
theorem bound17_test {d : Bool} {X Y A B C E F G U V W : Ball12}
    {x y a b c e f g u v w t : ℝ} {n : ℕ}
    (hx : X.Valid x) (hy : Y.Valid y) (ha : A.Valid a) (hb : B.Valid b)
    (hc : C.Valid c) (he : E.Valid e) (hf : F.Valid f) (hg : G.Valid g)
    (hu : U.Valid u) (hv : V.Valid v) (hw : W.Valid w)
    (hae : bound17Numer (d17Order d) x y a b c e f g u v w = ball12Denom x y a b c*t)
    (h : bound17Test d X Y A B C E F G U V W n = true) :
    |10^10*t-(n:ℝ)| ≤ 1 := by
  have hz := hx.add hy
  have hW := (hx.mul hy).mul hz
  have hC := ((hy.mul hu).sub (hz.mul hv)).add (hx.mul hw)
  have hB := ((hu.sub hv).mul hy).mul hz
  have hD := (he.mul hf).mul hg
  have hL := ((((hf.mul hg).mul hy.sq).mul (hB.add (hC.mul hx))).add
    (((he.mul hg).mul hz.sq).mul (hB.sub (hC.mul hx)))).add
      (((he.mul hf).mul hx.sq).mul (hB.sub (hC.mul ((hy.add hy).add hx))))
  have hR := ((hW.mul (bound17_width d)).mul hD).mul
    (((((hb.mul hc).mul hu).mul hy.sq).add (((ha.mul hc).mul hv).mul hz.sq)).add
      (((ha.mul hb).mul hw).mul hx.sq))
  have hN := (((ha.mul hb).mul hc).mul hL).sub hR
  have hQ := (((hW.sq.mul hW).mul ha).mul hb).mul hc
  simp only [bound17Test,decide_eq_true_eq] at h
  exact bound17_compare hN hQ hae h

end Selection
