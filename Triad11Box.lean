import Triad11Failure
import Sharp10Constants
import Cert8Geom

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

theorem triad11_six : Cert8In (cert8BoxConst 6) 6 := by
  simpa using cert8_box_const 6

theorem triad11_box_pos {a : Cert8Box} {x : ℝ} (h : Cert8In a x) (ha : 0 < a.1) :
    0 < x := by
  have hp : (0:ℝ) < a.1 := Int.cast_pos.mpr ha
  exact pos_of_mul_pos_left (hp.trans_le h.1) cert8_denpos.le

theorem triad11_final_poly {A B C d : ℝ} (hd : d ∈ Ioo (0:ℝ) 1)
    (ha : 0 < A) (hb : 0 < B) (hc : 0 < A+B+C) :
    0 < A+d*B+d^2*C := by
  have h1 := mul_pos (sub_pos.mpr hd.2) ha
  have h2 := mul_pos (mul_pos hd.1 (sub_pos.mpr hd.2)) (add_pos ha hb)
  have h3 := mul_pos (pow_pos hd.1 2) hc
  linarith only [h1,h2,h3]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
theorem triad11_safe_box {β d q r s t : ℝ}
    (hβ : Cert8In (cert8Bracket 2294 2310 10000) β)
    (hd : d ∈ Ioo (0:ℝ) 1)
    (hq : Cert8In (cert8Bracket 7690 7706 10000) q)
    (hr : Cert8In (cert8Bracket 3632 3649 10000) r)
    (hs : Cert8In (cert8Bracket (-85) (-53) 10000) s)
    (ht : Cert8In (cert8Bracket (-1360) (-830) 10000) t) :
    0 < triad11Poly β d q r s t := by
  have A := (((sharp10_two.mul hq).sub sharp10_one).mul hq).sub hr
  have B := (((sharp10_three.mul hq).sub sharp10_two).mul hr).sub hs
  have C := (((sharp10_four.mul hq).sub sharp10_three).mul hs).sub ht
  have D := ((sharp10_three.mul hβ).sub sharp10_one).add hq
  have E := ((sharp10_four.mul hβ).sub sharp10_one).add hq
  have F := ((sharp10_three.mul hβ).sub sharp10_three).add (triad11_six.mul hq)
  have p := (((((sharp10_two.mul (hβ.pow 2)).sub ((sharp10_three.mul hβ).mul
    (sharp10_one.sub hq))).add sharp10_one).sub (sharp10_three.mul hq)).add
    (sharp10_three.mul (hq.pow 2))).sub hr
  have w := ((D.mul p).add (F.mul A)).sub B
  have g := (((((E.mul w).add (A.mul p)).add (D.mul ((F.mul A).sub B))).add
    (triad11_six.mul (A.pow 2))).add
    (F.mul ((((sharp10_four.mul hq).sub sharp10_one).mul A).sub B))).sub
    ((((sharp10_three.mul A).mul hr).add (((sharp10_three.mul hq).sub sharp10_two).mul B)).sub C)
  have p' := (sharp10_one.sub hβ).mul p
  have w' := (sharp10_one.sub hβ).mul (sharp10_two.mul w)
  have f := (p'.add w').add g
  have hp : 0 < (1-β)*triad11P3 β q r := triad11_box_pos p' (by decide +kernel)
  have hw : 0 < (1-β)*(2*triad11P4 β q r s) := triad11_box_pos w' (by decide +kernel)
  have hx : 0 < (1-β)*triad11P3 β q r+(1-β)*(2*triad11P4 β q r s)+triad11P5 β q r s t :=
    triad11_box_pos f (by decide +kernel)
  unfold triad11Poly
  linarith only [triad11_final_poly hd hp hw hx]

end Selection
