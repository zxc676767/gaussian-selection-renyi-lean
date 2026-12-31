import Cert8Moments
import Cert8BoxExp

/-! The final arithmetic step in the 31 line jobs. Every multiplication,
including the powers, is rounded outwards. -/
noncomputable section
namespace Selection

def cert8BoxJ (y : Cert8Box) :=
  cert8BoxSub (cert8BoxConst 1) (cert8BoxMul (cert8BoxMul
    (cert8BoxRat 91 1000) (cert8BoxPow y 2)) (cert8BoxRat 1 2))

def cert8BoxScalar (y d r u q f m : Cert8Box) :=
  let e := cert8BoxExp (cert8BoxMul (cert8BoxConst (-10)) y)
  let a := cert8BoxMul (cert8BoxMul r (cert8BoxSub m (cert8BoxMul u f))) f
  let b := cert8BoxMul d (cert8BoxSub (cert8BoxMul q (cert8BoxPow f 2))
    (cert8BoxMul (cert8BoxRat 77 100) (cert8BoxPow m 2)))
  let c := cert8BoxMul (cert8BoxMul (cert8BoxMul
    (cert8BoxMul (cert8BoxRat 91 1000) y) m) f) d
  cert8BoxMul e (cert8BoxMul (cert8BoxJ y) (a+b) + c)

theorem cert8_box_91 : Cert8In (cert8BoxRat 91 1000) 0.091 := by
  convert cert8_box_rat 91 1000 (by norm_num) using 1
  norm_num

theorem cert8_box_J {a : Cert8Box} {y : ℝ} (ha : Cert8In a y) :
    Cert8In (cert8BoxJ a) (zoneWeight y) := by
  have h1 : Cert8In (cert8BoxConst 1) 1 := by simpa using cert8_box_const 1
  have h2 : Cert8In (cert8BoxRat 1 2) (1/2) := by simpa using cert8_box_rat 1 2 (by norm_num)
  convert h1.sub ((cert8_box_91.mul (ha.pow 2)).mul h2) using 1
  unfold zoneWeight
  ring

theorem cert8_box_scalar {Y D R U Q F M : Cert8Box} {y d r u q f m : ℝ}
    (h : |y| ≤ 3) (hy : Cert8In Y y) (hd : Cert8In D d) (hr : Cert8In R r)
    (hu : Cert8In U u) (hq : Cert8In Q q) (hf : Cert8In F f) (hm : Cert8In M m) :
    Cert8In (cert8BoxScalar Y D R U Q F M) (zoneScalar y d r u q f m) := by
  have h10 : Cert8In (cert8BoxConst (-10)) (-10) := by simpa using cert8_box_const (-10)
  have h77 : Cert8In (cert8BoxRat 77 100) 0.77 := by
    convert cert8_box_rat 77 100 (by norm_num) using 1
    norm_num
  have he := (h10.mul hy).exp (by rw [abs_mul];norm_num;linarith only [h])
  have ha := (hr.mul (hm.sub (hu.mul hf))).mul hf
  have hb := hd.mul ((hq.mul (hf.pow 2)).sub (h77.mul (hm.pow 2)))
  have hc := (((cert8_box_91.mul hy).mul hm).mul hf).mul hd
  exact he.mul (((cert8_box_J hy).mul (ha.add hb)).add hc)

end Selection
