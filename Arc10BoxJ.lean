import Quad10Core
import Arc10Value
import Cert8Moments

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

theorem arc10_br {a : Cert8Box} {x : ℝ} (ha : Cert8In a x) :
    Cert8In (arc10BoxR a) (wr9R x) := by
  have he : wr9R x = millsL x^3-3*millsL x*millsV x+gaussianOmega x*millsQ x := by
    rw [wr9R,div_eq_iff (millsL_pos x).ne']
    unfold wr9_r millsQ millsV
    ring
  rw [he]
  have h1 : Cert8In (cert8BoxConst 1) 1 := by simpa using cert8_box_const 1
  have h3 : Cert8In (cert8BoxConst 3) 3 := by simpa using cert8_box_const 3
  exact ((ha.millsL.pow 3).sub ((h3.mul ha.millsL).mul
    (h1.sub (ha.millsL.mul ha.omega)))).add (ha.omega.mul ha.millsQ)

theorem arc10_j {p h k t : ℝ} {P H K T : Cert8Box} (hp : Cert8In P p) (hh : Cert8In H h)
    (hk : Cert8In K k) (ht : Cert8In T t) :
    Cert8In (arc10BoxJ P H K T) (arc10J p h k t) := by
  have h2 : Cert8In (cert8BoxConst 2) 2 := by simpa using cert8_box_const 2
  have hd : Cert8In (cert8BoxRat 1 8) (1/8) := by
    simpa using cert8_box_rat 1 8 (by decide)
  have hl := (hp.add hh).add (h2.mul hk)
  have hb := (((hh.add hk).pow 2).add (hp.mul hl)).mul hd
  have hc := ((hp.mul hh).mul hl).mul hd
  rw [← div_eq_mul_one_div] at hb hc
  have h1 := cert8_box_zero.sub hc
  have h3 := cert8_box_zero.sub hk
  rw [zero_sub] at h1 h3
  exact (((arc10_br ht).add h1).add (hb.mul ht.millsL)).add (h3.mul ht.millsQ)

theorem arc10_less {a b : Cert8Box} {x y : ℝ} (hx : Cert8In a x) (hy : Cert8In b y)
    (he : a.2 < b.1) : x < y :=
  lt_of_mul_lt_mul_right (hx.2.trans_lt ((Int.cast_lt.mpr he).trans_le hy.1)) cert8_denpos.le

end Selection
