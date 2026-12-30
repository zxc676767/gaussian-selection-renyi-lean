import EdgeActual

/-! Direct exclusion away from the narrow first gap. The upper defect need
not have a prescribed sign. The stationarity bound on the product of the
first log-gap and the second displacement removes one power of their ratio. -/
noncomputable section
open Real
namespace Selection

theorem edge_wide {β x p y S U D m H F : ℝ}
    (hb0 : 0 < β) (hb : β ≤ 1/4) (hx : 0.1 ≤ x) (hy : 0 < y) (hp : 0 < p)
    (hU : 0 < U) (hu : U ≤ S) (hS : 9/8 ≤ S) (hps : U*x ≤ p)
    (hs : S*x ≤ p + x^2/2) (he : D*(exp (β*p)-1) = β*x*S)
    (hyx : β*p*y ≤ x) (hm : 2 ≤ m) (hD : 0 < D)
    (hH : 18 ≤ H) (hhy : 5*y ≤ H) (hg : 3.75 ≤ x+y)
    (hf : 0.25*H^2*D < F)
    (ht : F+(y/x)^2*exp (-((1-β)*p))*(S*exp (β*(-p))/U-D) ≤ (1+y/x)^2*(D-1)/m) :
    False := by
  have hx0 : 0 < x := by linarith only [hx]
  have hS0 := hU.trans_le hu
  have hpD : D*p ≤ x*S := by
    apply le_of_mul_le_mul_left _ hb0
    linarith only [he,mul_le_mul_of_nonneg_left (add_one_le_exp (β*p)) hD.le]
  have hDU : D*U ≤ S := by
    apply le_of_mul_le_mul_left _ hx0
    linarith only [hpD,mul_le_mul_of_nonneg_left hps hD.le]
  have hd : D-1 ≤ (4/9*x)*D := by
    have hd' : S*(D-1) ≤ D*x/2 := by
      apply le_of_mul_le_mul_left _ hx0
      linarith only [hpD,mul_le_mul_of_nonneg_left hs hD.le]
    apply le_of_mul_le_mul_left _ hS0
    linarith only [hd',mul_le_mul_of_nonneg_right hS (mul_pos hx0 hD).le]
  let r := y/x
  have hr : 0 < r := div_pos hy hx0
  have hrx : r*x = y := div_mul_cancel₀ _ hx0.ne'
  have hrβ : β*p*r ≤ 1 := by
    apply le_of_mul_le_mul_right _ hx0
    rw [mul_assoc,hrx,one_mul]
    exact hyx
  let w := exp (-((1-β)*p))
  have hw : 0 < w := exp_pos _
  have hw' : w ≤ 1 := exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg (by linarith only [hb]) hp.le))
  have hB : -(β*p)*D ≤ S*exp (β*(-p))/U-D := by
    rw [le_sub_iff_add_le,le_div_iff₀ hU,mul_neg]
    linarith only [mul_le_mul_of_nonneg_right hDU (exp_pos (-(β*p))).le,
      mul_le_mul_of_nonneg_right (add_one_le_exp (-(β*p))) (mul_pos hD hU).le]
  have hbnd : -(r*D) ≤ r^2*w*(S*exp (β*(-p))/U-D) := by
    have hbw : -(β*p)*D ≤ w*(S*exp (β*(-p))/U-D) := by
      linarith only [mul_le_mul_of_nonneg_left hB hw.le,
        mul_le_mul_of_nonneg_right hw' (mul_pos (mul_pos hb0 hp) hD).le]
    linarith only [mul_le_mul_of_nonneg_left hbw (sq_nonneg r),
      mul_le_mul_of_nonneg_right hrβ (mul_pos hr hD).le]
  have htest {t : ℝ} (ht0 : 0 < t) (hdt : D-1 ≤ t*D) :
      0.25*H^2 < r+(1+r)^2*t/2 := by
    have hwk : (1+r)^2*(D-1)/m ≤ (1+r)^2*(t*D)/2 :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hdt (sq_nonneg (1+r)))
        (by norm_num) hm
    change F+r^2*w*(S*exp (β*(-p))/U-D) ≤ (1+r)^2*(D-1)/m at ht
    apply lt_of_mul_lt_mul_right _ hD.le
    linarith only [hf,hbnd,ht.trans hwk]
  rcases le_or_gt r 4 with h|h
  · have hh := htest (show (0:ℝ) < 1 by norm_num) (by linarith)
    linarith only [hh,h,pow_le_pow_left₀ (by norm_num) hH 2,
      pow_le_pow_left₀ (add_pos one_pos hr).le (show 1+r ≤ 5 by linarith) 2]
  have hh := htest (by positivity : 0 < 4/9*x) hd
  have hx' : 4*x ≤ y := by linarith only [hrx,mul_le_mul_of_nonneg_right h.le hx0.le]
  have hy' : 3 ≤ y := by linarith only [hx',hg]
  have hr' : r ≤ 10*y := by linarith only [hrx,mul_le_mul_of_nonneg_left hx hr.le]
  have hr2 : r^2*x ≤ 10*y^2 := by
    rw [sq r,mul_assoc,hrx,sq y,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hr' hy.le
  linarith only [hh,hx',hr',hr2,hrx,pow_le_pow_left₀ (by positivity) hhy 2,
    mul_le_mul_of_nonneg_right hy' hy.le,hy]

end Selection
