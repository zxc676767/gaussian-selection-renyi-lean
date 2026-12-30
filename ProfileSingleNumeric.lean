import LongWindow
import PadeExp

/-! A scalar exclusion for a short second gap and a large terminal score. -/
noncomputable section
open Real
namespace Selection

theorem profile_single_exp {t : ℝ} (ht : 1.59 ≤ t) :
    1 + 2.42 * t < exp t := by
  have hp : 4.89 ≤ exp 1.59 := by
    apply le_trans _ (SharpGap.pade_exp _)
    norm_num [SharpGap.num, SharpGap.den]
  calc
    1 + 2.42*t < 4.89 * (t - 1.59 + 1) := by linarith
    _ ≤ 4.89 * exp (t-1.59) :=
      mul_le_mul_of_nonneg_left (add_one_le_exp _) (by norm_num)
    _ ≤ exp 1.59 * exp (t-1.59) := mul_le_mul_of_nonneg_right hp (exp_pos _).le
    _ = exp t := by rw [← exp_add, add_sub_cancel]

theorem profile_single_impossible {x y p q V β : ℝ}
    (hx : 5 ≤ x) (hy : 0 < y) (hy' : y ≤ 0.21) (hq : 0 < q)
    (hb : 0.1 ≤ β) (hV : 5 ≤ V) (hp : x^2/4 ≤ p)
    (hp' : x*V - 2*x*y/3 - x^2/3 ≤ p) (hu : q ≤ y*V)
    (he : y*(exp (β*p)-1) = x*(1-exp (-(β*q)))) : False := by
  have x0 : 0 < x := by linarith only [hx]
  have b0 : 0 < β := by linarith only [hb]
  have xy := mul_le_mul_of_nonneg_left hy' x0.le
  have heff : 15.9 ≤ p ∧ 0.14*x + x^2/3 ≤ 1.42*p := by
    rcases le_total x 8 with hc | hc
    · have hl : 4.86*x - x^2/3 ≤ p := by
        linarith only [hp', xy, mul_le_mul_of_nonneg_left hV x0.le]
      constructor
      · linarith only [hl, hx,
          mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hc)]
      · linarith only [hl, x0, mul_le_mul_of_nonneg_left hc x0.le]
    · have hs := mul_le_mul_of_nonneg_left hc x0.le
      constructor <;> linarith only [hc, hp, hs]
  have hscore : x*V ≤ 2.42*p := by linarith only [hp', xy, heff.2]
  have ht : 1.59 ≤ β*p := by
    linarith only [mul_le_mul hb heff.1 (by norm_num) b0.le]
  have hright : 1-exp (-(β*q)) < β*(y*V) := by
    linarith only [add_one_lt_exp (neg_ne_zero.mpr (mul_pos b0 hq).ne'),
      mul_le_mul_of_nonneg_left hu b0.le]
  have hleft : β*(x*V) < exp (β*p)-1 := by
    linarith only [profile_single_exp ht, mul_le_mul_of_nonneg_left hscore b0.le]
  linarith only [he, mul_lt_mul_of_pos_left hright x0, mul_lt_mul_of_pos_left hleft hy]

end Selection
