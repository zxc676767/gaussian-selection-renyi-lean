import ThresholdBinary
import OmegaRatio

noncomputable section
open Real Selection MeasureTheory
namespace SharpGap

theorem weight_favoured {a b h : ℝ → ℝ}
    (ia : Integrable a) (ib : Integrable b)
    (ic : Integrable (fun x => a x*h x)) (id : Integrable (fun x => b x*h x))
    (hr : ∀ x y : ℝ, x < y → a x*b y ≤ b x*a y) (hm : Monotone h) :
    (∫ x, a x)*(∫ x, b x*h x) ≤ (∫ x, b x)*(∫ x, a x*h x) := by
  have hp (x y : ℝ) : a x*(b y*h y) + b x*h x*a y ≤
      b x*(a y*h y) + a x*h x*b y := by
    rcases lt_trichotomy x y with hs|hs|hs
    · linarith [mul_nonneg (sub_nonneg.mpr (hr x y hs)) (sub_nonneg.mpr (hm hs.le))]
    · subst y; exact le_of_eq (by ring)
    linarith [mul_nonneg (sub_nonneg.mpr (hr y x hs)) (sub_nonneg.mpr (hm hs.le))]
  have hint (x : ℝ) : a x*(∫ y, b y*h y) + b x*h x*(∫ y, a y) ≤
      b x*(∫ y, a y*h y) + a x*h x*(∫ y, b y) := by
    have he := integral_mono ((id.const_mul (a x)).add (ia.const_mul (b x*h x)))
      ((ic.const_mul (b x)).add (ib.const_mul (a x*h x))) (hp x)
    simp only [Pi.add_apply] at he
    rw [integral_add (id.const_mul _) (ia.const_mul _),
      integral_add (ic.const_mul _) (ib.const_mul _)] at he
    simp only [integral_mul_left] at he
    exact he
  have he := integral_mono ((ia.mul_const (∫ y, b y*h y)).add (id.mul_const (∫ y, a y)))
    ((ib.mul_const (∫ y, a y*h y)).add (ic.mul_const (∫ y, b y))) hint
  simp only [Pi.add_apply] at he
  rw [integral_add (ia.mul_const _) (id.mul_const _),
    integral_add (ib.mul_const _) (ic.mul_const _)] at he
  simp only [integral_mul_right] at he
  linarith

end SharpGap
