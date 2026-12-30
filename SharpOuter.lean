import PadeExp
import SharpCertificate

/-! A verified replacement for the compact scaled comparison in the
large-gap test. Both collapsed intervals are interpreted by continuity. -/
noncomputable section
open Real
namespace SharpGap

def rise (w T : ℝ) := if w = 0 then T else (exp (w*T)-1)/w
def fall (w U : ℝ) := if w = 0 then U else (1-exp (-(w*U)))/w

theorem rise_bound {w : ℝ} (hw : 0 ≤ w) (T : ℝ) :
    T*(60+6*(w*T)+(w*T)^2) / den (w*T) ≤ rise w T := by
  rcases hw.eq_or_lt with he|h
  · rw [← he]
    simp [rise,den]
  rw [rise, if_neg h.ne', le_div_iff₀ h]
  have he : T*(60+6*(w*T)+(w*T)^2) / den (w*T) * w =
      num (w*T)/den (w*T) - 1 := by
    field_simp [(den_pos (w*T)).ne']
    unfold den num
    ring
  rw [he]
  exact sub_le_sub_right (pade_exp _) 1

theorem fall_bound {w : ℝ} (hw : 0 ≤ w) (U : ℝ) :
    fall w U ≤ U*(60-6*(w*U)+(w*U)^2) / den (-(w*U)) := by
  rcases hw.eq_or_lt with he|h
  · rw [← he]
    simp [fall,den]
  rw [fall, if_neg h.ne', div_le_iff₀ h]
  have he : U*(60-6*(w*U)+(w*U)^2) / den (-(w*U)) * w =
      1 - num (-(w*U))/den (-(w*U)) := by
    field_simp [(den_pos (-(w*U))).ne']
    unfold den num
    ring
  rw [he]
  exact sub_le_sub_left (pade_exp _) 1

theorem scaled_base {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) :
    fall (1-w) (upperU w) < rise w (lowerT w) := by
  apply lt_of_le_of_lt (fall_bound (sub_nonneg.mpr hw') _)
  apply lt_of_lt_of_le _ (rise_bound hw _)
  rw [div_lt_div_iff₀ (den_pos _) (den_pos _)]
  have h := sub_pos.mp (margin_pos hw hw')
  unfold den
  convert h using 1 <;> ring


theorem rise_increment {w T T' : ℝ} (hw : 0 ≤ w) (ht : 0 ≤ T) (h : T ≤ T') :
    T'-T ≤ rise w T' - rise w T := by
  rcases hw.eq_or_lt with he|hw
  · simp [rise, ← he]
  rw [rise, rise, if_neg hw.ne', if_neg hw.ne', ← sub_div, le_div_iff₀ hw]
  have hl := mul_le_mul_of_nonneg_left (add_one_le_exp (w*(T'-T))) (exp_pos (w*T)).le
  rw [← exp_add, show w*T+w*(T'-T) = w*T' by ring] at hl
  linarith [mul_le_mul_of_nonneg_right (one_le_exp (mul_nonneg hw.le ht))
    (mul_nonneg hw.le (sub_nonneg.mpr h))]

theorem fall_increment {w U U' : ℝ} (hw : 0 ≤ w) (hu : 0 ≤ U) (h : U ≤ U') :
    fall w U' - fall w U ≤ U'-U := by
  rcases hw.eq_or_lt with he|hw
  · simp [fall, ← he]
  rw [fall, fall, if_neg hw.ne', if_neg hw.ne', ← sub_div, div_le_iff₀ hw]
  have hl := mul_le_mul_of_nonneg_left (add_one_le_exp (-(w*(U'-U)))) (exp_pos (-(w*U))).le
  rw [← exp_add, show -(w*U) + -(w*(U'-U)) = -(w*U') by ring] at hl
  have hh : exp (-(w*U)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hw.le hu))
  linarith [mul_le_mul_of_nonneg_right hh (mul_nonneg hw.le (sub_nonneg.mpr h))]

theorem fall_mono {w U U' : ℝ} (hw : 0 ≤ w) (hu : U ≤ U') :
    fall w U ≤ fall w U' := by
  rcases hw.eq_or_lt with he|hw
  · simpa [fall, ← he] using hu
  rw [fall, fall, if_neg hw.ne', if_neg hw.ne']
  exact div_le_div_of_nonneg_right (sub_le_sub_left
    (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hu hw.le))) _) hw.le

theorem scaled_strict {w T C : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hT : lowerT w ≤ T) (hC : C ≤ 233/100) :
    fall (1-w) (T+C) < rise w T := by
  have ht : 0 ≤ lowerT w := by unfold lowerT; positivity
  have hu : 0 ≤ upperU w := by unfold upperU; positivity
  have hl := rise_increment hw ht hT
  have hr := fall_increment (sub_nonneg.mpr hw') hu (add_le_add_right hT (233/100))
  have hx := fall_mono (sub_nonneg.mpr hw') (add_le_add_left hC T)
  have hbase := scaled_base hw hw'
  unfold upperU at hr hbase
  linarith

end SharpGap
