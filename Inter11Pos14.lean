import Inter11Log14
import Inter11Post15

noncomputable section
open Real Set Profiles
namespace Selection

variable {m x : ℝ}

theorem inter11_14_low_pos (hm : 2 ≤ m) (hu : m ≤ 2.35)
    (hx : 0 < x) (hxm : x ≤ m) :
    1.28*(0.4*x)+(0.4*x)^2/3+(x-0.4*x)*m-0.09*(x-0.4*x)^2 ≤
      inter11Curve14 (m*x) := by
  let A : ℝ := 1.28*0.4
  let B : ℝ := 0.4^2/3-0.09*(1-0.4)^2
  have hm0 := hx.trans_le hxm
  have hB : 0 < B := by unfold B;norm_num
  have hA : 0 < A := by unfold A;norm_num
  have h3 : (A+(1-0.4)*m+B*x)*(29+m*x) ≤ 29*m := by
    have hh : (A+(1-0.4)*m+B*m)*(29+m*m) ≤ 29*m := by
      have h1 := sub_nonneg.mpr hm
      have h2 := sub_nonneg.mpr hu
      unfold A B
      linarith only [pow_nonneg h1 3,pow_nonneg h2 3,
        mul_nonneg h1 (sq_nonneg (2.35-m)),mul_nonneg h2 (sq_nonneg (m-2))]
    refine le_trans ?_ hh
    apply mul_le_mul _ _ (by positivity) _
    · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hxm hB.le)
    · linarith only [mul_le_mul_of_nonneg_left hxm hm0.le]
    linarith only [hA,hm,mul_nonneg hB.le hm0.le]
  rw [inter11Curve14,le_div_iff₀ (by positivity)]
  unfold A B at h3
  linarith only [mul_le_mul_of_nonneg_right h3 hx.le]

theorem inter11_14_high_pos (hm : 2.35 ≤ m) (hw : m*x ≤ 7.2)
    (hx : 0 < x) (hxm : x ≤ m) :
    1.28*(0.65*x)+(0.65*x)^2/3+(x-0.65*x)*m-0.09*(x-0.65*x)^2 ≤
      inter11Curve14 (m*x) := by
  let A : ℝ := 1.28*0.65
  let B : ℝ := 0.65^2/3-0.09*(1-0.65)^2
  have hm0 := hx.trans_le hxm
  have hB : 0 < B := by unfold B;norm_num
  have hA : 0 < A := by unfold A;norm_num
  have h3 : (A+(1-0.65)*m+B*x)*(29+m*x) ≤ 29*m := by
    rcases le_total m 2.7 with hu|hu
    · have hh : (A+(1-0.65)*m+B*m)*(29+m*m) ≤ 29*m := by
        have h1 := sub_nonneg.mpr hm
        have h2 := sub_nonneg.mpr hu
        unfold A B
        linarith only [pow_nonneg h1 3,pow_nonneg h2 3,
          mul_nonneg h1 (sq_nonneg (2.7-m)),mul_nonneg h2 (sq_nonneg (m-2.35))]
      refine le_trans ?_ hh
      apply mul_le_mul _ _ (by positivity) _
      · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hxm hB.le)
      · linarith only [mul_le_mul_of_nonneg_left hxm hm0.le]
      linarith only [hA,hm,mul_nonneg hB.le hm0.le]
    have hx3 : x ≤ 2.67 := by
      linarith only [mul_le_mul_of_nonneg_right hu hx.le,hw]
    have h4 : A+(1-0.65)*m+B*x ≤ 1.18+0.35*m := by
      unfold A B
      linarith only [hx3]
    refine le_trans (mul_le_mul h4 (by linarith only [hw] : 29+m*x ≤ 36.2)
      (by positivity) (by positivity)) ?_
    linarith only [hu]
  rw [inter11Curve14,le_div_iff₀ (by positivity)]
  unfold A B at h3
  linarith only [mul_le_mul_of_nonneg_right h3 hx.le]

theorem inter11_positive14 {n : ℕ} {p v : Fin n → ℝ} {α h : ℝ}
    (hs : PriceSolution α h p v)
    (hu : gaussianM p v 0 ≤ 1.28) (ht : 0 < x)
    (hc : ∀ s ∈ Icc 0 x, deriv (gaussianM p v) s < 1-1/3)
    (hm : 2 ≤ gaussianM p v x) (hx : x ≤ gaussianM p v x)
    (hw : gaussianM p v x*x ≤ 7.2) :
    logGap (gaussianJ p v) x ≤ inter11Curve14 (gaussianM p v x*x) := by
  rcases le_total (gaussianM p v x) 2.35 with h|h
  · exact (hs.inter11_positive_arc hu ht hc hm hx le_rfl
      (by norm_num)).trans (inter11_14_low_pos hm h ht hx)
  exact (hs.inter11_positive_arc hu ht hc hm hx (a := 0.65)
    (by norm_num) (by norm_num)).trans (inter11_14_high_pos h hw ht hx)



theorem inter11_below14 (hm : 2 ≤ m) (hx : 0 < x) (hw : m*x ≤ 3.5) :
    1.28*(0.4*x)+(0.4*x)^2/3+(x-0.4*x)*m-0.09*(x-0.4*x)^2 ≤
      28*m*x/(28+m*x) := by
  have hm0 : 0 < m := by linarith only [hm]
  have hx' : x ≤ 1.75 := by linarith only [hw,mul_le_mul_of_nonneg_right hm hx.le]
  have ha : 1.28*(0.4*x)+(0.4*x)^2/3+(x-0.4*x)*m-0.09*(x-0.4*x)^2 ≤
      0.88*(m*x) := by
    linarith only [hx,mul_le_mul_of_nonneg_right hm hx.le,mul_le_mul_of_nonneg_right hx' hx.le]
  refine ha.trans ?_
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_pos hm0 hx,mul_le_mul_of_nonneg_left hw (mul_pos hm0 hx).le]

end Selection
