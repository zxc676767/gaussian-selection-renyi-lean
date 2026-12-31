import Triad11Transfer

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {x y : ℝ}

def triad11Tau : ℝ := 1/10^6

theorem triad11_ratio_low (hx : -2.35 ≤ x) (hy : y ≤ 2.35) (h : x < y) :
    sharp9Ratio sharp9Kappa x + 0.02*(y-x) ≤ sharp9Ratio sharp9Kappa y := by
  let k := sharp9Kappa
  have hk : k ∈ Icc (0.04:ℝ) 0.0828 := sharp10_k
  have hp : 0 < k := by linarith only [hk.1]
  have hu : k < 19/100 := by linarith only [hk.2]
  have hw1 := sharp9_weight hp hu (show x ∈ Icc (-16/5:ℝ) (16/5)
    from ⟨by linarith only [hx],by linarith only [hy,h]⟩)
  have hw2 := sharp9_weight hp hu (show y ∈ Icc (-16/5:ℝ) (16/5)
    from ⟨by linarith only [hx,h],by linarith only [hy]⟩)
  have hW : (1-k*x^2/2)*(1-k*y^2/2) ≤ 1 :=
    (mul_le_mul (sub_le_self _ (by positivity)) (sub_le_self _ (by positivity))
      hw2.le (by norm_num)).trans_eq (one_mul _)
  have hxy : -6 ≤ x*y := by
    linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr (hx.trans h.le)),
      mul_nonneg (sub_nonneg.mpr (h.le.trans hy)) (sub_nonneg.mpr hy)]
  have hkxy : 0.02 ≤ k*(1+k*(x*y)/2) := by
    have hl : 0.5 ≤ 1+k*(x*y)/2 := by
      linarith only [mul_le_mul_of_nonneg_left hxy hp.le,hk.2]
    linarith only [mul_le_mul hk.1 hl (by norm_num) hp.le]
  change k*x/(1-k*x^2/2) + 0.02*(y-x) ≤ k*y/(1-k*y^2/2)
  have he : k*x/(1-k*x^2/2) + 0.02*(y-x) =
      (k*x+0.02*(y-x)*(1-k*x^2/2))/(1-k*x^2/2) := by
    rw [add_div,mul_div_cancel_right₀ _ hw1.ne']
  rw [he,div_le_div_iff₀ hw1 hw2]
  linarith only [mul_le_mul_of_nonneg_right hkxy (sub_nonneg.mpr h.le),
    mul_le_mul_of_nonneg_left hW (sub_nonneg.mpr h.le)]

theorem triad11_margin_unit (hm : Sharp10Matched)
    (hy : y ∈ Icc (-(32/15):ℝ) 2.35) :
    sharp9Ratio sharp9Kappa y + y^2/10^4 ≤
      sharp9H (nearUniform 3) 0 (triadOrder-1) y := by
  have h := triad11_floor hm (show -y ∈ Icc (-2.35) (32/15)
    from ⟨by linarith only [hy.2],by linarith only [hy.1]⟩)
  have hk : 0 < sharp9Kappa := by linarith only [sharp10_k.1]
  have hu : sharp9Kappa < 19/100 := by linarith only [sharp10_k.2]
  have hw := sharp9_weight hk hu (show -y ∈ Icc (-16/5:ℝ) (16/5)
    from ⟨by linarith only [hy.2],by linarith only [hy.1]⟩)
  have hp := nearUniform_law (by decide : 0 < 3)
  have h0 := sharp10P_pos (-y)
  have h1 := sharp10B_pos (-y)
  let D := sharp9P (-y)*sharp10B (-y)*(1-sharp9Kappa*(-y)^2/2)
  have hD : 0 < D := mul_pos (mul_pos h0 h1) hw
  have hD' : D ≤ sharp9P (-y)*sharp10B (-y) :=
    (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity))
      (mul_pos h0 h1).le).trans_eq (mul_one _)
  change (-y)^2*(sharp9P (-y)*sharp10B (-y))*(1/10^4) ≤
    tiltMargin (gaussianJ (nearUniform 3) 0) (triadOrder-1) sharp9Kappa (-y) at h
  rw [sharp9_formula hp 0 _ hw,neg_neg] at h
  change (-y)^2*(sharp9P (-y)*sharp10B (-y))*(1/10^4) ≤
    (sharp9H (nearUniform 3) 0 (triadOrder-1) y-sharp9Ratio sharp9Kappa y)*D at h
  rw [add_comm,← le_sub_iff_add_le]
  apply le_of_mul_le_mul_right _ hD
  apply le_trans _ h
  linarith only [mul_le_mul_of_nonneg_left hD' (sq_nonneg y)]

theorem triad11_margin (hm : Sharp10Matched) (hx : x ∈ Ioo (-32/15:ℝ) (32/15)) (h : x < y) :
    sharp9Ratio sharp9Kappa x+10*triad11Tau*x^2 ≤
      sharp9H (nearUniform 3) 0 (triadOrder-1) y := by
  unfold triad11Tau
  rcases le_or_gt y 2.35 with hy|hy
  · have hu := triad11_margin_unit hm (show y ∈ Icc (-(32/15):ℝ) 2.35
      from ⟨by linarith only [hx.1,h],hy⟩)
    have hR := triad11_ratio_low (by linarith only [hx.1] : -2.35 ≤ x) hy h
    have hsq : x^2 ≤ 2*y^2+10*(y-x) := by
      linarith only [sq_nonneg (2*y-x),
        mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ 5-(y-x) by linarith only [hy,hx.1])]
    linarith only [hu,hR,hsq,h,sq_nonneg y]
  have hk : 0 < sharp9Kappa := by linarith only [sharp10_k.1]
  have hu : sharp9Kappa < 19/100 := by linarith only [sharp10_k.2]
  have hu' : sharp9Ratio sharp9Kappa (32/15) < 0.219 := by
    rw [sharp9Ratio,div_lt_iff₀ (sharp9_weight hk hu ⟨by norm_num,by norm_num⟩)]
    linarith only [sharp10_k.2]
  have hR := (sharp9_ratio_strict hk hu (by linarith only [hx.1]) (by norm_num) hx.2).trans hu'
  have hs : x^2 ≤ 5 := by
    linarith only [mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)]
  linarith only [hR,hs,sharp9_tail hy.le]

end Selection
