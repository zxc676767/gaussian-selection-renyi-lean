import Gap9Rank
import Curve10Third

/-! A numerical threshold at score ten for all orders above the
single-critical-point order window. -/
noncomputable section
open Real SharpGap Set Finset
namespace Selection
variable {β d S U V e : ℝ}

theorem curve10_ref_tan (x : ℝ) : 4.48*(x-0.5) < exp x := by
  have hu : 4.48 < exp 1.5 := by
    rw [show (1.5:ℝ) = 1+0.5 by norm_num,exp_add]
    have h : 1.6484 ≤ exp 0.5 := by
      linarith only [curve10_quartic (show (0:ℝ) ≤ 0.5 by norm_num)]
    exact lt_of_lt_of_le (show (4.48:ℝ) < 2.718*1.6484 by norm_num)
      (mul_le_mul (by linarith only [exp_one_gt_d9]) h (by norm_num) (exp_pos _).le)
  have hh := mul_lt_mul_of_pos_right hu (exp_pos (x-1.5))
  rw [← exp_add,show 1.5+(x-1.5)=x by ring] at hh
  linarith only [hh,add_one_le_exp (x-1.5)]

theorem curve10_ref_scalar (hs : 10 ≤ S) (hu : S ≤ U+d/2) (hl : 0.6*S ≤ d)
    (hq : S ≤ d →
      S^2/2-(d-S-3)^2/2+3.64 ≤ d*U ∧
      S^2/2-(d-S-4)^2/2+5.60 ≤ d*U ∧
      (2 ≤ d-S → d^2/2-d*S+S^2+1.60 ≤ d*U)) :
    3.24*37 ≤ 4.48*d*U-d*S := by
  have hs2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) hs 2
  rcases le_total d S with h|h
  · have hp : 0 ≤ d := by linarith only [hl,hs]
    linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h),hs2,
      mul_le_mul_of_nonneg_left h (show 0 ≤ S by linarith only [hs]),
      mul_le_mul_of_nonneg_left hu hp]
  obtain ⟨h1,h2,h3⟩ := hq h
  have hd : 0 ≤ d-S := sub_nonneg.mpr h
  rcases le_total (d-S) 1.5 with h15|h15
  · linarith only [h1,hs,hd,sq_nonneg (S-10),
      mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr h15),mul_nonneg hd (sub_nonneg.mpr h15)]
  rcases le_total (d-S) 2 with h20|h20
  · linarith only [h2,hs,h15,sq_nonneg (S-10),h20,
      mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr h20),
      mul_nonneg (sub_nonneg.mpr h15) (sub_nonneg.mpr h20)]
  linarith only [h3 h20,hs2,sq_nonneg (112*d-137*S)]

theorem curve10_ref_rise (hd : 0 < d) (hs : 10 ≤ S) (hb0 : 1/37 ≤ β)
    (hu : S ≤ U+d/2)
    (hq : S ≤ d →
      S^2/2-(d-S-3)^2/2+3.64 ≤ d*U ∧
      S^2/2-(d-S-4)^2/2+5.60 ≤ d*U ∧
      (2 ≤ d-S → d^2/2-d*S+S^2+1.60 ≤ d*U)) : β*S < rise d (β*U) := by
  have hb : 0 < β := by linarith only [hb0]
  rw [rise,if_neg hd.ne',lt_div_iff₀ hd]
  rcases le_total d (0.6*S) with h|h
  · have hh : 7 ≤ U := by linarith only [h,hu,hs]
    have hp : 0 < U := by linarith only [hh]
    have hm : 1 ≤ β*U^2 := by
      linarith only [hb0,mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7) hh 2) hb.le]
    linarith only [rank_exp_quadratic (show 0 < d*(β*U) by positivity),
      mul_le_mul_of_nonneg_left hu (show 0 ≤ d*β by positivity),
      mul_le_mul_of_nonneg_left hm (show 0 ≤ d^2*β by positivity)]
  linarith only [curve10_ref_tan (d*(β*U)),hb0,
    mul_le_mul_of_nonneg_left (curve10_ref_scalar hs hu h hq) hb.le]

theorem curve10_ref_fall (he : 0 < e) (hs : 10 ≤ S) (hb0 : 1/37 ≤ β)
    (hv : V ≤ S+e/2) : fall e (β*V) < β*S := by
  have hb : 0 < β := by linarith only [hb0]
  have hs0 : 0 < S := by linarith only [hs]
  have hc : 1 < β*S^2 := by
    linarith only [hb0,mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) hs 2) hb.le]
  have hm : e*(β*V) < e*(β*S) + (e*(β*S))^2/2 := by
    linarith only [mul_le_mul_of_nonneg_left hv (show 0 ≤ e*β by positivity),
      mul_lt_mul_of_pos_left hc (show 0 < e^2*β by positivity)]
  rw [fall,if_neg he.ne',div_lt_iff₀ he]
  linarith only [(rank_fall_majorant (show 0 ≤ e*(β*S) by positivity)).trans_lt
    (exp_lt_exp.mpr (neg_lt_neg hm))]

end Selection
