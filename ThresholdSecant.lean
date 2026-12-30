import ThresholdTouch
import ThresholdLiftBeta
import ThresholdDivided

/-! The large-gap part of the sharp secant comparison in every finite
dimension, including either collapsed interval and the exact order. -/
noncomputable section
open Real Selection
namespace SharpGap

variable {n : ℕ} {p v : Fin n → ℝ} {i j : Fin n}

theorem actual_rate_lower (hp : Law p) (hi : 0 < p i) (hj : 0 < p j)
    (hne : i ≠ j) (hij : v j ≤ v i) :
    gaussianOddsRate (v i-v j) ≤ secRate (gaussianJ p v) (v i) (v j) := by
  rcases hij.eq_or_lt with h|h
  · rw [secRate,if_pos h,h,sub_self,gaussianOddsRate,if_pos rfl]
    exact double_lower hp hi hj hne h.symm
  rw [secRate,if_neg h.ne]
  exact common_score_lower hp hi hj h

theorem face_outergap_complete (hp : Law p) (hi : 0 < p i) (hj : 0 < p j)
    (hne : i ≠ j) (hij : v j ≤ v i) {c : ℝ} (hc : c ≤ v j) (hgap : 9/2 ≤ v i - c)
    {β : ℝ} (hb : 23/100 ≤ β) :
    let J := gaussianJ p v
    fall (v j-c) (β*secRate J (v j) c) <
      rise (v i-v j) (β*secRate J (v i) (v j)) := by
  have hd := sub_nonneg.mpr hij
  have he := sub_nonneg.mpr hc
  have h := gaussian_outergap hd he (by linarith) (actual_rate_lower hp hi hj hne hij)
  have ht := secRate_transfer hp v hij hc
  have hβ : 0 < (23:ℝ)/100 := by norm_num
  exact secant_beta hβ hb hd he ((fall_mono he (mul_le_mul_of_nonneg_left ht hβ.le)).trans_lt h)

theorem large_gap_secant (hp : Law p) (hi : 0 < p i) (hj : 0 < p j)
    (hne : i ≠ j) (hij : v j ≤ v i) {c : ℝ} (hc : c ≤ v j) (hgap : 9/2 ≤ v i - c)
    {β : ℝ} (hb : 23/100 ≤ β) :
    let Y := fun t => (gaussianJ p v t) ^ β
    0 < divided Y (v i) (v j) - divided Y (v j) c := by
  have h := face_outergap_complete hp hi hj hne hij hc hgap hb
  have hJ := gaussianJ_differentiable hp v
  have hpos := gaussianJ_pos hp v
  dsimp only
  rw [rise_divided hJ hpos hij β, fall_divided hJ hpos hc β, sub_pos]
  exact mul_lt_mul_of_pos_left h (rpow_pos_of_pos (hpos _) β)

theorem large_gap_exact_order (hp : Law p) (hi : 0 < p i) (hj : 0 < p j)
    (hne : i ≠ j) (hij : v j ≤ v i) {c : ℝ} (hc : c ≤ v j) (hgap : 9/2 ≤ v i - c) :
    let Y := fun t => (gaussianJ p v t) ^ (triadOrder-1)
    0 < divided Y (v i) (v j) - divided Y (v j) c :=
  large_gap_secant hp hi hj hne hij hc hgap (by linarith [triad_interval.1])

end SharpGap
