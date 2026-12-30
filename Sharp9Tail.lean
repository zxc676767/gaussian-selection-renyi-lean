import Sharp9Cubic
import Tri8Rank

/-! Removing the left end of the one-dimensional test. The proof
uses the tangent inequality and the empty-set case of the rank bound. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Selection
variable {n k : ℕ} {p v : Fin n → ℝ} {x y z κ β α : ℝ}

open SharpGap

theorem sharp9_reverse_mean (y : ℝ) :
    Integrable (fun t => nearDensity (nearUniform 3) 0 y t * (3*gaussianOmega (t-y))) ∧
    (∫ t, nearDensity (nearUniform 3) 0 y t * (3*gaussianOmega (t-y))) =
      gaussianM (nearUniform 3) 0 y := by
  have h := nearUniform_law (by decide : 0 < 3)
  have h0 := gaussianJ_deriv_sum h 0 (-y)
  simp only [sharp9_sum (by decide : 0 < 3),Nat.cast_ofNat,mul_assoc] at h0
  have hd := gaussianJ_deriv_pos h 0 (-y)
  rw [h0] at hd
  have hs := near_integral (f := fun t => 3*gaussianOmega (t-y)) h 0 y (by
    simp only [sub_neg_eq_add,add_sub_cancel_right]
    simpa only [sub_neg_eq_add] using Integrable.of_integral_ne_zero hd.ne')
  simp only [sub_neg_eq_add,add_sub_cancel_right] at hs
  unfold gaussianM
  rw [h0]
  simpa only [sub_neg_eq_add] using hs

theorem sharp9_score (hy : 2.35 ≤ y) :
    2.35 < gaussianM (nearUniform 3) 0 y := by
  have hp := nearUniform_law (by decide : 0 < 3)
  let w := gaussianOmega 0
  have ht (t : ℝ) :
      3*w+3*w^2*2.35 ≤ 3*gaussianOmega (t-y)+3*w^2*millsL t := by
    have h := long_omega_tangent 0 (t-y)
    rw [(gaussianOmega_deriv 0).deriv] at h
    unfold w millsL
    linarith only [h, mul_le_mul_of_nonneg_left hy (sq_nonneg (gaussianOmega 0)),
      mul_nonneg (sq_nonneg (gaussianOmega 0)) (gaussianOmega_pos t).le]
  obtain ⟨hi,ei⟩ := near_mass hp 0 y
  obtain ⟨hj,ej⟩ := sharp9_reverse_mean y
  obtain ⟨hk,ek⟩ := near_first hp 0 y
  have h := integral_mono (hi.const_mul (3*w+3*w^2*2.35))
    (hj.add'' (hk.const_mul (3*w^2))) (by
      intro t
      have hd : 0 < nearDensity (nearUniform 3) 0 y t :=
        div_pos (mul_pos (long_K_pos _ _ _) (gaussianOmega_pos _)) (gaussianJ_pos hp _ _)
      linarith only [mul_le_mul_of_nonneg_right (ht t) hd.le])
  rw [integral_add hj (hk.const_mul (3*w^2)),integral_mul_left,integral_mul_left,ei,ej,ek] at h
  by_contra! hh
  have hw : 79/100 < w := short_omega_zero.1
  linarith only [h,hw, mul_le_mul_of_nonneg_left hh (sq_nonneg w),hh]

theorem sharp9_tail (hy : 2.35 ≤ y) :
    0.22 < sharp9H (nearUniform 3) 0 (triadOrder-1) y := by
  have hp := nearUniform_law (by decide : 0 < 3)
  have hc : (positiveSupport (nearUniform 3)).card = 3 := by
    rw [sharp9_triad,tri8_card]
  have hd := gaussianM_rank_cap (v := 0) (L := ∅) (x := -y) (a := 1/4) (K := 3/4)
    hp (by simp) (by simp) (by norm_num) (by norm_num)
    (by rw [hc]; norm_num) (by rw [hc]; norm_num)
  rw [neg_neg] at hd
  have hs := sharp9_score hy
  have ht : 0.23 ≤ triadOrder-1 := by linarith only [triad_interval.1]
  have hm := mul_le_mul ht hs.le (by norm_num) (by linarith only [ht])
  unfold sharp9H
  rw [lt_sub_iff_add_lt,add_comm,← lt_sub_iff_add_lt,
    div_lt_iff₀ (gaussianM_pos hp 0 y)]
  have h : 0.32 ≤ (triadOrder-1)*gaussianM (nearUniform 3) 0 y - 0.22 := by
    linarith only [hm]
  linarith only [hd,mul_le_mul h hs.le (by norm_num) (by linarith only [h])]

theorem sharp9_right (hx : x ∈ Ioo (-32/15:ℝ) (32/15)) :
    sharp9Ratio sharp9Kappa x < 0.22 := by
  have hk := sharp9_critical.1
  have hu := sharp9_cubic_kappa
  have hl : 0 < sharp9Kappa := by linarith only [hk]
  have ht : sharp9Kappa < 19/100 := by linarith only [hu]
  apply (sharp9_ratio_strict hl ht (by linarith only [hx.1]) (by norm_num) hx.2).trans
  unfold sharp9Ratio
  rw [div_lt_iff₀ (sharp9_weight hl ht ⟨by norm_num,by norm_num⟩)]
  linarith only [hu]

end Selection
