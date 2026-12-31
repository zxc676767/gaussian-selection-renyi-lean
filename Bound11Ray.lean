import Sharp10Join

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

open SharpGap
variable {x : ℝ}

/-- The auxiliary centre margin cannot be extended with positive sign to the real line. -/
theorem gaussian_bound11_negative (hx : x ≤ -8) : sharp10F x < 0 := by
  have hp := nearUniform_law (by decide : 0 < 3)
  have h := sharp9_formula hp 0 (triadOrder-1) (x := x) (κ := 0) (by norm_num)
  simp only [tiltMargin, sharp9Ratio, zero_mul, zero_div, sub_zero, mul_one, add_zero] at h
  have ht := sharp9_tail (show 2.35 ≤ -x by linarith only [hx])
  have hJ := gaussianJ_pos hp 0 x
  have hJ' := gaussianJ_deriv_pos hp 0 x
  have hd := mul_pos hJ hJ'
  have hk := sharp9_critical.1
  have h1 : 1 - sharp9Kappa*x^2/2 < 0 := by
    have hs : 64 ≤ x^2 := by nlinarith only [hx]
    linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ sharp9Kappa by linarith only [hk]),hk]
  unfold sharp10F sharp9P tiltMargin
  rw [h]
  exact add_neg (mul_neg_of_pos_of_neg (mul_pos (by linarith only [ht]) hd) h1)
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith only [hk]) (by linarith only [hx])) hd)

theorem bound11_outside_zero (hc : Sharp10Matched) :
    ∃ t ∈ Ioo (-8:ℝ) (-2.35), sharp10F t = 0 := by
  have hl := gaussian_bound11_negative le_rfl
  have hr : 0 < sharp10F (-2.35) := lt_of_lt_of_le (by norm_num)
    (sharp10_match_uniform hc (x := -2.35) ⟨le_rfl,by norm_num⟩)
  have hd : Continuous sharp10F :=
    continuous_iff_continuousAt.mpr (fun t => (sharp10F_deriv t).continuousAt)
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (show (-8:ℝ) ≤ -2.35 by norm_num) hd.continuousOn
    (show (0:ℝ) ∈ Icc (sharp10F (-8)) (sharp10F (-2.35)) from ⟨hl.le,hr.le⟩)
  refine ⟨t,⟨ht.1.lt_of_ne ?_,ht.2.lt_of_ne ?_⟩,he⟩
  · rintro rfl
    exact hl.ne he
  rintro rfl
  exact hr.ne he.symm

end Selection
