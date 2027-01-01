import Rat17Ratio

noncomputable section
open Real ProbabilityTheory
namespace Selection

def rat17D (t : ℝ) := rat17Pdf t * (t + rat17Ratio t)

/-- The identity avoids multiplying the absolute approximation error by
the reciprocal of a small lower-tail probability. -/
theorem rat17_diff (t f p g q r s : ℝ) (hr : p*r = f) (hs : q*s = g) :
    f*(t+r)-g*(t+s) = (t+r+s)*(f-g)-r*s*(p-q) := by
  rw [←hr,←hs]
  ring

theorem rat17_weight {t : ℝ} (ht : |t| ≤ 14) :
    |d17Weight t-rat17D t| ≤ 1/10^54 := by
  obtain ⟨hp,hs⟩ := rat17_ratio ht
  have he : rat17Cdf t*rat17Ratio t = rat17Pdf t :=
    mul_div_cancel₀ _ hp.ne'
  have h20 : |t| ≤ 20 := ht.trans (by norm_num)
  have hr := rat17_omega ht
  have hl : |t+gaussianOmega t+rat17Ratio t| ≤ 45 :=
    (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ht hr)) hs).trans
      (by norm_num))
  have hm : |gaussianOmega t*rat17Ratio t| ≤ 15*16 := by
    rw [abs_mul]
    exact mul_le_mul hr hs (abs_nonneg _) (by norm_num)
  rw [d17Weight,millsL,rat17D,rat17_diff _ _ _ _ _ _ _ (gaussianPhi_mul_omega t) he]
  refine (abs_sub_le _ 0 _).trans ?_
  rw [sub_zero,zero_sub,abs_neg]
  rw [abs_mul,abs_mul (gaussianOmega _ * _)]
  exact (add_le_add (mul_le_mul hl (rat17_pdf h20) (abs_nonneg _) (by norm_num))
    (mul_le_mul hm (rat17_cdf h20) (abs_nonneg _) (by norm_num))).trans (by norm_num)

theorem rat17_point {k i : ℕ} (hk : k < 28) (hi : i < 64) :
    |dot17T k i| ≤ 14 := by
  have hx := abs_le.mp (quad17_exact.node i hi)
  have h : (k:ℝ) ≤ 27 := by exact_mod_cast Nat.le_of_lt_succ hk
  unfold dot17T quad17Point quad17Step
  rw [abs_le]
  constructor <;> linarith only [hx,h,Nat.cast_nonneg (α := ℝ) k]

theorem rat17_w {k i : ℕ} (hk : k < 28) (hi : i < 64) :
    |dot17K k i - quad17W i*rat17D (dot17T k i)| ≤ 1/10^54 := by
  rw [dot17K,←mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (quad17_exact.weight i hi)).trans
    (rat17_weight (rat17_point hk hi))

end Selection
