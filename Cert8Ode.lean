import GridBase

/-! Initialising at the far left avoids any finite-precision assumption
on pi. The integrating factor damps the initial mismatch. -/
noncomputable section
open Real Set
namespace Selection

set_option exponentiation.threshold 1024 in
theorem cert8_start : |gridInv (-36) * exp (-((-36:ℝ)^2/2))| ≤ 1/10^250 := by
  have hp := millsL_pos (-36)
  unfold millsL at hp
  have hg : gridInv (-36) ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hp])
  have he : exp (-((-36:ℝ)^2/2)) ≤ 1/10^250 := by
    rw [exp_neg,← one_div,show ((-36:ℝ)^2/2) = (↑(648:ℕ):ℝ)*1 by norm_num,exp_nat_mul]
    exact one_div_le_one_div_of_le (by norm_num)
      ((show (10:ℝ)^250 ≤ (5/2)^648 by norm_num).trans (pow_le_pow_left₀ (by norm_num)
        (by linarith only [Real.exp_one_gt_d9]) _))
  have hg' : 0 < gridInv (-36) := inv_pos.mpr (gaussianOmega_pos _)
  rw [abs_of_pos (mul_pos hg' (exp_pos _))]
  exact (mul_le_of_le_one_left (exp_pos _).le hg).trans he

theorem cert8_end {x : ℝ} (hx : |x| ≤ 23) : exp (x^2/2) ≤ 10^130 := by
  have hu := pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [sq_abs] at hu
  apply le_trans (exp_le_exp.mpr (show x^2/2 ≤ (265:ℕ) * (1:ℝ) by norm_num;linarith))
  rw [exp_nat_mul]
  exact (pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9] : exp 1 ≤ 3) 265).trans
    (by norm_num)

theorem cert8_mvt {F : ℝ → ℝ} {x : ℝ} (hx : |x| ≤ 23)
    (h : ∀ t, |t| ≤ 36 → ∃ d : ℝ, HasDerivAt F d t ∧ |d| ≤ 1/10^270) :
    |F x - F (-36)| ≤ 60/10^270 := by
  have hab : -36 < x := by linarith [(abs_le.mp hx).1]
  have hlen : x+36 ≤ 60 := by linarith [(abs_le.mp hx).2]
  have hf (t : ℝ) (ht : t ∈ Icc (-36:ℝ) x) :=
    h t (abs_le.mpr ⟨ht.1,ht.2.trans (by linarith only [hlen])⟩)
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F (deriv F) hab
    (fun t ht => (hf t ht).choose_spec.1.continuousAt.continuousWithinAt)
    (fun t ht => (hf t (Ioo_subset_Icc_self ht)).choose_spec.1.differentiableAt.hasDerivAt)
  obtain ⟨d,hd,hb'⟩ := hf t (Ioo_subset_Icc_self ht)
  rw [hd.deriv] at he
  rw [he,abs_div,abs_of_pos (sub_pos.mpr hab),div_le_iff₀ (sub_pos.mpr hab)] at hb'
  linarith only [hlen,hb']

theorem cert8_ode {P : ℝ → ℝ} (h0 : P (-36) = 0)
    (hd : ∀ t, |t| ≤ 36 → ∃ z : ℝ, HasDerivAt P (1+t*P t-z) t ∧ |z| ≤ 1/10^270)
    {x : ℝ} (hx : |x| ≤ 23) :
    |gridInv x - P x| ≤ 1 / 10^115 := by
  let F := fun t => (gridInv t-P t)*exp (-(t^2/2))
  have h := cert8_mvt (F := F) hx (by
    intro t ht
    obtain ⟨z,hz,hb⟩ := hd t ht
    refine ⟨z * exp (-(t^2/2)), ?_, ?_⟩
    · convert ((gridInv_deriv t).sub hz).mul ((((hasDerivAt_id' t).pow 2).div_const 2).neg.exp) using 1
      norm_num
      ring
    rw [abs_mul,abs_of_pos (exp_pos _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (exp_le_one_iff.mpr (by nlinarith))).trans hb)
  have hzero : |F (-36)| ≤ 1/10^250 := by
    unfold F
    rw [h0,sub_zero]
    exact cert8_start
  have hi := abs_sub_le (F x) (F (-36)) 0
  rw [sub_zero,sub_zero] at hi
  have hm : |F x| ≤ 2/10^250 := by linarith only [hi,h,hzero]
  unfold F at hm
  rw [abs_mul,abs_of_pos (exp_pos _),exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at hm
  linarith only [hm,cert8_end hx]

end Selection
