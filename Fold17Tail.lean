import Rat17Columns

noncomputable section
open Real ProbabilityTheory
namespace Selection

/-- A tail estimate strong enough to round an entire half-line to zero.
It uses the strictly positive residual in the inverse Mills ratio. -/
theorem fold17_gaussian {x : ℝ} (hx : x ≤ -13) :
    gaussianPhi x ≤ 1 / (2 * 10^36) := by
  have hm : 10 ≤ gaussianOmega x := by
    have h := millsL_pos x
    unfold millsL at h
    linarith only [h,hx]
  have hc : scoreNormalConst ≤ 1 := by
    have h := (abs_le.mp rat17_constant).2
    unfold rat17Const at h
    linarith only [h]
  have ha : (84:ℕ)* (1:ℝ) ≤ x^2/2 := by
    norm_num
    nlinarith only [hx,sq_nonneg (x+13)]
  have hb : (10:ℝ)^36 ≤ exp (x^2/2) := by
    refine le_trans ?_ (exp_le_exp.mpr ha)
    rw [exp_nat_mul]
    exact le_trans (by norm_num : (10:ℝ)^36 ≤ (27/10)^84)
      (pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _)
  have hp := mul_le_mul_of_nonneg_left hm (gaussianPhi_pos x).le
  rw [gaussianPhi_mul_omega,scoreNormal_identity,neg_div,exp_neg,←div_eq_mul_inv] at hp
  have hd := div_le_div₀ (by norm_num : (0:ℝ) ≤ 1) hc (by norm_num) hb
  linarith only [hp,hd]

theorem fold17_tail {x : ℚ} (h : (x:ℝ) ≤ -13) (hx : |(x:ℝ)| ≤ 20) :
    Rat17Close (rat17P x) 0 := by
  have he := abs_le.mp (rat17_cdf hx)
  have hu := fold17_gaussian h
  have hl := gaussianPhi_pos (x:ℝ)
  unfold Rat17Close
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  rw [rat17_cast_p,abs_le]
  constructor <;> linarith only [he,hu,hl]

theorem fold17_flip (x : ℚ) : rat17P (-x) = 1 - rat17P x := by
  unfold rat17P
  simp only [neg_sq]
  ring

theorem fold17_complement {x : ℚ} {v : ℕ} (hv : v ≤ 10^36)
    (h : Rat17Close (rat17P x) v) :
    10^36-v ≤ 10^36 ∧ Rat17Close (rat17P (-x)) (10^36-v) := by
  refine ⟨Nat.sub_le _ _,?_⟩
  unfold Rat17Close at h ⊢
  rw [fold17_flip,Nat.cast_sub hv]
  push_cast
  rw [show 1-rat17P x-((1000000000000000000000000000000000000:ℚ)-v)/10^36 = -(rat17P x-v/10^36) by ring,abs_neg]
  exact h

end Selection
