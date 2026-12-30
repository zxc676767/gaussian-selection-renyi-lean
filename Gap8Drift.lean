import Gap8Tests

/-! The mode drift in two successive ranges. -/
noncomputable section
open Real Set
namespace Selection

variable {n : ℕ} {p v : Fin n → ℝ} {x z t : ℝ}

theorem gap8_drift_general {r d : ℝ} (hr : 0 < r)
    (hc : d + r*d^2/2 ≤ r) (hv : ∀ i, 0 < p i → v i ≤ 0)
    (hz : gaussianReverseSum p v (z-x) = millsL z) (hle : r ≤ millsL (z-x))
    (t : ℝ) :
    let a := millsL t-millsL z
    d*millsL z*a^2+a^2+a^4/2 ≤ (1+a^2/2)*a*(millsL t-gaussianReverseSum p v (t-x)) := by
  let a := millsL t-millsL z
  let L := millsL z
  let H := gaussianReverseSum p v (t-x)
  have hl : 0 ≤ L := (millsL_pos _).le
  change d*L*a^2+a^2+a^4/2 ≤ (1+a^2/2)*a*(millsL t-H)
  rw [show millsL t-H = a+(L-H) by unfold a L;ring,mul_add]
  have hdr : d ≤ r := by linarith only [hc,mul_nonneg hr.le (sq_nonneg d)]
  suffices d*L*a^2 ≤ (1+a^2/2)*a*(L-H) by linarith only [this]
  rcases le_total t z with ht|ht
  · have ha : a ≤ 0 := sub_nonpos.mpr (millsL_strict.monotone ht)
    have hsum : (1-a*r)*L ≤ H := by
      unfold L
      rw [← hz]
      unfold H gaussianReverseSum
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have htang := long_omega_tangent (z-x-v i) (t-x-v i)
      rw [(gaussianOmega_deriv _).deriv] at htang
      have hu := hle.trans (millsL_strict.monotone ((le_sub_self_iff _).mpr (hv i (mem_positiveSupport.mp hi))))
      have ht' : t-z ≤ a := by
        unfold a millsL
        linarith! only [gaussianOmega_strictAnti.antitone ht]
      have hm : (t-z)*millsL (z-x-v i) ≤ a*r := by
        apply (mul_le_mul_of_nonpos_left hu (sub_nonpos.mpr ht)).trans
        exact mul_le_mul_of_nonneg_right ht' hr.le
      unfold millsL at hm
      linarith! only [htang,mul_le_mul_of_nonneg_right hm (gaussianOmega_pos (z-x-v i)).le]
    have hm := mul_le_mul_of_nonpos_left (show L-H ≤ a*r*L by linarith)
      (mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1+a^2/2 by positivity) ha)
    apply le_trans _ hm
    linear_combination mul_le_mul_of_nonneg_right hdr (mul_nonneg hl (sq_nonneg a)) + (1/2)*mul_nonneg (mul_nonneg hr.le hl) (sq_nonneg (a^2))
  have ha : 0 ≤ a := sub_nonneg.mpr (millsL_strict.monotone ht)
  have hsum : (1+a*r)*H ≤ L := by
    unfold L
    rw [← hz]
    unfold H gaussianReverseSum
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have htang := long_omega_tangent (t-x-v i) (z-x-v i)
    rw [(gaussianOmega_deriv _).deriv] at htang
    have hu := hle.trans (millsL_strict.monotone (show z-x ≤ t-x-v i by
      linarith! only [ht,hv i (mem_positiveSupport.mp hi)]))
    have ht' : a ≤ t-z := by
      unfold a millsL
      linarith! only [gaussianOmega_strictAnti.antitone ht]
    have hm : a*r ≤ (t-z)*millsL (t-x-v i) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ht))
      exact mul_le_mul_of_nonneg_right ht' hr.le
    unfold millsL at hm
    linarith! only [htang,mul_le_mul_of_nonneg_right hm (gaussianOmega_pos (t-x-v i)).le]
  apply le_of_mul_le_mul_right _ (show 0 < 1+a*r by positivity)
  have hm := mul_le_mul_of_nonneg_left hsum (show 0 ≤ (1+a^2/2)*a by positivity)
  have hu : d*(1+a*r) ≤ r*(1+a^2/2) := by
    linear_combination hc + (1/2) * mul_nonneg hr.le (sq_nonneg (a-d))
  linear_combination hm + mul_le_mul_of_nonneg_left hu (mul_nonneg hl (sq_nonneg a))

end Selection
