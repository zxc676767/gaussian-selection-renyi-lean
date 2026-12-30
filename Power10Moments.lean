import Power10Base

/-! On a half-line, use the first three powers of X as test functions.
A quadratic minorant of the drift gives bounds on consecutive moment ratios. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection


def power10X (a t : ℝ) := millsL t - millsL a

theorem power10_xpg (a : ℝ) : Pg9 (power10X a) := pg9_L.sub (Pg9.cn _)

theorem Power10Law.bounds {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a : ℝ} {w : ℝ → ℝ} (h : Power10Law μ a w) (hs : Power10Slope a w) :
    0 ≤ (∫ t, power10X a t ∂μ) ∧
    (∫ t, power10X a t ∂μ) ≤ 0.62 ∧
    (∫ t, (power10X a t)^2 ∂μ) ≤ (∫ t, power10X a t ∂μ) ∧
    (∫ t, (power10X a t)^3 ∂μ) ≤ 1.305*(∫ t, (power10X a t)^2 ∂μ) := by
  let X := power10X a
  have hX : Pg9 X := power10_xpg a
  have hd (t : ℝ) : HasDerivAt X (millsV t) t := (millsL_deriv t).sub_const _
  have hn (t : ℝ) (ht : a ≤ t) : 0 ≤ X t :=
    sub_nonneg.mpr (millsL_strict.monotone ht)
  have he : X a = 0 := sub_self _
  have i1 := h.finite hX
  have i2 := h.finite (hX.pow 2)
  have i3 := h.finite (hX.pow 3)
  refine ⟨integral_nonneg_of_ae (h.support.mono fun t ht => hn t ht),?_,?_,?_⟩
  · have hp := h.test hs ((Pg9.cn 2.24).mul (hX.sub (Pg9.cn 0.62))) hd he hn (by
      intro t _
      change 2.24*(X t-0.62) ≤ X t*(1+X t) - millsV t
      linarith only [sq_nonneg (X t-0.62),millsV_lt_one t])
    rw [integral_mul_left,integral_sub i1 (integrable_const _)] at hp
    simp [integral_const] at hp
    linarith only [hp]
  · have h2 (t : ℝ) : HasDerivAt (fun u => (X u)^2) (2*X t*millsV t) t := by
      simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one] using (hd t).pow 2
    have hp := h.test hs ((Pg9.cn 3).mul ((hX.pow 2).sub hX)) h2
      (by simp [he]) (fun t _ => sq_nonneg _) (by
        intro t ht
        change 3*((X t)^2-X t) ≤ (X t)^2*(1+X t)-2*X t*millsV t
        linarith only [mul_nonneg (hn t ht) (sq_nonneg (X t-1)),
          mul_le_mul_of_nonneg_left (millsV_lt_one t).le (hn t ht)])
    rw [integral_mul_left,integral_sub i2 i1] at hp
    linarith only [hp]
  have h3 (t : ℝ) : HasDerivAt (fun u => (X u)^3) (3*(X t)^2*millsV t) t := by
    simpa only [Nat.cast_ofNat,Nat.reduceSub] using (hd t).pow 3
  have hp := h.test hs ((Pg9.cn 3.61).mul ((hX.pow 3).sub ((Pg9.cn 1.305).mul (hX.pow 2))))
    h3 (by simp [he]) (fun t ht => pow_nonneg (hn t ht) _) (by
      intro t _
      change 3.61*((X t)^3-1.305*(X t)^2) ≤ (X t)^3*(1+X t)-3*(X t)^2*millsV t
      linarith only [sq_nonneg (X t),mul_nonneg (sq_nonneg (X t)) (sq_nonneg (X t-1.305)),
        mul_le_mul_of_nonneg_left (millsV_lt_one t).le (sq_nonneg (X t))])
  rw [integral_mul_left,integral_sub i3 (i2.const_mul _),integral_mul_left] at hp
  linarith only [hp]

end Selection
