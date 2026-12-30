import MillsSqrt

/-! A global bound on the log loss curvature. The quadratic is linear
in H, ω and ω', so it survives mixing without ratio estimates. -/
noncomputable section
open Real Filter MeasureTheory
open scoped Topology
namespace Selection

def lossQuadratic (k x : ℝ) :=
  (1 + k^2) * normalLoss x + (millsL x - 2*k) * gaussianOmega x

theorem lossQuadratic_deriv (k x : ℝ) :
    HasDerivAt (lossQuadratic k)
      ((millsV x - 1 - (k - millsL x)^2) * gaussianOmega x) x := by
  convert ((normalLoss_deriv x).const_mul (1 + k^2)).add
    (((millsL_deriv x).sub_const (2*k)).mul (gaussianOmega_deriv x)) using 1
  unfold millsL
  ring

theorem lossQuadratic_strict (k : ℝ) : StrictAnti (lossQuadratic k) := by
  apply strictAnti_of_deriv_neg
  intro x
  rw [(lossQuadratic_deriv k x).deriv]
  apply mul_neg_of_neg_of_pos _ (gaussianOmega_pos x)
  unfold millsV
  linarith [mul_pos (millsL_pos x) (gaussianOmega_pos x), sq_nonneg (k - millsL x)]

theorem lossQuadratic_pos (k x : ℝ) : 0 < lossQuadratic k x := by
  have ht : Tendsto (fun t => (-2*k)*gaussianOmega t) atTop (𝓝 0) := by
    simpa using gaussianOmega_tendsto.const_mul (-2*k)
  have hb : 0 ≤ lossQuadratic k (x+1) := by
    apply le_of_tendsto ht
    filter_upwards [eventually_ge_atTop (x+1)] with t ht'
    refine le_trans ?_ ((lossQuadratic_strict k).antitone ht')
    unfold lossQuadratic
    linarith [mul_pos (millsL_pos t) (gaussianOmega_pos t),
      mul_pos (show 0 < 1 + k^2 by positivity) (normalLoss_pos t)]
  exact hb.trans_lt (lossQuadratic_strict k (by linarith))

theorem lossQuadratic_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hH : Integrable (fun u => normalLoss (X u)) μ)
    (hω : Integrable (fun u => gaussianOmega (X u)) μ)
    (hd : Integrable (fun u => -deriv gaussianOmega (X u)) μ) (k : ℝ) :
    0 < (1 + k^2) * (∫ u, normalLoss (X u) ∂μ) +
      ((∫ u, -deriv gaussianOmega (X u) ∂μ) - (2*k)*(∫ u, gaussianOmega (X u) ∂μ)) := by
  have hi : Integrable (fun u => -deriv gaussianOmega (X u) - 2*k*gaussianOmega (X u)) μ :=
    hd.sub (hω.const_mul (2*k))
  rw [← integral_mul_left, ← integral_mul_left, ← integral_sub hd (hω.const_mul (2*k)),
    ← integral_add (hH.const_mul (1 + k^2)) hi]
  have hpos (u : Ω) : 0 < (1 + k^2) * normalLoss (X u) +
      (-deriv gaussianOmega (X u) - 2*k*gaussianOmega (X u)) := by
    rw [(gaussianOmega_deriv _).deriv]
    have h := lossQuadratic_pos k (X u)
    unfold lossQuadratic millsL at h
    linarith
  apply lt_of_le_of_ne (integral_nonneg fun u => (hpos u).le)
  intro he
  have he' := (integral_eq_zero_iff_of_nonneg (fun u => (hpos u).le)
    ((hH.const_mul (1 + k^2)).add hi)).mp he.symm
  obtain ⟨u,hu⟩ := he'.exists
  exact (hpos u).ne' hu

end Selection
