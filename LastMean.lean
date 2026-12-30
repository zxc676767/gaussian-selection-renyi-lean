import ZoneApply
import MillsSqrt
import MillsVariable

/-! Monotone reweighting can only raise the mean in the terminal test. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace Selection

theorem last_first (b y : ℝ) :
    IntegrableOn (fun t => gaussianOmega (t-y)*millsL (t-y)) (Ioi b) ∧
    (∫ t in Ioi b, gaussianOmega (t-y)*millsL (t-y)) = gaussianOmega (b-y) := by
  have hd (t : ℝ) (_ : t ∈ Ici b) : HasDerivAt (fun u => -gaussianOmega (u-y))
      (gaussianOmega (t-y)*millsL (t-y)) t := by
    convert ((gaussianOmega_deriv (t-y)).comp t ((hasDerivAt_id' t).sub_const y)).neg using 1
    unfold millsL
    ring
  have hp (t : ℝ) (_ : t ∈ Ioi b) := mul_nonneg (gaussianOmega_pos (t-y)).le (millsL_pos (t-y)).le
  have ht : Tendsto (fun u => -gaussianOmega (u-y)) atTop (𝓝 0) := by
    have h : Tendsto (fun u : ℝ => u-y) atTop atTop := by
      apply tendsto_atTop.2
      intro r
      filter_upwards [eventually_ge_atTop (r+y)] with t ht
      exact le_sub_iff_add_le.mpr ht
    simpa only [Function.comp_def,neg_zero] using (gaussianOmega_tendsto.comp h).neg
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp ht,
    by simpa using integral_Ioi_of_hasDerivAt_of_nonneg' hd hp ht⟩

theorem last_cross {G : ℝ → ℝ} (hg : Monotone G) (t y : ℝ) {m : ℝ} (hm : 0 < m) :
    G (millsX m+y)*(gaussianOmega (t-y)*millsL (t-y)-m*gaussianOmega (t-y)) ≤
      G t*(gaussianOmega (t-y)*millsL (t-y))-m*(G t*gaussianOmega (t-y)) := by
  have hs : 0 ≤ (G t-G (millsX m+y))*(millsL (t-y)-m) := by
    rcases le_total (millsX m+y) t with h|h
    · exact mul_nonneg (sub_nonneg.mpr (hg h)) (sub_nonneg.mpr
        ((millsL_x hm).symm.trans_le (millsL_strict.monotone (by linarith))))
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hg h)) (sub_nonpos.mpr
      ((millsL_strict.monotone (show t-y ≤ millsX m by linarith)).trans_eq (millsL_x hm)))
  linarith only [mul_nonneg hs (gaussianOmega_pos (t-y)).le]

theorem last_mean {G : ℝ → ℝ} (hk : MomentZoneKernel G) (hg : Monotone G) (b y : ℝ) :
    gaussianOmega (b-y)/normalLoss (b-y) ≤ momentZoneMean G b y := by
  let m := gaussianOmega (b-y)/normalLoss (b-y)
  have h0 := normalLoss_pos (b-y)
  have hm : 0 < m := div_pos (gaussianOmega_pos _) h0
  have hs := integral_mono (μ := volume.restrict (Ioi b))
    ((((last_first b y).1).sub ((mills_tail_integrable b y).const_mul m)).const_mul
      (G (millsX m+y)))
    ((momentZone_first hk y).1.integrableOn.sub ((hk.2.2 y).integrableOn.const_mul m))
    (fun t => last_cross hg t y hm)
  rw [integral_mul_left] at hs
  simp only [Pi.sub_apply] at hs
  rw [integral_sub (last_first b y).1 ((mills_tail_integrable b y).const_mul m),
    integral_sub (momentZone_first hk y).1.integrableOn ((hk.2.2 y).integrableOn.const_mul m),
    integral_mul_left,integral_mul_left,(last_first b y).2,mills_tail_integral,
    show m*normalLoss (b-y) = gaussianOmega (b-y) from div_mul_cancel₀ _ h0.ne',
    sub_self,mul_zero] at hs
  exact (le_div_iff₀ (momentZoneF_pos hk b y)).mpr (sub_nonneg.mp hs)

end Selection
