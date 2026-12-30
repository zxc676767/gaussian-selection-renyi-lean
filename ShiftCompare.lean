import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-! A quantitative one-crossing inequality. The lower bound uses the
positive mass strictly to the left of the crossing and is uniform in the shift. -/
noncomputable section
open MeasureTheory Set Filter
namespace Selection

theorem shift_compare {F : ℝ → ℝ → ℝ} {R : ℝ → ℝ → ℝ} {x b : ℝ}
    (hi : ∀ y, Integrable (F y)) (hz : (∫ t, F x t) = 0)
    (hs : ∀ t, t < b → 0 < F x t) (hn : ∀ t, b ≤ t → F x t ≤ 0)
    (he : ∀ y t, F y t = F x t * R t y)
    (hr : ∀ y, x < y → StrictAnti (fun t => R t y)) :
    ∃ L : ℝ, 0 < L ∧ ∀ y, x < y → L * (R (b-1) y - R b y) ≤ ∫ t, F y t := by
  have hb : b-1 < b := by linarith
  refine ⟨∫ t in Iio (b-1), F x t,?_,?_⟩
  · haveI : (ae (volume.restrict (Iio (b-1)))).NeBot := by
      rw [ae_restrict_neBot, Real.volume_Iio]
      exact ENNReal.top_ne_zero
    have hp : ∀ᵐ t ∂volume.restrict (Iio (b-1)), 0 < F x t := by
      filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
      exact hs t (lt_trans ht hb)
    have hnn : 0 ≤ᵐ[volume.restrict (Iio (b-1))] F x := hp.mono fun _ h => h.le
    apply lt_of_le_of_ne (integral_nonneg_of_ae hnn)
    intro hzero
    have ha := (integral_eq_zero_iff_of_nonneg_ae hnn (hi x).integrableOn).mp hzero.symm
    obtain ⟨t,hpos,hz'⟩ := (hp.and ha).exists
    exact hpos.ne' hz'
  intro y hy
  have hleft := ((hi x).indicator (measurableSet_Iio (a := b-1))).mul_const
    (R (b-1) y - R b y)
  have hright := (hi y).sub ((hi x).mul_const (R b y))
  have ht : (fun t => (Iio (b-1)).indicator (F x) t * (R (b-1) y - R b y)) ≤
      (fun t => F y t - F x t * R b y) := by
    intro t
    dsimp only
    rw [he y t, ← mul_sub]
    by_cases h : t ∈ Iio (b-1)
    · rw [indicator_of_mem h]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right ((hr y hy) h).le _)
        (hs t (lt_trans h hb)).le
    rw [indicator_of_not_mem h, zero_mul]
    rcases lt_or_ge t b with hl|hl
    · exact mul_nonneg (hs t hl).le (sub_nonneg.mpr ((hr y hy) hl).le)
    exact mul_nonneg_of_nonpos_of_nonpos (hn t hl)
      (sub_nonpos.mpr ((hr y hy).antitone hl))
  have hbound := integral_mono hleft hright ht
  simp only [Pi.sub_apply] at hbound
  rw [integral_mul_right,integral_indicator measurableSet_Iio,
    integral_sub (hi y) ((hi x).mul_const (R b y)),integral_mul_right,hz,zero_mul,sub_zero] at hbound
  exact hbound

end Selection
