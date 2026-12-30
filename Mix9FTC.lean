import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith

/-! Integration of an arbitrary integrable selection of supporting slopes.
The primitive of the continuous envelope differentiates the translated
integral, so no regularity of the chosen slopes beyond integrability is used. -/
noncomputable section
open MeasureTheory Set
namespace Selection

theorem mix9_ftc (E H : ℝ → ℝ) (he : Continuous E)
    (hi : IntervalIntegrable H volume 0 1)
    (hs : ∀ x ∈ Icc (0:ℝ) 1, ∀ y : ℝ, E x - (y-x)*H x ≤ E y) :
    (∫ t in (0:ℝ)..1, H t) = E 0 - E 1 := by
  let F := fun z : ℝ => ∫ t in (0:ℝ)..z, E t
  let c := ∫ t in (0:ℝ)..1, H t
  let G := fun z : ℝ => F (1+z) - F z + z*c
  have hF (z : ℝ) : HasDerivAt F (E z) z :=
    intervalIntegral.integral_hasDerivAt_right (he.intervalIntegrable 0 z)
      (he.stronglyMeasurableAtFilter _ _) he.continuousAt
  have hshift : HasDerivAt (fun z : ℝ => F (1+z)) (E 1) 0 := by
    simpa only [Function.comp_def,add_zero,mul_one] using
      (hF (1+0)).comp 0 ((hasDerivAt_id' (0:ℝ)).const_add 1)
  have hG : HasDerivAt G (E 1 - E 0 + c) 0 := by
    simpa only [one_mul,G] using
      (hshift.sub (hF 0)).add ((hasDerivAt_id' (0:ℝ)).mul_const c)
  have hm : IsLocalMin G 0 := by
    filter_upwards with z
    have hint (a b : ℝ) : IntervalIntegrable E volume a b := he.intervalIntegrable a b
    have hc : Continuous (fun t : ℝ => E (t+z)) :=
      he.comp (continuous_id.add continuous_const)
    have hle := intervalIntegral.integral_mono_on (zero_le_one' ℝ)
      ((hint 0 1).sub (hi.const_mul z)) (hc.intervalIntegrable 0 1)
      (fun x hx => by simpa only [add_sub_cancel_left] using hs x hx (x+z))
    rw [intervalIntegral.integral_sub (hint 0 1) (hi.const_mul z),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_add_right E z,
      zero_add] at hle
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hint 0 z) (hint z (1+z))
    change F 1 - z*c ≤ _ at hle
    change F z + _ = F (1+z) at hadd
    change F (1+0) - F 0 + 0*c ≤ F (1+z) - F z + z*c
    have hz : F 0 = 0 := intervalIntegral.integral_same
    rw [add_zero,hz,sub_zero,zero_mul,add_zero]
    linarith only [hle,hadd]
  have hzero := hm.hasDerivAt_eq_zero hG
  change c = E 0 - E 1
  linarith only [hzero]

end Selection
