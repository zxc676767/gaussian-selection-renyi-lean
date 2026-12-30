import Short9Amplify
import MillsDeterminant

/-! Improved chord bound by the positive Mills determinant.
All comparisons in this module are analytic scalar inequalities. -/
noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

theorem full10_drop : 1.5*0.9 ≤ gaussianOmega (-3.24)-gaussianOmega (-1.74) := by
  have hl : 3.505 ≤ gaussianOmega (-3.24) := by
    by_contra! hbad
    have h := millsQ_pos (-3.24)
    unfold millsQ millsV at h
    have hu : millsL (-3.24) ≤ 0.265 := by unfold millsL; linarith only [hbad]
    linarith only [h,pow_le_pow_left₀ (millsL_pos _).le hu 2,
      mul_le_mul hu hbad.le (gaussianOmega_pos _).le (by norm_num)]
  have hu : gaussianOmega (-1.74) ≤ 2.155 := by
    by_contra! hbad
    have hu : 0.415 ≤ millsL (-1.74) := by unfold millsL; linarith only [hbad]
    have hv : millsV (-1.74) ≤ 0.106 := by
      unfold millsV
      linarith only [mul_le_mul hu hbad.le (by norm_num) (millsL_pos _).le]
    have hh : 0.066 ≤ (millsL (-1.74))^2 - millsV (-1.74) := by
      linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.415) hu 2,hv]
    have hp := millsE_pos (-1.74)
    unfold millsE barrierE at hp
    have hd : 0.894 ≤ 1-millsV (-1.74) := by linarith only [hv]
    linarith only [hp,pow_le_pow_left₀ (millsV_pos _).le hv 2,
      mul_le_mul hd hh (by norm_num) (by linarith only [hd])]
  linarith only [hl,hu]

theorem full10_chord {z w : ℝ} (hz : 3.53 ≤ millsL z) (he : millsL z = gaussianOmega w) :
    1.5*0.96 ≤ millsL z-millsL (z-1.5) ∧
    1.5*0.9 ≤ gaussianOmega w-gaussianOmega (w+1.5) := by
  constructor
  · have h3 : gaussianOmega 3 < 0.03 :=
      moment_short_far (k := 36) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hz3 : 3.5 ≤ z := by
      by_contra! hbad
      have hl := millsL_strict hbad
      unfold millsL at hl hz
      linarith only [hl,hz,h3,gaussianOmega_strictAnti.antitone (show (3:ℝ) ≤ 3.5 by norm_num)]
    have hw := gaussianOmega_strictAnti.antitone (show 2 ≤ z-1.5 by linarith)
    unfold millsL
    linarith only [hw,moment_short_two,gaussianOmega_pos z]
  have hw : w ≤ -3.24 := by
    have hv := millsV_pos w
    unfold millsV at hv
    have hl := mul_le_mul_of_nonneg_left (hz.trans_eq he) (millsL_pos w).le
    have hh : millsL w ≤ 0.29 := by linarith only [hv,hl]
    unfold millsL at hh
    linarith only [hh,hz,he]
  have hi := near_omega_inc (show (0:ℝ) ≤ 1.5 by norm_num) hw
  dsimp only at hi
  rw [show (-3.24:ℝ)+1.5 = -1.74 by norm_num] at hi
  linarith only [hi,full10_drop]

end Selection
