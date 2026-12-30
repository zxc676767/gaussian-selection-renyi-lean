import Clip10Shape
import Clip10IBP

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

theorem clip10_h1 (a : ℝ) :
    (∫ t, clip10H a t ∂gaussianReal 0 1) = clip10U a := by
  simpa using (clip10_value a (one_ne_zero : (1:ℕ) ≠ 0)).trans (clip10_raw_one a)

theorem clip10_h2 (a : ℝ) :
    (∫ t, (clip10H a t)^2 ∂gaussianReal 0 1) = clip10V a :=
  (clip10_value a (by decide : (2:ℕ) ≠ 0)).trans (clip10_raw_two a)

theorem clip10_h3 (a : ℝ) :
    (∫ t, (clip10H a t)^3 ∂gaussianReal 0 1) = clip10T a :=
  (clip10_value a (by decide : (3:ℕ) ≠ 0)).trans (clip10_raw_three a)

theorem clip10_center (a : ℝ) :
    (∫ t, clip10Y a t ∂gaussianReal 0 1) = 0 := by
  unfold clip10Y
  rw [integral_sub (clip10_int (clip10_hpg a)) (integrable_const _),clip10_h1]
  simp

theorem clip10_square (a : ℝ) :
    (∫ t, (clip10Y a t)^2 ∂gaussianReal 0 1) = clip10Var a := by
  have hi := clip10_int (clip10_hpg a)
  have hj := clip10_int ((clip10_hpg a).pow 2)
  have he (t : ℝ) : (clip10Y a t)^2 =
      (clip10H a t)^2 - (2*clip10U a)*clip10H a t + (clip10U a)^2 := by
    unfold clip10Y
    ring
  simp only [he]
  rw [integral_add (hj.sub' (hi.const_mul _)) (integrable_const _),
    integral_sub hj (hi.const_mul _), integral_mul_left,clip10_h1,clip10_h2]
  simp [clip10Var]
  ring

theorem clip10_cube (a : ℝ) :
    (∫ t, (clip10Y a t)^3 ∂gaussianReal 0 1) = clip10Third a := by
  have hi := clip10_int (clip10_hpg a)
  have hj := clip10_int ((clip10_hpg a).pow 2)
  have hk := clip10_int ((clip10_hpg a).pow 3)
  have he (t : ℝ) : (clip10Y a t)^3 =
      ((clip10H a t)^3 - (3*clip10U a)*(clip10H a t)^2) +
      ((3*clip10U a^2)*clip10H a t - clip10U a^3) := by
    unfold clip10Y
    ring
  simp only [he]
  rw [integral_add (hk.sub' (hj.const_mul _)) ((hi.const_mul _).sub' (integrable_const _)),
    integral_sub hk (hj.const_mul _),integral_sub (hi.const_mul _) (integrable_const _),
    integral_mul_left,integral_mul_left,clip10_h1,clip10_h2,clip10_h3]
  simp [clip10Third]
  ring

end Selection
